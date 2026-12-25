/-
  LeanCH/DATG/PerronMetricSnellAndShannonSub.lean
  Stage `§5.29D` Modular Leaf Module (Module 47, `V69` & `V71`):

  Perron-Tilted Positive-Definite Quasi-Metric, Five Unconditional All-`q` All-`β`
  Gibbs–Perron Closures, All-`k` Exact Snell-Envelope Duality & Subtree-BFS Equivalence,
  Exact 6-Term Wald–Shannon Balance, Zero-Calculus `(2 + log 2) δ_w⁺` Acyclic-`I_D`
  `QFree(3)` Bound, Heterogeneous Substitution Closure for Uniform-Time Shannon `(2.1)` &
  `PB(k)`, and the Frontier II Prime Non-`TT-Free` `QFree(3)` `LiteralCH3` Reduction:

  1. **Part 1 (`V69` Thms 2 & 3A–3E) — Perron-Tilted Quasi-Metric & Five Sharp Closures:**
     - `perronTiltedDist`, `perronTiltedOutDeg`
     - `perron_tilted_quasimetric_laws_posdef_and_girth_ub` (`Thm 2`: constant row partition
       function, zero diagonal & exact triangle inequality, potential-free bilateral girth
       repulsion, universal stationary geometric tilted-degree conservation, strict
       positive-definiteness floor `(2.4)`, and exact universal girth upper bound `(2.5)`)
     - `circular_dag_grading_gibbsPerron_closure` (`Thm 3A`: arbitrary circular DAG-graded
       digraphs `C_L^{1..k}[DAG]` with `L ≥ q k + 1`, arbitrary irregular degrees & block sizes)
     - `cyclic_block_k1_amgm_gibbsPerron_closure` (`Thm 3B`: arbitrary `k = 1` cyclic-block
       blowups `C_L[H_0, ..., H_{L-1}]` via Hahn–Banach + `M^L` positivity + AM–GM, closing
       all `W_d^{(L)}` for ALL `q ≥ 2, β ≥ 0`)
     - `vertexTransitive_allQ_gibbsPerron_closure` (`Thm 3C`: ALL finite vertex-transitive
       `QFree(q)` digraphs, extending Module 40's Cayley closure to non-Cayley VT digraphs)
     - `diameterQ_shortcutFree_gibbsPerron_closure` (`Thm 3D`: diameter-`q` `(q - 1)`-shortcut-
       free arbitrarily irregular `QFree(q)` digraphs)
     - `lexDigraph`, `lexicographic_product_gibbsPerron_lift` (`Thm 3E`: exact lifting under
       lexicographic product `D₁[D₂]`)

  2. **Part 2 (`V71` Thms 1–3, 5C–5D, & Frontier II Gate 7) — Beyond-`TT-Free` `QFree(3)`:**
     - `wOutDeg`, `qfree3_weighted_ball_disjointness`, `qfree3_pb2_implies_literalCH3` (`Thm 1`)
     - `IsBackMarkovKernel`, `IsSnellStoppingFlow`, `snellMinDP`, `snellMaxDP`,
       `weightedRenyi2Sum`, `snellStoppingFlow_prob_and_supp`,
       `snell_envelope_weak_duality_renyi2_and_shannon` (`Thm 2B`),
       `snell_subtree_bfs_exact_attainment` (`Thm 2C`: exact Subtree-Proportional BFS Tree!)
     - `wald_shannon_stopped_markov_balance_and_tt_annihilation` (`Thm 3A–3B`: exact 6-term
       Wald–Shannon balance identity + exact TT-confusion annihilation when `σ|_{M(v)} = 0`)
     - `acyclic_inNbrs_qfree3_two_add_log2_bound` (`Thm 5C`: 6-line zero-calculus
       `(1 + log 2) δ_w⁺` and `w_{v*} + (2 + log 2) δ_w⁺` bound allowing full `TT_r` inside `I_D`)
     - `HasWeightedShannon21`, `HasWeightedPBK`, `weightedShannon21_implies_weightedPBK`,
       `disjoint_support_entropy_additivity` (`Thm 5D(1)`), `IsHeteroSubstitution`,
       `heterogeneous_substitution_shannon21_and_pbK_closure` (`Thm 5D(2)`),
       `ttFree_outer_dag_substitution_shannon21_and_literalCH3` (`Thm 5D(3)`)
     - `IsProperNontrivialModule`, `IsPrimeOrientedDigraph`, `PrimeNonTTFreeQFree3PB2Holds`,
       `primeNonTTFree_qfree3_pb2_implies_literalCH3` (Frontier II Gate 7 bridge!)

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.SinkhornPFAndAllGroupCayley
import LeanCH.DATG.MengerCycleFlowerAndRegularPB

open scoped BigOperators Classical Matrix
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.29D.0. Shared Local Helpers (Abel Summation, Finite Acyclic Sink/Source)
    ========================================================================== -/

private lemma m47_abel_sum_id (B : ℕ → ℝ) (u : ℝ) :
    ∀ M : ℕ,
      B 0 + ∑ m ∈ Finset.Icc 1 M, (B m - B (m - 1)) * u ^ m =
        (1 - u) * (∑ m ∈ Finset.range M, B m * u ^ m) + B M * u ^ M
  | 0 => by simp
  | M + 1 => by
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hIcc, Finset.sum_insert hnot, Finset.sum_range_succ, Nat.add_sub_cancel]
      have ih := m47_abel_sum_id B u M
      have hpow : u ^ (M + 1) = u ^ M * u := pow_succ u M
      rw [add_left_comm, ih, hpow]; ring

private lemma m47_row_gibbs_ge_of_ball_growth {n q : ℕ} (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) (v : Fin n) (d : ℕ)
    (hball : ∀ m : ℕ, min m q * d + 1 ≤
      (Finset.univ.filter fun w : Fin n => dirDist D hsc v w ≤ m).card)
    {β : ℝ} (hβ : 0 ≤ β) :
    1 + (d : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) ≤
      ∑ w : Fin n, Real.exp (-β * (dirDist D hsc v w : ℝ)) := by
  let dv : Fin n → ℕ := fun w => dirDist D hsc v w
  let B : ℕ → ℕ := fun m => (Finset.univ.filter fun w : Fin n => dv w ≤ m).card
  let M : ℕ := max q (Finset.univ.sup dv)
  have hMq : q ≤ M := le_max_left _ _
  have hMd : ∀ w : Fin n, dv w ≤ M := fun w =>
    (Finset.le_sup (Finset.mem_univ w)).trans (le_max_right _ _)
  let u : ℝ := Real.exp (-β)
  have hu_le : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hu_nn : 0 ≤ u := (Real.exp_pos _).le
  have hZ_abel : ∑ w : Fin n, Real.exp (-β * (dv w : ℝ)) =
      (1 - u) * (∑ m ∈ Finset.range M, (B m : ℝ) * u ^ m) + (B M : ℝ) * u ^ M := by
    rw [← m47_abel_sum_id (fun m => (B m : ℝ)) u M]
    have hdiff : ∀ m ∈ Finset.Icc 1 M, ((B m : ℝ) - (B (m - 1) : ℝ)) =
        ((Finset.univ.filter fun w : Fin n => dv w = m).card : ℝ) := fun m hm => by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hpart : (Finset.univ.filter fun w : Fin n => dv w ≤ m) =
          (Finset.univ.filter fun w : Fin n => dv w ≤ m - 1) ∪
            (Finset.univ.filter fun w : Fin n => dv w = m) := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hdisj : Disjoint (Finset.univ.filter fun w : Fin n => dv w ≤ m - 1)
          (Finset.univ.filter fun w : Fin n => dv w = m) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hcard : B m = B (m - 1) + (Finset.univ.filter fun w : Fin n => dv w = m).card := by
        dsimp [B]; rw [hpart, Finset.card_union_of_disjoint hdisj]
      have hR : (B m : ℝ) = (B (m - 1) : ℝ) +
          ((Finset.univ.filter fun w : Fin n => dv w = m).card : ℝ) := by exact_mod_cast hcard
      linarith
    have hsum_m : (B 0 : ℝ) + ∑ m ∈ Finset.Icc 1 M, ((B m : ℝ) - (B (m - 1) : ℝ)) * u ^ m =
        ∑ m ∈ Finset.range (M + 1),
          ((Finset.univ.filter fun w : Fin n => dv w = m).card : ℝ) * u ^ m := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
      congr 1
      · have hbij : ∑ m ∈ Finset.Icc 1 M, ((B m : ℝ) - (B (m - 1) : ℝ)) * u ^ m =
            ∑ m ∈ Finset.Icc 1 M,
              ((Finset.univ.filter fun w : Fin n => dv w = m).card : ℝ) * u ^ m :=
          Finset.sum_congr rfl fun m hm => by rw [hdiff m hm]
        rw [hbij]
        refine Finset.sum_bij (fun m _ => m - 1)
          (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
          (fun m1 hm1 m2 hm2 heq => by
            have h1 := (Finset.mem_Icc.mp hm1).1; have h2 := (Finset.mem_Icc.mp hm2).1; omega)
          (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr
            ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
          (fun m hm => by have h1 := (Finset.mem_Icc.mp hm).1; rw [Nat.sub_add_cancel h1])
      · have hfilt0 : (Finset.univ.filter fun w : Fin n => dv w = 0) =
            (Finset.univ.filter fun w : Fin n => dv w ≤ 0) := by ext w; simp
        dsimp [B]; rw [hfilt0]
    rw [hsum_m]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
      (t := Finset.range (M + 1)) (g := dv)
      (fun w _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hMd w))) (fun w => u ^ (dv w))
    have hZ_eq : ∑ w : Fin n, Real.exp (-β * (dv w : ℝ)) = ∑ w : Fin n, u ^ (dv w) :=
      Finset.sum_congr rfl fun w _ => by dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hZ_eq, ← hfib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : ∑ w ∈ Finset.univ.filter (fun w : Fin n => dv w = m), u ^ (dv w) =
        ∑ _w ∈ Finset.univ.filter (fun w : Fin n => dv w = m), u ^ m :=
      Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  let A : ℕ → ℝ := fun m => ((min m q * d + 1 : ℕ) : ℝ)
  have hBench_abel : 1 + (d : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) =
      (1 - u) * (∑ m ∈ Finset.range M, A m * u ^ m) + A M * u ^ M := by
    rw [← m47_abel_sum_id A u M]
    have hA0 : A 0 = 1 := by simp [A]
    rw [hA0]; congr 1
    have hsub : Finset.Icc 1 q ⊆ Finset.Icc 1 M := fun m hm =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hMq⟩
    rw [Finset.mul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hmq := (Finset.mem_Icc.mp hm).2
      have hAm : A m - A (m - 1) = (d : ℝ) := by
        dsimp [A]; rw [min_eq_left hmq, min_eq_left (by omega : m - 1 ≤ q)]
        push_cast; rw [Nat.cast_sub hm1, Nat.cast_one]; ring
      rw [hAm]; dsimp [u]; rw [← Real.exp_nat_mul]; congr 2; ring
    · intro m hm hnot
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hgt : q < m := by simp only [Finset.mem_Icc] at hnot; omega
      have hAm : A m - A (m - 1) = 0 := by
        dsimp [A]; rw [min_eq_right (by omega : q ≤ m), min_eq_right (by omega : q ≤ m - 1)]; ring
      rw [hAm, zero_mul]
  rw [hBench_abel, hZ_abel]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_right (by dsimp [A]; exact_mod_cast hball m) (pow_nonneg hu_nn m))
      (by linarith))
    (mul_le_mul_of_nonneg_right (by dsimp [A]; exact_mod_cast hball M) (pow_nonneg hu_nn M))

/-- Any finite nonempty subset `S` containing no directed cycle inside `S` admits a sink inside `S`. -/
private lemma m47_acyclic_exists_sink {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n))
    (hSne : S.Nonempty)
    (hacyc : ∀ (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
      (∀ i, p i ∈ S) → p (Fin.last t) = p 0 →
      ¬∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true) :
    ∃ u ∈ S, ∀ w ∈ S, D.adj u w = false := by
  by_contra hno; push Not at hno
  have hstep : ∀ u ∈ S, ∃ w ∈ S, D.adj u w = true := fun u hu => by
    obtain ⟨w, hwS, hne⟩ := hno u hu
    exact ⟨w, hwS, Bool.eq_true_of_not_eq_false hne⟩
  obtain ⟨u0, hu0⟩ := hSne
  -- Iterate a chosen next-vertex function `f : S → S` to get a collision by pigeonhole!
  let nextS : S → S := fun x =>
    let w := Classical.choose (hstep x.1 x.2)
    ⟨w, (Classical.choose_spec (hstep x.1 x.2)).1⟩
  have hnext_adj : ∀ x : S, D.adj x.1 (nextS x).1 = true := fun x =>
    (Classical.choose_spec (hstep x.1 x.2)).2
  let seq : ℕ → S := fun k => nextS^[k] ⟨u0, hu0⟩
  have hnotinj : ¬Function.Injective (fun i : Fin (S.card + 1) => seq i.val) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  unfold Function.Injective at hnotinj; push Not at hnotinj
  obtain ⟨i, j, heq, hne⟩ := hnotinj
  wlog hij : i.val < j.val generalizing i j
  · exact this j i heq.symm hne.symm (by have : i.val ≠ j.val := fun h => hne (Fin.ext h); omega)
  let t := j.val - i.val
  have ht1 : 1 ≤ t := by omega
  let p : Fin (t + 1) → Fin n := fun r => (seq (i.val + r.val)).1
  refine hacyc t ht1 p (fun r => (seq (i.val + r.val)).2) ?_ ?_
  · dsimp only [p, Fin.last, Fin.val_zero]
    rw [add_zero, show i.val + t = j.val by omega, ← heq]
  · intro r
    dsimp only [p]
    have hsucc : seq (i.val + r.succ.val) = nextS (seq (i.val + r.castSucc.val)) := by
      dsimp only [seq, Fin.val_succ, Fin.val_castSucc]
      rw [show i.val + (r.val + 1) = (i.val + r.val) + 1 by omega, Function.iterate_succ_apply']
    rw [hsucc]
    exact hnext_adj (seq (i.val + r.castSucc.val))

/-- Any finite nonempty subset `S` containing no directed cycle inside `S` admits a source inside `S`. -/
private lemma m47_acyclic_exists_source {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n))
    (hSne : S.Nonempty)
    (hacyc : ∀ (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
      (∀ i, p i ∈ S) → p (Fin.last t) = p 0 →
      ¬∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true) :
    ∃ u ∈ S, ∀ w ∈ S, D.adj w u = false := by
  have hrev_acyc : ∀ (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
      (∀ i, p i ∈ S) → p (Fin.last t) = p 0 →
      ¬∀ i : Fin t, D.rev.adj (p i.castSucc) (p i.succ) = true := by
    intro t ht p hpS hclose hadj
    let q : Fin (t + 1) → Fin n := fun i => p ⟨t - i.val, by omega⟩
    refine hacyc t ht q (fun i => hpS _) ?_ ?_
    · dsimp only [q]
      have h0 : (⟨t - (Fin.last t).val, by omega⟩ : Fin (t + 1)) = 0 := Fin.ext (by simp)
      have hl : (⟨t - (0 : Fin (t + 1)).val, by omega⟩ : Fin (t + 1)) = Fin.last t := Fin.ext (by simp)
      rw [h0, hl]
      exact hclose.symm
    · intro i
      dsimp only [q]
      have hidx : (⟨t - i.castSucc.val, by omega⟩ : Fin (t + 1)) = (⟨t - 1 - i.val, by omega⟩ : Fin t).succ :=
        Fin.ext (by simp [Fin.succ]; omega)
      have hidx2 : (⟨t - i.succ.val, by omega⟩ : Fin (t + 1)) = (⟨t - 1 - i.val, by omega⟩ : Fin t).castSucc :=
        Fin.ext (by simp [Fin.succ]; omega)
      rw [hidx, hidx2]
      exact hadj ⟨t - 1 - i.val, by omega⟩
  exact m47_acyclic_exists_sink D.rev S hSne hrev_acyc

/-- Every finite acyclic subset `S` admits a topological ordering `y : Fin S.card ≃ S`
    such that `D.adj (y i).1 (y j).1 = true → i.val < j.val`! -/
private lemma m47_acyclic_exists_topo_order {n : ℕ} (D : OrientedDigraph n) :
    ∀ (r : ℕ) (S : Finset (Fin n)), S.card = r →
      (∀ (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
        (∀ i, p i ∈ S) → p (Fin.last t) = p 0 →
        ¬∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true) →
      ∃ e : Fin r ≃ S, ∀ i j : Fin r, D.adj (e i).1 (e j).1 = true → i.val < j.val := by
  intro r
  induction r with
  | zero =>
      intro S hcard _
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
      exact ⟨⟨fun i => i.elim0, fun x => (Finset.notMem_empty x.1 (hS0 ▸ x.2)).elim,
        fun i => i.elim0, fun x => (Finset.notMem_empty x.1 (hS0 ▸ x.2)).elim⟩, fun i => i.elim0⟩
  | succ r ih =>
      intro S hcard hacyc
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s0, hs0_mem, hs0_src⟩ := m47_acyclic_exists_source D S hSne hacyc
      let S' := S.erase s0
      have hS'_card : S'.card = r := by rw [Finset.card_erase_of_mem hs0_mem]; omega
      have hS'_acyc : ∀ (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
          (∀ i, p i ∈ S') → p (Fin.last t) = p 0 →
          ¬∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true :=
        fun t ht p hp hcl hadj => hacyc t ht p (fun i => Finset.mem_of_mem_erase (hp i)) hcl hadj
      obtain ⟨e', he'_topo⟩ := ih S' hS'_card hS'_acyc
      let toF : Fin (r + 1) → S := fun i =>
        if h : i.val = 0 then ⟨s0, hs0_mem⟩
        else ⟨(e' ⟨i.val - 1, by omega⟩).1, Finset.mem_of_mem_erase (e' ⟨i.val - 1, by omega⟩).2⟩
      let invF : S → Fin (r + 1) := fun x =>
        if h : x.1 = s0 then ⟨0, by omega⟩
        else ⟨(e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩).val + 1, by omega⟩
      have hL : Function.LeftInverse invF toF := fun i => by
        dsimp only [toF, invF]
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
        · simp only [h0, ↓reduceDIte]
          have hne : (e' ⟨i.val - 1, by omega⟩).1 ≠ s0 := (Finset.mem_erase.mp (e' ⟨i.val - 1, by omega⟩).2).1
          simp only [hne, ↓reduceDIte]
          apply Fin.ext; dsimp
          rw [Equiv.symm_apply_apply]; dsimp; omega
      have hR : Function.RightInverse invF toF := fun x => by
        dsimp only [toF, invF]
        by_cases h0 : x.1 = s0
        · simp only [h0, ↓reduceDIte]; exact Subtype.ext h0.symm
        · simp only [h0, ↓reduceDIte,
            show ¬((e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨h0, x.2⟩⟩).val + 1 = 0) by omega, ↓reduceDIte]
          apply Subtype.ext; dsimp
          rw [Equiv.apply_symm_apply]
      refine ⟨⟨toF, invF, hL, hR⟩, fun i j hadj => ?_⟩
      dsimp only [Equiv.coe_fn_mk, toF] at hadj
      by_cases hi0 : i.val = 0
      · by_cases hj0 : j.val = 0
        · simp only [hi0, hj0, ↓reduceDIte] at hadj; rw [D.irrefl] at hadj; cases hadj
        · omega
      · by_cases hj0 : j.val = 0
        · simp only [hi0, hj0, ↓reduceDIte] at hadj
          rw [hs0_src _ (Finset.mem_of_mem_erase (e' ⟨i.val - 1, by omega⟩).2)] at hadj; cases hadj
        · simp only [hi0, hj0, ↓reduceDIte] at hadj
          have hlt := he'_topo ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ hadj
          dsimp at hlt; omega

/-! ==========================================================================
    §5.29D.1. Part 1 (`V69` Thms 2 & 3A–3E) — Perron-Tilted Positive-Definite
              Quasi-Metric & Five Unconditional All-`q` All-`β` Closures
    ========================================================================== -/

/-- The Perron-tilted quasi-metric
    `d̃_β(i, j) := d_D(i, j) + (1 / β) * (log b_i - log b_j)`. -/
noncomputable def perronTiltedDist {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (β : ℝ) (b : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (dirDist D hsc i j : ℝ) + (1 / β) * (Real.log (b i) - Real.log (b j))

/-- The Perron-tilted 1-step out-degree `d̃_β^+(i) := ∑_{j ∈ N^+(i)} b_j / b_i`. -/
noncomputable def perronTiltedOutDeg {n : ℕ} (D : OrientedDigraph n) (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ D.outNbrs i, b j / b i

/-- **Theorem 2 (`V69` — Perron-Tilted Positive-Definite Quasi-Metric & Universal Girth Upper Bound):**
    For EVERY strongly connected `QFree(q)` digraph `D` (`q ≥ 2`), EVERY `β > 0`, and EVERY
    strictly positive right Perron eigenvector `b > 0` with `K(β) b = ρ b` (`ρ > 0`):
    1. Constant row partition function: `∀ i, ∑ j, exp(-β d̃_β(i, j)) = ρ`.
    2. Zero diagonal & exact triangle inequality for `d̃_β`.
    3. Potential-free bilateral girth repulsion: `∀ i ≠ j, q + 1 ≤ d̃_β(i, j) + d̃_β(j, i)`,
       and tilted balls `{j | d̃_β(i, j) ≤ r}` and `{j | d̃_β(j, i) ≤ s}` intersect only at `{i}`
       whenever `r + s < q + 1`.
    4. Universal stationary geometric tilted-degree conservation: for EVERY row-stochastic `P`
       supported on `D` with stationary `π`, `∑ i, π i * H(P_i) ≤ ∑ i, π i * log d̃_β^+(i)`.
    5. Strict positive-definiteness & explicit positivity floor `(2.4)`: for EVERY `i ≠ j`,
       `0 < 1 - (1 - exp(-(q + 1) β)) / ρ` AND
       `0 < -(1 / β) * log(1 - (1 - exp(-(q + 1) β)) / ρ) ≤ d̃_β(i, j)`.
    6. Exact universal girth upper bound `(2.5)`:
       `ρ ≤ (n + 1) / 2 + ((n - 1) / 2) * exp(-(q + 1) β)`! -/
theorem perron_tilted_quasimetric_laws_posdef_and_girth_ub {n q : ℕ} (hn : 0 < n) (_hq : 2 ≤ q)
    (D : OrientedDigraph n) (hsc : IsStronglyConnected D) (hfree : ¬D.hasDirectedCycleLe q)
    {β : ℝ} (hβ : 0 < β) {b : Fin n → ℝ} (hb : ∀ i : Fin n, 0 < b i)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hKb : ∀ i : Fin n, ∑ j : Fin n, gibbsKernel D hsc β i j * b j = ρ * b i) :
    -- (1) Constant row partition function
    (∀ i : Fin n, ∑ j : Fin n, Real.exp (-β * perronTiltedDist D hsc β b i j) = ρ) ∧
    -- (2) Zero diagonal & exact triangle inequality
    (∀ i : Fin n, perronTiltedDist D hsc β b i i = 0) ∧
    (∀ i j k : Fin n, perronTiltedDist D hsc β b i k ≤
      perronTiltedDist D hsc β b i j + perronTiltedDist D hsc β b j k) ∧
    -- (3) Bilateral girth repulsion & tilted-ball disjointness
    (∀ i j : Fin n, i ≠ j → ((q + 1 : ℕ) : ℝ) ≤
      perronTiltedDist D hsc β b i j + perronTiltedDist D hsc β b j i) ∧
    (∀ (i : Fin n) (r s : ℝ), r + s < ((q + 1 : ℕ) : ℝ) →
      ∀ j : Fin n, perronTiltedDist D hsc β b i j ≤ r → perronTiltedDist D hsc β b j i ≤ s → j = i) ∧
    -- (4) Universal stationary geometric tilted-degree conservation
    (∀ (P : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ),
      IsProbVec π → IsRowStochastic P → IsStationaryFor π P →
      (∀ i j : Fin n, 0 < P i j → D.adj i j = true) →
      ∑ i : Fin n, π i * shannonEntropy (P i) ≤
        ∑ i : Fin n, π i * Real.log (perronTiltedOutDeg D b i)) ∧
    -- (5) Strict positive-definiteness & explicit positivity floor `(2.4)`
    (∀ i j : Fin n, i ≠ j →
      0 < 1 - (1 - Real.exp (-((q + 1 : ℕ) : ℝ) * β)) / ρ ∧
      0 < -(1 / β) * Real.log (1 - (1 - Real.exp (-((q + 1 : ℕ) : ℝ) * β)) / ρ) ∧
      -(1 / β) * Real.log (1 - (1 - Real.exp (-((q + 1 : ℕ) : ℝ) * β)) / ρ) ≤
        perronTiltedDist D hsc β b i j) ∧
    -- (6) Exact universal girth upper bound `(2.5)`
    ρ ≤ ((n : ℝ) + 1) / 2 + (((n : ℝ) - 1) / 2) * Real.exp (-((q + 1 : ℕ) : ℝ) * β) := by
  have hexp_tilt : ∀ i j : Fin n,
      Real.exp (-β * perronTiltedDist D hsc β b i j) = gibbsKernel D hsc β i j * (b j / b i) := fun i j => by
    unfold perronTiltedDist gibbsKernel
    simp only [Matrix.of_apply]
    have h1 : -β * ((dirDist D hsc i j : ℝ) + (1 / β) * (Real.log (b i) - Real.log (b j))) =
        (-β * (dirDist D hsc i j : ℝ)) + (Real.log (b j) - Real.log (b i)) := by
      field_simp [hβ.ne']; ring
    rw [h1, Real.exp_add, Real.exp_sub, Real.exp_log (hb j), Real.exp_log (hb i)]
  have h1 : ∀ i : Fin n, ∑ j : Fin n, Real.exp (-β * perronTiltedDist D hsc β b i j) = ρ := fun i => by
    simp_rw [hexp_tilt i]
    have hmul : ∑ j : Fin n, gibbsKernel D hsc β i j * (b j / b i) =
        (∑ j : Fin n, gibbsKernel D hsc β i j * b j) / b i := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hmul, hKb i, mul_div_cancel_right₀ ρ (hb i).ne']
  have h2a : ∀ i : Fin n, perronTiltedDist D hsc β b i i = 0 := fun i => by
    simp [perronTiltedDist, dirDist_self]
  have h2b : ∀ i j k : Fin n, perronTiltedDist D hsc β b i k ≤
      perronTiltedDist D hsc β b i j + perronTiltedDist D hsc β b j k := fun i j k => by
    unfold perronTiltedDist
    have htri : (dirDist D hsc i k : ℝ) ≤ (dirDist D hsc i j : ℝ) + (dirDist D hsc j k : ℝ) := by
      exact_mod_cast dirDist_triangle D hsc i j k
    linarith
  have h3a : ∀ i j : Fin n, i ≠ j → ((q + 1 : ℕ) : ℝ) ≤
      perronTiltedDist D hsc β b i j + perronTiltedDist D hsc β b j i := fun i j hne => by
    unfold perronTiltedDist
    have hsum : ((q + 1 : ℕ) : ℝ) ≤ (dirDist D hsc i j : ℝ) + (dirDist D hsc j i : ℝ) := by
      exact_mod_cast dirDist_add_symm_ge_of_qfree D hsc hfree hne
    linarith
  have h3b : ∀ (i : Fin n) (r s : ℝ), r + s < ((q + 1 : ℕ) : ℝ) →
      ∀ j : Fin n, perronTiltedDist D hsc β b i j ≤ r → perronTiltedDist D hsc β b j i ≤ s → j = i := by
    intro i r s hrs j h1j h2j
    by_contra hne
    linarith [h3a i j (Ne.symm hne)]
  have h4 : ∀ (P : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ),
      IsProbVec π → IsRowStochastic P → IsStationaryFor π P →
      (∀ i j : Fin n, 0 < P i j → D.adj i j = true) →
      ∑ i : Fin n, π i * shannonEntropy (P i) ≤
        ∑ i : Fin n, π i * Real.log (perronTiltedOutDeg D b i) := by
    intro P π hπ hP hstat hsupp
    -- For every `i`, `D.outNbrs i` is nonempty because `∑_j P i j = 1`!
    have hrow : ∀ i : Fin n,
        shannonEntropy (P i) + ∑ j : Fin n, P i j * (Real.log (b j) - Real.log (b i)) ≤
          Real.log (perronTiltedOutDeg D b i) := fun i => by
      have hex_j : ∃ j : Fin n, 0 < P i j := by
        by_contra hall; push Not at hall
        have h0 : ∑ j : Fin n, P i j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (hP.1 i j)
        linarith [hP.2 i]
      obtain ⟨j0, hj0⟩ := hex_j
      have hj0O : j0 ∈ D.outNbrs i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp i j0 hj0⟩
      have hZ_pos : 0 < perronTiltedOutDeg D b i :=
        Finset.sum_pos (fun j _ => div_pos (hb j) (hb i)) ⟨j0, hj0O⟩
      -- Apply `log(x) ≤ x - 1` termwise on `j ∈ D.outNbrs i` with `g j = (b j / b i) / Z`!
      have hpt : ∀ j : Fin n,
          (if P i j = 0 then 0 else P i j * Real.log (P i j)) -
            P i j * (Real.log (b j) - Real.log (b i)) + P i j * Real.log (perronTiltedOutDeg D b i) ≥
            P i j - (if j ∈ D.outNbrs i then (b j / b i) / perronTiltedOutDeg D b i else 0) := fun j => by
        by_cases hpj : P i j = 0
        · simp only [hpj, ↓reduceIte, zero_mul, sub_zero, add_zero, zero_sub]
          split_ifs
          · have : 0 < (b j / b i) / perronTiltedOutDeg D b i := div_pos (div_pos (hb j) (hb i)) hZ_pos
            linarith
          · linarith
        · have hp_pos : 0 < P i j := lt_of_le_of_ne (hP.1 i j) (Ne.symm hpj)
          have hjO : j ∈ D.outNbrs i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp i j hp_pos⟩
          simp only [hpj, hjO, ↓reduceIte]
          let g := (b j / b i) / perronTiltedOutDeg D b i
          have hg_pos : 0 < g := div_pos (div_pos (hb j) (hb i)) hZ_pos
          have hlog := Real.log_le_sub_one_of_pos (div_pos hg_pos hp_pos)
          have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
          have hsimp : P i j * (g / P i j - 1) = g - P i j := by field_simp [hp_pos.ne']
          rw [hsimp, Real.log_div hg_pos.ne' hp_pos.ne',
            Real.log_div (div_pos (hb j) (hb i)).ne' hZ_pos.ne',
            Real.log_div (hb j).ne' (hb i).ne'] at hmul
          linarith
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
      have hg_sum : ∑ j : Fin n, (if j ∈ D.outNbrs i then (b j / b i) / perronTiltedOutDeg D b i else 0) = 1 := by
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun j => j ∈ D.outNbrs i) = D.outNbrs i := by ext j; simp
        rw [hf, ← Finset.sum_div]; exact div_self hZ_pos.ne'
      have hent_eq : ∑ j : Fin n, (if P i j = 0 then 0 else P i j * Real.log (P i j)) = -shannonEntropy (P i) := by
        unfold shannonEntropy
        rw [neg_neg]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hpj : P i j = 0
        · simp [hpj]
        · simp [hpj]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.2 i,
        one_mul, hg_sum, sub_self, hent_eq] at hsum
      linarith
    have hsum_pi := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hrow i) (hπ.1 i)
    have hdrift : ∑ i : Fin n, π i * ∑ j : Fin n, P i j * (Real.log (b j) - Real.log (b i)) = 0 := by
      simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      have hA : ∑ i : Fin n, ∑ j : Fin n, π i * (P i j * Real.log (b j)) =
          ∑ j : Fin n, π j * Real.log (b j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc ∑ i : Fin n, π i * (P i j * Real.log (b j))
            = (∑ i : Fin n, π i * P i j) * Real.log (b j) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = π j * Real.log (b j) := by rw [hstat j]
      have hB : ∑ i : Fin n, ∑ j : Fin n, π i * (P i j * Real.log (b i)) =
          ∑ i : Fin n, π i * Real.log (b i) :=
        Finset.sum_congr rfl fun i _ => by
          calc ∑ j : Fin n, π i * (P i j * Real.log (b i))
              = (π i * Real.log (b i)) * ∑ j : Fin n, P i j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = π i * Real.log (b i) := by rw [hP.2 i, mul_one]
      rw [hA, hB, sub_self]
    simp_rw [mul_add, Finset.sum_add_distrib, hdrift, add_zero] at hsum_pi
    exact hsum_pi
  have h5 : ∀ i j : Fin n, i ≠ j →
      0 < 1 - (1 - Real.exp (-((q + 1 : ℕ) : ℝ) * β)) / ρ ∧
      0 < -(1 / β) * Real.log (1 - (1 - Real.exp (-((q + 1 : ℕ) : ℝ) * β)) / ρ) ∧
      -(1 / β) * Real.log (1 - (1 - Real.exp (-((q + 1 : ℕ) : ℝ) * β)) / ρ) ≤
        perronTiltedDist D hsc β b i j := by
    intro i j hne
    -- Split `ρ * b i = b i + ∑_{k ≠ i} K_{ik} b_k` and use triangle inequality `K_{ik} ≥ e^{-β d(i, j)} K_{jk}`!
    have hK_ii : gibbsKernel D hsc β i i = 1 := by simp [gibbsKernel, dirDist_self]
    have hsplit_i : ρ * b i = b i + ∑ k ∈ Finset.univ.erase i, gibbsKernel D hsc β i k * b k := by
      rw [← hKb i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hK_ii, one_mul]
    have hsplit_j : ρ * b j - gibbsKernel D hsc β j i * b i =
        ∑ k ∈ Finset.univ.erase i, gibbsKernel D hsc β j k * b k := by
      rw [← hKb j, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
    have htri_K : ∀ k : Fin n,
        Real.exp (-β * (dirDist D hsc i j : ℝ)) * gibbsKernel D hsc β j k ≤ gibbsKernel D hsc β i k := fun k => by
      simp only [gibbsKernel, Matrix.of_apply, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ht : (dirDist D hsc i k : ℝ) ≤ (dirDist D hsc i j : ℝ) + (dirDist D hsc j k : ℝ) := by
        exact_mod_cast dirDist_triangle D hsc i j k
      nlinarith
    have hsum_le : Real.exp (-β * (dirDist D hsc i j : ℝ)) * (ρ * b j - gibbsKernel D hsc β j i * b i) ≤
        ∑ k ∈ Finset.univ.erase i, gibbsKernel D hsc β i k * b k := by
      rw [hsplit_j, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 := mul_le_mul_of_nonneg_right (htri_K k) (hb k).le
      linarith
    have hcycle_K : Real.exp (-β * (dirDist D hsc i j : ℝ)) * gibbsKernel D hsc β j i ≤
        Real.exp (-((q + 1 : ℕ) : ℝ) * β) := by
      simp only [gibbsKernel, Matrix.of_apply, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hg : ((q + 1 : ℕ) : ℝ) ≤ (dirDist D hsc i j : ℝ) + (dirDist D hsc j i : ℝ) := by
        exact_mod_cast dirDist_add_symm_ge_of_qfree D hsc hfree hne
      nlinarith
    have hcore : ρ * Real.exp (-β * perronTiltedDist D hsc β b i j) ≤
        ρ - (1 - Real.exp (-((q + 1 : ℕ) : ℝ) * β)) := by
      rw [hexp_tilt i j]
      simp only [gibbsKernel, Matrix.of_apply]
      have hmain : ρ * b i ≥ b i + Real.exp (-β * (dirDist D hsc i j : ℝ)) * (ρ * b j) -
          Real.exp (-((q + 1 : ℕ) : ℝ) * β) * b i := by
        have hmul_c := mul_le_mul_of_nonneg_right hcycle_K (hb i).le
        linarith
      have hdiv := div_le_div_of_nonneg_right hmain (hb i).le
      have hlhs : ρ * b i / b i = ρ := mul_div_cancel_right₀ ρ (hb i).ne'
      have hrhs : (b i + Real.exp (-β * (dirDist D hsc i j : ℝ)) * (ρ * b j) -
          Real.exp (-((q + 1 : ℕ) : ℝ) * β) * b i) / b i =
          1 + ρ * (Real.exp (-β * (dirDist D hsc i j : ℝ)) * (b j / b i)) -
            Real.exp (-((q + 1 : ℕ) : ℝ) * β) := by
        field_simp [(hb i).ne']
      linarith
    have hexp_pos : 0 < Real.exp (-β * perronTiltedDist D hsc β b i j) := Real.exp_pos _
    have hdiv_core : Real.exp (-β * perronTiltedDist D hsc β b i j) ≤
        1 - (1 - Real.exp (-((q + 1 : ℕ) : ℝ) * β)) / ρ := by
      have h1 := div_le_div_of_nonneg_right hcore hρ.le
      rw [mul_div_cancel_left₀ _ hρ.ne', sub_div, div_self hρ.ne'] at h1
      exact h1
    have harg_pos : 0 < 1 - (1 - Real.exp (-((q + 1 : ℕ) : ℝ) * β)) / ρ :=
      lt_of_lt_of_le hexp_pos hdiv_core
    have harg_lt1 : 1 - (1 - Real.exp (-((q + 1 : ℕ) : ℝ) * β)) / ρ < 1 := by
      have hexp_lt1 : Real.exp (-((q + 1 : ℕ) : ℝ) * β) < 1 := by
        refine Real.exp_lt_one_iff.mpr ?_
        have hq1 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      have hdiv_pos : 0 < (1 - Real.exp (-((q + 1 : ℕ) : ℝ) * β)) / ρ := div_pos (by linarith) hρ
      linarith
    have hlog_neg : Real.log (1 - (1 - Real.exp (-((q + 1 : ℕ) : ℝ) * β)) / ρ) < 0 :=
      Real.log_neg harg_pos harg_lt1
    have hlog_le : -β * perronTiltedDist D hsc β b i j ≤
        Real.log (1 - (1 - Real.exp (-((q + 1 : ℕ) : ℝ) * β)) / ρ) := by
      rw [← Real.log_exp (-β * perronTiltedDist D hsc β b i j)]
      exact Real.log_le_log hexp_pos hdiv_core
    refine ⟨harg_pos, ?_, ?_⟩
    · have : 0 < 1 / β := div_pos one_pos hβ
      nlinarith
    · have hmul := mul_le_mul_of_nonneg_left hlog_le (div_pos one_pos hβ).le
      have hlhs : (1 / β) * (-β * perronTiltedDist D hsc β b i j) = -perronTiltedDist D hsc β b i j := by
        field_simp [hβ.ne']
      linarith
  have h6 : ρ ≤ ((n : ℝ) + 1) / 2 + (((n : ℝ) - 1) / 2) * Real.exp (-((q + 1 : ℕ) : ℝ) * β) := by
    -- 5-line zero-integral proof: sum `h1` over all `i`, pair `(i, j)` with `(j, i)` via `(1 - x)(1 - y) ≥ 0`!
    have htot : (n : ℝ) * ρ = ∑ i : Fin n, ∑ j : Fin n, Real.exp (-β * perronTiltedDist D hsc β b i j) := by
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpair : ∀ i j : Fin n, i ≠ j →
        Real.exp (-β * perronTiltedDist D hsc β b i j) + Real.exp (-β * perronTiltedDist D hsc β b j i) ≤
          1 + Real.exp (-((q + 1 : ℕ) : ℝ) * β) := fun i j hne => by
      have ha_pos : 0 < perronTiltedDist D hsc β b i j := lt_of_lt_of_le (h5 i j hne).2.1 (h5 i j hne).2.2
      have hb_pos : 0 < perronTiltedDist D hsc β b j i := lt_of_lt_of_le (h5 j i hne.symm).2.1 (h5 j i hne.symm).2.2
      have hx_le : Real.exp (-β * perronTiltedDist D hsc β b i j) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hy_le : Real.exp (-β * perronTiltedDist D hsc β b j i) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hprod : Real.exp (-β * perronTiltedDist D hsc β b i j) * Real.exp (-β * perronTiltedDist D hsc β b j i) ≤
          Real.exp (-((q + 1 : ℕ) : ℝ) * β) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsum := h3a i j hne
        nlinarith
      nlinarith
    have hdouble : 2 * ((n : ℝ) * ρ) =
        ∑ i : Fin n, ∑ j : Fin n,
          (Real.exp (-β * perronTiltedDist D hsc β b i j) + Real.exp (-β * perronTiltedDist D hsc β b j i)) := by
      rw [htot]
      have hswap : ∑ i : Fin n, ∑ j : Fin n, Real.exp (-β * perronTiltedDist D hsc β b j i) =
          ∑ i : Fin n, ∑ j : Fin n, Real.exp (-β * perronTiltedDist D hsc β b i j) := Finset.sum_comm
      simp_rw [Finset.sum_add_distrib, hswap]; ring
    have hbound : ∑ i : Fin n, ∑ j : Fin n,
          (Real.exp (-β * perronTiltedDist D hsc β b i j) + Real.exp (-β * perronTiltedDist D hsc β b j i)) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          (if i = j then (2 : ℝ) else 1 + Real.exp (-((q + 1 : ℕ) : ℝ) * β)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp [h2a]; norm_num
      · simp only [hij, ↓reduceIte]; exact hpair i j hij
    have hrhs_eval : ∑ i : Fin n, ∑ j : Fin n,
          (if i = j then (2 : ℝ) else 1 + Real.exp (-((q + 1 : ℕ) : ℝ) * β)) =
        (n : ℝ) * ((n : ℝ) + 1 + ((n : ℝ) - 1) * Real.exp (-((q + 1 : ℕ) : ℝ) * β)) := by
      have hinner : ∀ i : Fin n,
          ∑ j : Fin n, (if i = j then (2 : ℝ) else 1 + Real.exp (-((q + 1 : ℕ) : ℝ) * β)) =
            (n : ℝ) + 1 + ((n : ℝ) - 1) * Real.exp (-((q + 1 : ℕ) : ℝ) * β) := fun i => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have hrest : ∑ j ∈ Finset.univ.erase i,
            (if i = j then (2 : ℝ) else 1 + Real.exp (-((q + 1 : ℕ) : ℝ) * β)) =
            ∑ _j ∈ Finset.univ.erase i, (1 + Real.exp (-((q + 1 : ℕ) : ℝ) * β)) :=
          Finset.sum_congr rfl fun j hj => by
            have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
            simp only [hne, ↓reduceIte]
        rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
        ring
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : 2 * ((n : ℝ) * ρ) ≤ (n : ℝ) * ((n : ℝ) + 1 + ((n : ℝ) - 1) * Real.exp (-((q + 1 : ℕ) : ℝ) * β)) := by
      linarith
    nlinarith
  exact ⟨h1, h2a, h2b, h3a, h3b, h4, h5, h6⟩

/-- **Theorem 3A (`V69` — Continuous Circular DAG-Grading Closure, 6-Line Lexicographic-Sink Proof):**
    If `D` admits a circular grading `g : Fin n → Fin L` (`L ≥ q * k + 1`, `k ≥ 1`) such that
    every arc `(u → w)` has forward cyclic shift `((g w).val + L - (g u).val) % L ≤ k` and
    every zero-shift fiber `g⁻¹(r)` is acyclic, then for EVERY vertex `v₀`:
    1. Pointwise ball growth: `∀ m, min m q * d + 1 ≤ |{w | dirDist D hsc v₀ w ≤ m}|`;
    2. All-`β ≥ 0` Gibbs–Perron closure: `sinkhornBenchmark q d β ≤ gibbsPerronFreeEnergy D hsc β`!
    Closes ALL unequal-block, irregular `C_L^{1..k}[DAG]` blowups (including continuum `Greedy-Cap-TT`,
    `L_{q, k}`, `D21(k, h)`, and `stair`)! -/
theorem circular_dag_grading_gibbsPerron_closure {n q k L d : ℕ} (hn : 0 < n) (_hq : 1 ≤ q)
    (_hk : 1 ≤ k) (hL : q * k + 1 ≤ L) (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (hdeg : ∀ v : Fin n, d ≤ D.outDeg v)
    (g : Fin n → Fin L)
    (hshift : ∀ u w : Fin n, D.adj u w = true → ((g w).val + L - (g u).val) % L ≤ k)
    (hacyc : ∀ (r : Fin L) (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
      (∀ i, g (p i) = r) → p (Fin.last t) = p 0 →
      ¬∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true) :
    (∀ (v₀ : Fin n) (m : ℕ), min m q * d + 1 ≤
      (Finset.univ.filter fun w : Fin n => dirDist D hsc v₀ w ≤ m).card) ∧
    (∀ {β : ℝ}, 0 ≤ β → sinkhornBenchmark q (d : ℝ) β ≤ gibbsPerronFreeEnergy D hsc β) := by
  have hL_pos : 0 < L := by omega
  have hball : ∀ (v₀ : Fin n) (m : ℕ), min m q * d + 1 ≤
      (Finset.univ.filter fun w : Fin n => dirDist D hsc v₀ w ≤ m).card := by
    intro v₀ m
    let sh : Fin n → ℕ := fun u => ((g u).val + L - (g v₀).val) % L
    have hsh_lt : ∀ u : Fin n, sh u < L := fun u => Nat.mod_lt _ hL_pos
    have hsh_add : ∀ u w : Fin n, D.adj u w = true → sh u + k < L →
        sh w = sh u + ((g w).val + L - (g u).val) % L := fun u w huw hlt => by
      have hδ : ((g w).val + L - (g u).val) % L ≤ k := hshift u w huw
      have hmod : (sh u + ((g w).val + L - (g u).val) % L) % L = sh w := by
        dsimp only [sh]
        have h1 : (((g u).val + L - (g v₀).val) % L + ((g w).val + L - (g u).val) % L) % L =
            (((g u).val + L - (g v₀).val) + ((g w).val + L - (g u).val)) % L :=
          (Nat.add_mod _ _ L).symm
        rw [h1]
        have hu_lt := (g u).isLt; have hv_lt := (g v₀).isLt; have hw_lt := (g w).isLt
        have hsum : ((g u).val + L - (g v₀).val) + ((g w).val + L - (g u).val) =
            ((g w).val + L - (g v₀).val) + L := by omega
        rw [hsum, Nat.add_mod_right]
      rw [← hmod, Nat.mod_eq_of_lt (by omega)]
    -- Prove by induction on `t ≤ q`: `(∀ u ∈ B_t, sh u ≤ t * k) ∧ t * d + 1 ≤ |B_t|`!
    have hind : ∀ t : ℕ, t ≤ q →
        (∀ u : Fin n, dirDist D hsc v₀ u ≤ t → sh u ≤ t * k) ∧
        t * d + 1 ≤ (Finset.univ.filter fun w : Fin n => dirDist D hsc v₀ w ≤ t).card := by
      intro t; induction t with
      | zero =>
          intro _
          refine ⟨fun u hu => ?_, ?_⟩
          · have heq : u = v₀ := ((dirDist_eq_zero_iff D hsc v₀ u).mp (Nat.eq_zero_of_le_zero hu)).symm
            subst heq
            dsimp only [sh]
            have hlt := (g u).isLt
            rw [show (g u).val + L - (g u).val = L by omega, Nat.mod_self]; omega
          · have hmem : v₀ ∈ Finset.univ.filter fun w : Fin n => dirDist D hsc v₀ w ≤ 0 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dirDist_self]⟩
            have h1 := Finset.card_pos.mpr ⟨v₀, hmem⟩
            omega
      | succ t ih =>
          intro htq
          obtain ⟨ih_sh, ih_card⟩ := ih (by omega)
          have hsh_succ : ∀ u : Fin n, dirDist D hsc v₀ u ≤ t + 1 → sh u ≤ (t + 1) * k := by
            intro u hu
            by_cases hle : dirDist D hsc v₀ u ≤ t
            · exact (ih_sh u hle).trans (by nlinarith)
            · have heq : dirDist D hsc v₀ u = t + 1 := by omega
              have hw := dirDist_hasWalk D hsc v₀ u
              rw [heq] at hw
              -- Extract the penultimate vertex `x` (`D.hasWalk t v₀ x` and `D.adj x u = true`)!
              have hsnoc : ∀ (s : ℕ) (a b : Fin n), D.hasWalk (s + 1) a b →
                  ∃ x : Fin n, D.hasWalk s a x ∧ D.adj x b = true := by
                intro s; induction s with
                | zero => intro a b ⟨z, haz, hzb⟩; change z = b at hzb; subst hzb; exact ⟨a, rfl, haz⟩
                | succ s ihs =>
                    intro a b ⟨z, haz, hzb⟩
                    obtain ⟨x, hzx, hxb⟩ := ihs z b hzb
                    exact ⟨x, ⟨z, haz, hzx⟩, hxb⟩
              obtain ⟨x, hwx, hxu⟩ := hsnoc t v₀ u hw
              have hdx : dirDist D hsc v₀ x ≤ t := dirDist_le_of_hasWalk D hsc hwx
              have hshx : sh x ≤ t * k := ih_sh x hdx
              have hltL : sh x + k < L := by nlinarith
              rw [hsh_add x u hxu hltL]
              have hδ := hshift x u hxu
              nlinarith
          refine ⟨hsh_succ, ?_⟩
          let Bt : Finset (Fin n) := Finset.univ.filter fun w : Fin n => dirDist D hsc v₀ w ≤ t
          let Bt1 : Finset (Fin n) := Finset.univ.filter fun w : Fin n => dirDist D hsc v₀ w ≤ t + 1
          have hBt_ne : Bt.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dirDist_self]⟩⟩
          obtain ⟨u_max, hu_max_mem, hu_max_ge⟩ := Finset.exists_max_image Bt sh hBt_ne
          let S_top : Finset (Fin n) := Bt.filter fun u => sh u = sh u_max
          have hStop_ne : S_top.Nonempty := ⟨u_max, Finset.mem_filter.mpr ⟨hu_max_mem, rfl⟩⟩
          have hStop_same_g : ∀ u ∈ S_top, g u = g u_max := fun u hu => by
            have hsh_eq : sh u = sh u_max := (Finset.mem_filter.mp hu).2
            have hu_lt := (g u).isLt; have hum_lt := (g u_max).isLt; have hv_lt := (g v₀).isLt
            apply Fin.ext
            dsimp only [sh] at hsh_eq
            have hmod_eq : (((g u).val + L - (g v₀).val) + (g v₀).val) % L =
                (((g u_max).val + L - (g v₀).val) + (g v₀).val) % L := by
              rw [Nat.add_mod, hsh_eq, ← Nat.add_mod]
            rw [show ((g u).val + L - (g v₀).val) + (g v₀).val = (g u).val + L by omega,
                show ((g u_max).val + L - (g v₀).val) + (g v₀).val = (g u_max).val + L by omega,
                Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hum_lt] at hmod_eq
            exact hmod_eq
          obtain ⟨ut, hut_mem, hut_sink⟩ := m47_acyclic_exists_sink D S_top hStop_ne (fun r hr p hpS hcl hadj =>
            hacyc (g u_max) r hr p (fun i => hStop_same_g (p i) (hpS i)) hcl hadj)
          have hut_Bt : ut ∈ Bt := (Finset.mem_filter.mp hut_mem).1
          have hut_sh : sh ut = sh u_max := (Finset.mem_filter.mp hut_mem).2
          have hut_sh_le : sh ut ≤ t * k := ih_sh ut (Finset.mem_filter.mp hut_Bt).2
          have hdisj : Disjoint Bt (D.outNbrs ut) := Finset.disjoint_left.mpr fun w hwB hwO => by
            have hutw : D.adj ut w = true := (Finset.mem_filter.mp hwO).2
            have hltL : sh ut + k < L := by nlinarith
            have hshw := hsh_add ut w hutw hltL
            have hw_le : sh w ≤ sh u_max := hu_max_ge w hwB
            have hδ0 : ((g w).val + L - (g ut).val) % L = 0 := by omega
            have hw_top : w ∈ S_top := Finset.mem_filter.mpr ⟨hwB, by omega⟩
            rw [hut_sink w hw_top] at hutw; cases hutw
          have hsub : Bt ∪ D.outNbrs ut ⊆ Bt1 := fun w hw => by
            rcases Finset.mem_union.mp hw with hwB | hwO
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_succ_of_le (Finset.mem_filter.mp hwB).2⟩
            · have hutw : D.adj ut w = true := (Finset.mem_filter.mp hwO).2
              have hdt : dirDist D hsc v₀ ut ≤ t := (Finset.mem_filter.mp hut_Bt).2
              have hdw : dirDist D hsc v₀ w ≤ t + 1 :=
                (dirDist_triangle D hsc v₀ ut w).trans (by rw [dirDist_eq_one_of_adj D hsc hutw]; omega)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdw⟩
          have hcard := (Finset.card_le_card hsub)
          rw [Finset.card_union_of_disjoint hdisj] at hcard
          have hd_ut : d ≤ (D.outNbrs ut).card := hdeg ut
          calc (t + 1) * d + 1 = (t * d + 1) + d := by ring
            _ ≤ Bt.card + (D.outNbrs ut).card := Nat.add_le_add ih_card hd_ut
            _ ≤ Bt1.card := hcard
    by_cases hmq : m ≤ q
    · rw [min_eq_left hmq]; exact (hind m hmq).2
    · rw [min_eq_right (by omega : q ≤ m)]
      refine (hind q le_rfl).2.trans (Finset.card_le_card fun w hw => ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.trans (by omega)⟩
  refine ⟨hball, fun {β} hβ => ?_⟩
  let M : ℝ := 1 + (d : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)
  have hM_pos : 0 < M := by
    have : 0 ≤ (d : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) :=
      mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    linarith
  exact gibbsPerron_collatz_wielandt_lower hn D hsc β (u := fun _ => (1 : ℝ))
    (fun _ => zero_lt_one) hM_pos (fun v => by
      simp only [mul_one, gibbsKernel, Matrix.of_apply]
      simpa [M] using m47_row_gibbs_ge_of_ball_growth D hsc v d (hball v) hβ)

/-- **Theorem 3B (`V69` — Unconditional `k = 1` Cyclic-Block Blowup AM–GM Closure):**
    Let `D` be partitioned by `blk : Fin n → Fin L` (`L ≥ q + 1`) into nonempty blocks of sizes
    `s r = |blk⁻¹(r)| ≥ 1` with full forward bipartite arcs `blk u + 1 = blk w → D.adj u w = true`
    (cyclic mod `L`), internal degree parameter `a r` obeying `a r + s (r + 1) ≥ d`, and inner
    block row-sum dominance `1 + a r * S_q ≤ ∑_{y : blk y = r} exp(-β d_D(x, y))` for every
    `x ∈ blk⁻¹(r)` (automatic for independent sets, VT, `δ⁺ ≥ 2`, and circular DAG-graded blocks!).
    Then `sinkhornBenchmark q d β ≤ gibbsPerronFreeEnergy D hsc β` for **ALL `β ≥ 0`**,
    unconditionally closing ALL `W_d^{(L)}` bottleneck graphs! -/
theorem cyclic_block_k1_amgm_gibbsPerron_closure {n q L d : ℕ} (hn : 0 < n) (hq : 1 ≤ q)
    (hL : q + 1 ≤ L) (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (blk : Fin n → Fin L)
    (hblk_ne : ∀ r : Fin L, (Finset.univ.filter fun x : Fin n => blk x = r).Nonempty)
    (hcyc_arc : ∀ u w : Fin n, ((blk u).val + 1) % L = (blk w).val → D.adj u w = true)
    (a : Fin L → ℕ)
    (hdeg_blk : ∀ r : Fin L, d ≤ a r + (Finset.univ.filter fun x : Fin n => blk x = ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩).card)
    {β : ℝ} (hβ : 0 ≤ β)
    (hinner : ∀ (r : Fin L) (x : Fin n), blk x = r →
      1 + (a r : ℝ) * (∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)) ≤
        ∑ y ∈ Finset.univ.filter (fun y : Fin n => blk y = r),
          Real.exp (-β * (dirDist D hsc x y : ℝ))) :
    sinkhornBenchmark q (d : ℝ) β ≤ gibbsPerronFreeEnergy D hsc β := by
  have hL_pos : 0 < L := by omega
  let u : ℝ := Real.exp (-β)
  have hu_pos : 0 < u := Real.exp_pos _
  let Sq : ℝ := ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)
  have hSq_eq : Sq = ∑ m ∈ Finset.Icc 1 q, u ^ m :=
    Finset.sum_congr rfl fun m _ => by dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hSq_pos : 0 < Sq := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
  let s : Fin L → ℝ := fun r => ((Finset.univ.filter fun x : Fin n => blk x = r).card : ℝ)
  have hs_pos : ∀ r : Fin L, 0 < s r := fun r => by dsimp only [s]; exact_mod_cast Finset.card_pos.mpr (hblk_ne r)
  let shift (r : Fin L) (m : ℕ) : Fin L := ⟨(r.val + m) % L, Nat.mod_lt _ hL_pos⟩
  -- For `1 ≤ m ≤ q` and `blk x = r`, `blk y = shift r m`, we have `dirDist D hsc x y ≤ m`!
  have hdist_blk : ∀ (m : ℕ) (r : Fin L) (x y : Fin n), 1 ≤ m → blk x = r → blk y = shift r m →
      dirDist D hsc x y ≤ m := by
    intro m; induction m with
    | zero => intro _ _ _ hm; omega
    | succ m ih =>
        intro r x y _ hbx hby
        cases m with
        | zero =>
            have harc : D.adj x y = true := hcyc_arc x y (by rw [hbx, hby])
            exact (dirDist_eq_one_of_adj D hsc harc).le
        | succ m =>
            obtain ⟨z, hz⟩ := hblk_ne (shift r (m + 1))
            have hbz : blk z = shift r (m + 1) := (Finset.mem_filter.mp hz).2
            have hxz : dirDist D hsc x z ≤ m + 1 := ih r x z (by omega) hbx hbz
            have hzy : D.adj z y = true := hcyc_arc z y (by
              rw [hbz, hby]; dsimp [shift]
              rw [Nat.mod_add_mod, add_assoc])
            exact (dirDist_triangle D hsc x z y).trans (by rw [dirDist_eq_one_of_adj D hsc hzy]; omega)
  -- Quotient matrix `M : Matrix (Fin L) (Fin L) ℝ`!
  let M : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun r c =>
    let δ := (c.val + L - r.val) % L
    if δ = 0 then 1 + (a r : ℝ) * Sq
    else if δ ≤ q then u ^ δ * s c
    else 0
  have hM_nn : ∀ r c : Fin L, 0 ≤ M r c := fun r c => by
    dsimp only [M, Matrix.of_apply]
    split_ifs
    · have : 0 ≤ (a r : ℝ) * Sq := mul_nonneg (Nat.cast_nonneg _) hSq_pos.le; linarith
    · exact mul_nonneg (pow_nonneg hu_pos.le _) (hs_pos c).le
    · exact le_rfl
  have hM_diag_pos : ∀ r : Fin L, 0 < M r r := fun r => by
    dsimp only [M, Matrix.of_apply]
    have h0 : (r.val + L - r.val) % L = 0 := by
      have := r.isLt; rw [show r.val + L - r.val = L by omega, Nat.mod_self]
    simp only [h0, ↓reduceIte]
    have : 0 ≤ (a r : ℝ) * Sq := mul_nonneg (Nat.cast_nonneg _) hSq_pos.le; linarith
  have hM_step_pos : ∀ r : Fin L, 0 < M r (shift r 1) := fun r => by
    dsimp only [M, Matrix.of_apply, shift]
    have h1 : ((r.val + 1) % L + L - r.val) % L = 1 := by
      have hrt := r.isLt
      by_cases hlast : r.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlast, show r.val + 1 + L - r.val = L + 1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · have heq : r.val + 1 = L := by omega
        rw [heq, Nat.mod_self, zero_add, show L - r.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    simp only [h1, show (1 : ℕ) ≠ 0 by omega, hq, ↓reduceIte, pow_one]
    exact mul_pos hu_pos (hs_pos _)
  -- Step 1: Via Hahn–Banach separation + AM–GM, `∃ v ∈ Δ_L` with `λ * v ≤ M *ᵥ v` (`λ = 1 + d * Sq`)!
  let lam : ℝ := 1 + (d : ℝ) * Sq
  have hlam_pos : 0 < lam := by
    have : 0 ≤ (d : ℝ) * Sq := mul_nonneg (Nat.cast_nonneg _) hSq_pos.le; linarith
  have hex_subeig : ∃ v : Fin L → ℝ, (∀ r, 0 ≤ v r) ∧ (∑ r, v r = 1) ∧
      ∀ r : Fin L, lam * v r ≤ (M *ᵥ v) r := by
    let Δ : Set (Fin L → ℝ) := {v | (∀ r, 0 ≤ v r) ∧ ∑ r, v r = 1}
    let K : Set (Fin L → ℝ) := {z | ∃ v ∈ Δ, ∀ r, z r ≤ (M *ᵥ v) r - lam * v r}
    have hΔ_conv : Convex ℝ Δ := fun v hv w hw t1 t2 ht1 ht2 h12 =>
      ⟨fun r => add_nonneg (mul_nonneg ht1 (hv.1 r)) (mul_nonneg ht2 (hw.1 r)), by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hv.2, hw.2, mul_one, h12]⟩
    have hK_conv : Convex ℝ K := by
      rintro z1 ⟨v1, hv1, hz1⟩ z2 ⟨v2, hv2, hz2⟩ t1 t2 ht1 ht2 h12
      refine ⟨t1 • v1 + t2 • v2, hΔ_conv hv1 hv2 ht1 ht2 h12, fun r => ?_⟩
      have hlin : (M *ᵥ (t1 • v1 + t2 • v2)) r - lam * (t1 • v1 + t2 • v2) r =
          t1 * ((M *ᵥ v1) r - lam * v1 r) + t2 * ((M *ᵥ v2) r - lam * v2 r) := by
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mul_add, Finset.sum_add_distrib]
        have h1 : ∑ c, M r c * (t1 * v1 c) = t1 * ∑ c, M r c * v1 c := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        have h2 : ∑ c, M r c * (t2 * v2 c) = t2 * ∑ c, M r c * v2 c := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [h1, h2]; ring
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left (hz1 r) ht1) (mul_le_mul_of_nonneg_left (hz2 r) ht2)
    have hΔ_comp : IsCompact Δ := by
      have hsub : Δ ⊆ Set.univ.pi fun _ : Fin L => Set.Icc (0 : ℝ) 1 := fun v hv r _ =>
        ⟨hv.1 r, by rw [← hv.2]; exact Finset.single_le_sum (fun c _ => hv.1 c) (Finset.mem_univ r)⟩
      refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
      have hΔ_eq : Δ = (⋂ r : Fin L, {v : Fin L → ℝ | 0 ≤ v r}) ∩ {v : Fin L → ℝ | ∑ r, v r = 1} := by
        ext v; simp [Δ]
      rw [hΔ_eq]
      exact (isClosed_iInter fun r : Fin L =>
          isClosed_le (continuous_const : Continuous fun _ : Fin L → ℝ => (0 : ℝ)) (continuous_apply r)).inter
        (isClosed_eq (continuous_finsetSum (Finset.univ : Finset (Fin L)) fun r _ => continuous_apply r)
          (continuous_const : Continuous fun _ : Fin L → ℝ => (1 : ℝ)))
    have hK_closed : IsClosed K := by
      rw [← isSeqClosed_iff_isClosed]
      intro zs z hzs hlim
      choose vs hvs_mem hvs_le using hzs
      obtain ⟨v, hv_mem, φ, hφ_mono, hφ_lim⟩ := hΔ_comp.tendsto_subseq hvs_mem
      refine ⟨v, hv_mem, fun r => ?_⟩
      have h1 := (tendsto_pi_nhds.mp (hlim.comp hφ_mono.tendsto_atTop)) r
      have h2 : Filter.Tendsto (fun k => (M *ᵥ vs (φ k)) r - lam * vs (φ k) r) Filter.atTop
          (nhds ((M *ᵥ v) r - lam * v r)) := by
        have hcont : Continuous fun w : Fin L → ℝ => (M *ᵥ w) r - lam * w r :=
          (continuous_finsetSum Finset.univ fun c _ => continuous_const.mul (continuous_apply c)).sub
            (continuous_const.mul (continuous_apply r))
        exact hcont.continuousAt.tendsto.comp hφ_lim
      exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun k => hvs_le (φ k) r)
    by_cases h0K : (0 : Fin L → ℝ) ∈ K
    · obtain ⟨v, hv_mem, hv_le⟩ := h0K
      exact ⟨v, hv_mem.1, hv_mem.2, fun r => by have := hv_le r; simp only [Pi.zero_apply] at this; linarith⟩
    · exfalso
      obtain ⟨f, t_sep, hf_lt, h0_gt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed h0K
      have hf_eq : ∀ z : Fin L → ℝ, f z = ∑ r : Fin L, f (Pi.single r 1) * z r := fun z => by
        conv_lhs => rw [show z = ∑ r : Fin L, z r • (Pi.single r (1 : ℝ) : Fin L → ℝ) by
          ext c; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul, mul_comm]
      let π : Fin L → ℝ := fun r => f (Pi.single r 1)
      have hπ_nn : ∀ r : Fin L, 0 ≤ π r := fun r => by
        by_contra hneg; push Not at hneg
        let v0 : Fin L → ℝ := fun c => if c = ⟨0, hL_pos⟩ then 1 else 0
        have hv0 : v0 ∈ Δ := ⟨fun c => by dsimp [v0]; split_ifs <;> norm_num, by simp [v0]⟩
        let z0 : Fin L → ℝ := fun c => (M *ᵥ v0) c - lam * v0 c
        have hz0 : z0 ∈ K := ⟨v0, hv0, fun _ => le_rfl⟩
        let C_big : ℝ := (|f z0| + |t_sep| + 1) / (-π r)
        have hC_pos : 0 < C_big := div_pos (by positivity) (by linarith)
        let z1 : Fin L → ℝ := z0 - C_big • Pi.single r 1
        have hz1 : z1 ∈ K := ⟨v0, hv0, fun c => by
          dsimp only [z1, z0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [Pi.single_apply]
          split_ifs <;> linarith⟩
        have hlt := hf_lt z1 hz1
        have hval : f z1 = f z0 - C_big * π r := by
          dsimp only [z1]; rw [map_sub, map_smul, smul_eq_mul]
        have hcalc : -C_big * π r = |f z0| + |t_sep| + 1 := by
          dsimp only [C_big]; field_simp [ne_of_lt hneg]
        have h1 : f z0 ≥ -|f z0| := neg_abs_le (f z0)
        have h2 : t_sep ≤ |t_sep| := le_abs_self t_sep
        linarith
      have hstrict : ∀ c : Fin L, ∑ r : Fin L, π r * M r c < lam * π c := fun c => by
        let vc : Fin L → ℝ := Pi.single c 1
        have hvc : vc ∈ Δ := ⟨fun r => by dsimp only [vc]; rw [Pi.single_apply]; split_ifs <;> norm_num, by
          simp [vc, Pi.single_apply]⟩
        let zc : Fin L → ℝ := fun r => (M *ᵥ vc) r - lam * vc r
        have hzc : zc ∈ K := ⟨vc, hvc, fun _ => le_rfl⟩
        have hlt : f zc < 0 := lt_trans (hf_lt zc hzc) (by simpa using h0_gt)
        rw [hf_eq] at hlt
        have hM_vc : ∀ r : Fin L, (M *ᵥ vc) r = M r c := fun r => by
          simp only [Matrix.mulVec, dotProduct, vc, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hsum_eq : ∑ r : Fin L, π r * zc r = (∑ r : Fin L, π r * M r c) - lam * π c := by
          simp_rw [zc, hM_vc, mul_sub, Finset.sum_sub_distrib]
          congr 1
          simp only [vc, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        linarith
      -- `π` cannot be identically `0`, and by cyclic propagation `∀ r, 0 < π r`!
      have hπ_ex_pos : ∃ r0 : Fin L, 0 < π r0 := by
        by_contra hall; push Not at hall
        have h0 : ∀ r : Fin L, π r = 0 := fun r => le_antisymm (hall r) (hπ_nn r)
        have hlt := hstrict ⟨0, hL_pos⟩
        simp [h0] at hlt
      obtain ⟨r0, hr0⟩ := hπ_ex_pos
      have hprop : ∀ t : ℕ, 0 < π (shift r0 t) := by
        intro t; induction t with
        | zero =>
            have h0 : shift r0 0 = r0 := Fin.ext (by simp [shift, Nat.mod_eq_of_lt r0.isLt])
            rw [h0]; exact hr0
        | succ t ih =>
            have hsh : shift r0 (t + 1) = shift (shift r0 t) 1 := Fin.ext (by
              simp [shift, Nat.mod_add_mod, add_assoc])
            rw [hsh]
            have hlt := hstrict (shift (shift r0 t) 1)
            have hterm : 0 < π (shift r0 t) * M (shift r0 t) (shift (shift r0 t) 1) :=
              mul_pos ih (hM_step_pos (shift r0 t))
            have hle : π (shift r0 t) * M (shift r0 t) (shift (shift r0 t) 1) ≤
                ∑ r : Fin L, π r * M r (shift (shift r0 t) 1) :=
              Finset.single_le_sum (fun r _ => mul_nonneg (hπ_nn r) (hM_nn r _)) (Finset.mem_univ _)
            nlinarith
      have hπ_pos : ∀ c : Fin L, 0 < π c := fun c => by
        let t := (c.val + L - r0.val) % L
        have hceq : shift r0 t = c := Fin.ext (by
          dsimp [shift, t]
          rw [Nat.add_mod_mod]
          have h1 := r0.isLt; have h2 := c.isLt
          rw [show r0.val + (c.val + L - r0.val) = c.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2])
        rw [← hceq]; exact hprop t
      -- Now apply the 6-line AM–GM contradiction (`z - 1 ≥ log z`)!
      let prev (c : Fin L) (m : ℕ) : Fin L := ⟨(c.val + L - m % L) % L, Nat.mod_lt _ hL_pos⟩
      have hrow_amgm : ∀ c : Fin L,
          ∑ m ∈ Finset.Icc 1 q, u ^ m * ((π (prev c m) * s c) / (π c * s (shift c 1))) < Sq := fun c => by
        have hlt := hstrict c
        have hsplit_sum : ∑ r : Fin L, π r * M r c =
            π c * (1 + (a c : ℝ) * Sq) + ∑ m ∈ Finset.Icc 1 q, π (prev c m) * (u ^ m * s c) := by
          -- Split `r = c` plus `r = prev c m` (`1 ≤ m ≤ q`), all other entries of `M r c` are `0`!
          have hdiag_val : M c c = 1 + (a c : ℝ) * Sq := by
            dsimp only [M, Matrix.of_apply]
            have h0 : (c.val + L - c.val) % L = 0 := by
              have := c.isLt; rw [show c.val + L - c.val = L by omega, Nat.mod_self]
            simp only [h0, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), hdiag_val]
          congr 1
          let Img : Finset (Fin L) := (Finset.Icc 1 q).image (fun m => prev c m)
          have hImg_sub : Img ⊆ Finset.univ.erase c := fun r hr => by
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
            have hm1 := (Finset.mem_Icc.mp hm).1; have hmq := (Finset.mem_Icc.mp hm).2
            refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ _⟩
            have hval := congrArg Fin.val heq
            dsimp only [prev] at hval
            rw [Nat.mod_eq_of_lt (by omega : m < L)] at hval
            have hc_lt := c.isLt
            by_cases hle : m ≤ c.val
            · rw [show c.val + L - m = (c.val - m) + L by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hval; omega
            · rw [Nat.mod_eq_of_lt (by omega : c.val + L - m < L)] at hval; omega
          have hzero : ∀ r ∈ Finset.univ.erase c, r ∉ Img → π r * M r c = 0 := fun r hr hnot => by
            have hrc : r ≠ c := (Finset.mem_erase.mp hr).1
            have hδ_pos : 0 < (c.val + L - r.val) % L := by
              by_contra h0; push Not at h0
              have hmod0 : (c.val + L - r.val) % L = 0 := Nat.eq_zero_of_le_zero h0
              have hc_lt := c.isLt; have hr_lt := r.isLt
              by_cases hle : r.val ≤ c.val
              · rw [show c.val + L - r.val = (c.val - r.val) + L by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at hmod0
                exact hrc (Fin.ext (by omega))
              · rw [Nat.mod_eq_of_lt (by omega : c.val + L - r.val < L)] at hmod0; omega
            have hδ_gt : q < (c.val + L - r.val) % L := by
              by_contra hle; push Not at hle
              let m := (c.val + L - r.val) % L
              have hm : m ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨by omega, hle⟩
              have hprev : prev c m = r := Fin.ext (by
                dsimp only [prev, m]
                have hc_lt := c.isLt; have hr_lt := r.isLt
                have hm_lt : (c.val + L - r.val) % L < L := Nat.mod_lt _ hL_pos
                rw [Nat.mod_eq_of_lt hm_lt]
                by_cases hrc_le : r.val ≤ c.val
                · have hinner : (c.val + L - r.val) % L = c.val - r.val := by
                    rw [show c.val + L - r.val = (c.val - r.val) + L by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]
                  rw [hinner, show c.val + L - (c.val - r.val) = r.val + L by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
                · rw [Nat.mod_eq_of_lt (by omega : c.val + L - r.val < L),
                    show c.val + L - (c.val + L - r.val) = r.val by omega, Nat.mod_eq_of_lt hr_lt])
              exact hnot (Finset.mem_image.mpr ⟨m, hm, hprev⟩)
            dsimp only [M, Matrix.of_apply]
            have hne0 : (c.val + L - r.val) % L ≠ 0 := by omega
            have hnotle : ¬((c.val + L - r.val) % L ≤ q) := by omega
            simp only [hne0, hnotle, ↓reduceIte, mul_zero]
          rw [← Finset.sum_subset hImg_sub hzero]
          symm
          refine Finset.sum_bij (fun m _ => prev c m)
            (fun m hm => Finset.mem_image_of_mem _ hm)
            (fun m1 hm1 m2 hm2 heq => by
              have h1 := Finset.mem_Icc.mp hm1; have h2 := Finset.mem_Icc.mp hm2
              have hv := congrArg Fin.val heq; dsimp only [prev] at hv
              rw [Nat.mod_eq_of_lt (by omega : m1 < L), Nat.mod_eq_of_lt (by omega : m2 < L)] at hv
              have hc_lt := c.isLt
              by_cases hle1 : m1 ≤ c.val <;> by_cases hle2 : m2 ≤ c.val
              · rw [show c.val + L - m1 = (c.val - m1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
                    show c.val + L - m2 = (c.val - m2) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
              · rw [show c.val + L - m1 = (c.val - m1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega : c.val + L - m2 < L)] at hv; omega
              · rw [Nat.mod_eq_of_lt (by omega : c.val + L - m1 < L),
                    show c.val + L - m2 = (c.val - m2) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
              · rw [Nat.mod_eq_of_lt (by omega : c.val + L - m1 < L),
                    Nat.mod_eq_of_lt (by omega : c.val + L - m2 < L)] at hv; omega)
            (fun r hr => by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr; exact ⟨m, hm, rfl⟩)
            (fun m hm => by
              have h1 := Finset.mem_Icc.mp hm
              have hδ : (c.val + L - (prev c m).val) % L = m := by
                dsimp only [prev]
                rw [Nat.mod_eq_of_lt (by omega : m < L)]
                have hc_lt := c.isLt
                by_cases hle : m ≤ c.val
                · have hinner : (c.val + L - m) % L = c.val - m := by
                    rw [show c.val + L - m = (c.val - m) + L by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]
                  rw [hinner, show c.val + L - (c.val - m) = m + L by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · rw [Nat.mod_eq_of_lt (by omega : c.val + L - m < L),
                    show c.val + L - (c.val + L - m) = m by omega, Nat.mod_eq_of_lt (by omega)]
              dsimp only [M, Matrix.of_apply]
              rw [hδ]
              have hne0 : m ≠ 0 := by omega
              simp only [hne0, h1.2, ↓reduceIte])
        rw [hsplit_sum] at hlt
        have hdeg_R : (d : ℝ) ≤ (a c : ℝ) + s (shift c 1) := by
          dsimp only [s, shift]; exact_mod_cast hdeg_blk c
        have hsub_lt : ∑ m ∈ Finset.Icc 1 q, π (prev c m) * (u ^ m * s c) <
            (π c * s (shift c 1)) * Sq := by
          dsimp only [lam] at hlt
          have h1 : ((d : ℝ) - (a c : ℝ)) * Sq ≤ s (shift c 1) * Sq :=
            mul_le_mul_of_nonneg_right (by linarith) hSq_pos.le
          have h2 := mul_le_mul_of_nonneg_left h1 (hπ_pos c).le
          nlinarith
        have hden_pos : 0 < π c * s (shift c 1) := mul_pos (hπ_pos c) (hs_pos (shift c 1))
        have hdiv := div_lt_div_of_pos_right hsub_lt hden_pos
        rw [mul_div_cancel_left₀ _ hden_pos.ne', Finset.sum_div] at hdiv
        have heq_l : ∑ m ∈ Finset.Icc 1 q, π (prev c m) * (u ^ m * s c) / (π c * s (shift c 1)) =
            ∑ m ∈ Finset.Icc 1 q, u ^ m * ((π (prev c m) * s c) / (π c * s (shift c 1))) :=
          Finset.sum_congr rfl fun m _ => by ring
        rwa [heq_l] at hdiv
      -- Sum `hrow_amgm c` over `c : Fin L`, swap sums, and apply `z - 1 ≥ log z`!
      have htot_lt : ∑ c : Fin L, ∑ m ∈ Finset.Icc 1 q,
          u ^ m * ((π (prev c m) * s c) / (π c * s (shift c 1)) - 1) < 0 := by
        have hsum_lt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin L)))
          ⟨⟨0, hL_pos⟩, Finset.mem_univ _⟩ (fun c _ => hrow_amgm c)
        have hlhs_eq : ∑ c : Fin L, ∑ m ∈ Finset.Icc 1 q,
            u ^ m * ((π (prev c m) * s c) / (π c * s (shift c 1)) - 1) =
            (∑ c : Fin L, ∑ m ∈ Finset.Icc 1 q, u ^ m * ((π (prev c m) * s c) / (π c * s (shift c 1)))) -
              ∑ _c : Fin L, Sq := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← hSq_eq]
        linarith
      rw [Finset.sum_comm] at htot_lt
      have htot_ge : 0 ≤ ∑ m ∈ Finset.Icc 1 q, ∑ c : Fin L,
          u ^ m * ((π (prev c m) * s c) / (π c * s (shift c 1)) - 1) := by
        refine Finset.sum_nonneg fun m _ => ?_
        rw [← Finset.mul_sum]
        refine mul_nonneg (pow_nonneg hu_pos.le m) ?_
        have hlog_ge : ∑ c : Fin L, Real.log ((π (prev c m) * s c) / (π c * s (shift c 1))) ≤
            ∑ c : Fin L, ((π (prev c m) * s c) / (π c * s (shift c 1)) - 1) :=
          Finset.sum_le_sum fun c _ => Real.log_le_sub_one_of_pos
            (div_pos (mul_pos (hπ_pos _) (hs_pos _)) (mul_pos (hπ_pos _) (hs_pos _)))
        have hlog_zero : ∑ c : Fin L, Real.log ((π (prev c m) * s c) / (π c * s (shift c 1))) = 0 := by
          have hpt : ∀ c : Fin L, Real.log ((π (prev c m) * s c) / (π c * s (shift c 1))) =
              (Real.log (π (prev c m)) - Real.log (π c)) + (Real.log (s c) - Real.log (s (shift c 1))) := fun c => by
            rw [Real.log_div (mul_pos (hπ_pos _) (hs_pos _)).ne' (mul_pos (hπ_pos _) (hs_pos _)).ne',
              Real.log_mul (hπ_pos _).ne' (hs_pos _).ne',
              Real.log_mul (hπ_pos _).ne' (hs_pos _).ne']; ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have hbij1 : ∑ c : Fin L, Real.log (π (prev c m)) = ∑ c : Fin L, Real.log (π c) := by
            refine Finset.sum_bij (fun c _ => prev c m) (fun _ _ => Finset.mem_univ _)
              (fun c1 _ c2 _ heq => Fin.ext (by
                have hv := congrArg Fin.val heq; dsimp only [prev] at hv
                have h1 := c1.isLt; have h2 := c2.isLt; have hm := Nat.mod_lt m hL_pos
                have ha := congrArg (fun x => (x + m % L) % L) hv
                rw [Nat.mod_add_mod, Nat.mod_add_mod,
                  show c1.val + L - m % L + m % L = c1.val + L by omega,
                  show c2.val + L - m % L + m % L = c2.val + L by omega,
                  Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ha
                exact ha))
              (fun c _ => ⟨shift c (m % L), Finset.mem_univ _, Fin.ext (by
                dsimp [prev, shift]
                have hc := c.isLt; have hm := Nat.mod_lt m hL_pos
                by_cases hsum : c.val + m % L < L
                · rw [Nat.mod_eq_of_lt hsum, show c.val + m % L + L - m % L = c.val + L by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hc]
                · have hsub : (c.val + m % L) % L = c.val + m % L - L := by
                    calc (c.val + m % L) % L = ((c.val + m % L - L) + L) % L := by congr 1; omega
                      _ = (c.val + m % L - L) % L := Nat.add_mod_right _ _
                      _ = c.val + m % L - L := Nat.mod_eq_of_lt (by omega)
                  rw [hsub, show c.val + m % L - L + L - m % L = c.val by omega, Nat.mod_eq_of_lt hc])⟩)
              (fun _ _ => rfl)
          have hbij2 : ∑ c : Fin L, Real.log (s (shift c 1)) = ∑ c : Fin L, Real.log (s c) := by
            refine Finset.sum_bij (fun c _ => shift c 1) (fun _ _ => Finset.mem_univ _)
              (fun c1 _ c2 _ heq => Fin.ext (by
                have hv := congrArg Fin.val heq; dsimp only [shift] at hv
                have h1 := c1.isLt; have h2 := c2.isLt
                by_cases h1l : c1.val + 1 < L <;> by_cases h2l : c2.val + 1 < L
                · rw [Nat.mod_eq_of_lt h1l, Nat.mod_eq_of_lt h2l] at hv; omega
                · have h2e : c2.val + 1 = L := by omega
                  rw [Nat.mod_eq_of_lt h1l, h2e, Nat.mod_self] at hv; omega
                · have h1e : c1.val + 1 = L := by omega
                  rw [h1e, Nat.mod_self, Nat.mod_eq_of_lt h2l] at hv; omega
                · omega))
              (fun c _ => ⟨prev c 1, Finset.mem_univ _, Fin.ext (by
                dsimp [prev, shift]
                rw [Nat.mod_eq_of_lt (by omega : 1 < L)]
                have hc := c.isLt
                by_cases h0 : c.val = 0
                · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
                    show L - 1 + 1 = L by omega, Nat.mod_self]
                · have hinner : (c.val + L - 1) % L = c.val - 1 := by
                    rw [show c.val + L - 1 = (c.val - 1) + L by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]
                  rw [hinner, show c.val - 1 + 1 = c.val by omega, Nat.mod_eq_of_lt hc])⟩)
              (fun _ _ => rfl)
          rw [hbij1, hbij2]; ring
        linarith
      linarith
  -- Step 2: Boost `v ∈ Δ_L` to strictly positive `w := (M ^ L) *ᵥ v` obeying `lam * w ≤ M *ᵥ w`!
  obtain ⟨v, hv_nn, hv_sum, hv_sub⟩ := hex_subeig
  have hpow_nn : ∀ t : ℕ, ∀ r c : Fin L, 0 ≤ (M ^ t) r c := by
    intro t; induction t with
    | zero => intro r c; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ t ih =>
        intro r c; rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (ih r k) (hM_nn k c)
  have hpow_pos : ∀ (t : ℕ) (r : Fin L) (k : ℕ), k ≤ t → 0 < (M ^ t) r (shift r k) := by
    intro t; induction t with
    | zero =>
        intro r k hk
        have hk0 : k = 0 := by omega
        subst hk0
        have h0 : shift r 0 = r := Fin.ext (by simp [shift, Nat.mod_eq_of_lt r.isLt])
        rw [h0, pow_zero, Matrix.one_apply_eq]; exact zero_lt_one
    | succ t ih =>
        intro r k hk
        rw [pow_succ, Matrix.mul_apply]
        by_cases hkt : k ≤ t
        · have hterm : 0 < (M ^ t) r (shift r k) * M (shift r k) (shift r k) :=
            mul_pos (ih r k hkt) (hM_diag_pos (shift r k))
          exact lt_of_lt_of_le hterm (Finset.single_le_sum
            (fun j _ => mul_nonneg (hpow_nn t r j) (hM_nn j _)) (Finset.mem_univ (shift r k)))
        · have hkeq : k = t + 1 := by omega
          subst hkeq
          have hsh : shift r (t + 1) = shift (shift r t) 1 := Fin.ext (by
            simp [shift, Nat.mod_add_mod, add_assoc])
          rw [hsh]
          have hterm : 0 < (M ^ t) r (shift r t) * M (shift r t) (shift (shift r t) 1) :=
            mul_pos (ih r t le_rfl) (hM_step_pos (shift r t))
          exact lt_of_lt_of_le hterm (Finset.single_le_sum
            (fun j _ => mul_nonneg (hpow_nn t r j) (hM_nn j _)) (Finset.mem_univ (shift r t)))
  let w : Fin L → ℝ := (M ^ L) *ᵥ v
  have hw_pos : ∀ r : Fin L, 0 < w r := fun r => by
    obtain ⟨c0, hc0⟩ : ∃ c0 : Fin L, 0 < v c0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ c, v c = 0 := Finset.sum_eq_zero fun c _ => le_antisymm (hall c) (hv_nn c)
      linarith
    let k := (c0.val + L - r.val) % L
    have hk_le : k ≤ L := (Nat.mod_lt _ hL_pos).le
    have hc0_eq : shift r k = c0 := Fin.ext (by
      dsimp [shift, k]; rw [Nat.add_mod_mod]
      have h1 := r.isLt; have h2 := c0.isLt
      rw [show r.val + (c0.val + L - r.val) = c0.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2])
    have hML_pos : 0 < (M ^ L) r c0 := hc0_eq ▸ hpow_pos L r k hk_le
    dsimp only [w, Matrix.mulVec, dotProduct]
    exact lt_of_lt_of_le (mul_pos hML_pos hc0)
      (Finset.single_le_sum (fun c _ => mul_nonneg (hpow_nn L r c) (hv_nn c)) (Finset.mem_univ c0))
  have hw_sub : ∀ r : Fin L, lam * w r ≤ (M *ᵥ w) r := fun r => by
    have hcomm : M *ᵥ ((M ^ L) *ᵥ v) = (M ^ L) *ᵥ (M *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ', pow_succ]
    rw [show w = (M ^ L) *ᵥ v from rfl, hcomm]
    dsimp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hv_sub c) (hpow_nn L r c)
    calc lam * ((M ^ L) r c * v c) = (M ^ L) r c * (lam * v c) := by ring
      _ ≤ (M ^ L) r c * (M *ᵥ v) c := h1
  -- Step 3: Lift `w̃ x := w (blk x) > 0` to `D` and apply `gibbsPerron_collatz_wielandt_lower`!
  refine gibbsPerron_collatz_wielandt_lower hn D hsc β (u := fun x => w (blk x))
    (fun x => hw_pos (blk x)) hlam_pos fun x => ?_
  set r := blk x
  have hfib : ∑ y : Fin n, gibbsKernel D hsc β x y * w (blk y) =
      ∑ c : Fin L, (∑ y ∈ Finset.univ.filter (fun y : Fin n => blk y = c), gibbsKernel D hsc β x y) * w c := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin L))) (g := blk)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
  rw [hfib]
  refine (hw_sub r).trans ?_
  dsimp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (hw_pos c).le
  dsimp only [M, Matrix.of_apply]
  split_ifs with hδ0 hδq
  · have hrc : c = r := Fin.ext (by
      have hr := r.isLt; have hc := c.isLt
      by_cases hle : r.val ≤ c.val
      · rw [show c.val + L - r.val = (c.val - r.val) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hδ0; omega
      · rw [Nat.mod_eq_of_lt (by omega : c.val + L - r.val < L)] at hδ0; omega)
    subst hrc
    simpa [gibbsKernel, Sq] using hinner r x rfl
  · let δ := (c.val + L - r.val) % L
    have hδ1 : 1 ≤ δ := by omega
    have hceq : c = shift r δ := Fin.ext (by
      dsimp [shift, δ]; rw [Nat.add_mod_mod]
      have hr := r.isLt; have hc := c.isLt
      rw [show r.val + (c.val + L - r.val) = c.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc])
    have hterm : ∀ y ∈ Finset.univ.filter (fun y : Fin n => blk y = c),
        u ^ δ ≤ gibbsKernel D hsc β x y := fun y hy => by
      have hdist := hdist_blk δ r x y hδ1 rfl (hceq ▸ (Finset.mem_filter.mp hy).2)
      simp only [gibbsKernel, Matrix.of_apply, u, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hR : (dirDist D hsc x y : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hdist
      nlinarith
    calc u ^ δ * s c = ∑ _y ∈ Finset.univ.filter (fun y : Fin n => blk y = c), u ^ δ := by
          dsimp only [s]; rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin n => blk y = c), gibbsKernel D hsc β x y :=
          Finset.sum_le_sum hterm
  · exact Finset.sum_nonneg fun y _ => (Real.exp_pos _).le

/-- **Theorem 3C (`V69` — ALL Finite Vertex-Transitive `QFree(q)` All-`β` Gibbs–Perron Closure):**
    Every finite nonempty strongly connected vertex-transitive `QFree(q)` digraph (`q ≥ 1`) of
    degree `d` satisfies BOTH uniform Sinkhorn and Gibbs–Perron majorization for ALL `β ≥ 0`!
    Strictly extends Module 40's Cayley closure to non-Cayley vertex-transitive digraphs
    (such as `P_10 ×_cat C_7`). -/
theorem vertexTransitive_allQ_gibbsPerron_closure {n d q : ℕ} (hn : 0 < n) (hq : 1 ≤ q)
    (D : OrientedDigraph n) (hsc : IsStronglyConnected D) (hfree : ¬D.hasDirectedCycleLe q)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v)
    (hdeg : ∀ v : Fin n, (D.outNbrs v).card = d ∧ (D.inNbrs v).card = d)
    {β : ℝ} (hβ : 0 ≤ β) :
    let unif : Fin n → ℝ := fun _ => 1 / (n : ℝ)
    sinkhornBenchmark q (d : ℝ) β ≤ sinkhornFreeEnergy D hsc unif β ∧
    sinkhornBenchmark q (d : ℝ) β ≤ gibbsPerronFreeEnergy D hsc β := by
  intro unif
  -- Pointwise ball growth `min m q * d + 1 ≤ |B_m^+(v)|` from Module 41's `vertexTransitive_qfree_allK_integral_packing_and_pbK`!
  have hball : ∀ (v : Fin n) (m : ℕ), min m q * d + 1 ≤
      (Finset.univ.filter fun w : Fin n => dirDist D hsc v w ≤ m).card := by
    intro v m
    by_cases hm0 : m = 0
    · subst hm0; simp only [Nat.zero_min, Nat.zero_mul, Nat.zero_add]
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dirDist_self]⟩⟩
    · let k := min m q
      have hk1 : 1 ≤ k := by omega
      have hkq : k ≤ q := Nat.min_le_right m q
      have hfree_k : ¬D.hasDirectedCycleLe k := fun ⟨t, ht1, htk, u, hw⟩ =>
        hfree ⟨t, ht1, htk.trans hkq, u, hw⟩
      have hpb := (vertexTransitive_qfree_allK_integral_packing_and_pbK hk1 D hfree_k hvt hdeg v).2.2.2.2
      have hv_not : v ∉ D.kOutBall k v := fun hv => by
        obtain ⟨t, ht1, htk, hw⟩ := (D.cumBall_eq_true_iff k v v).mp (Finset.mem_filter.mp hv).2
        exact hfree_k ⟨t, ht1, htk, v, hw⟩
      have hsub : insert v (D.kOutBall k v) ⊆ Finset.univ.filter fun w : Fin n => dirDist D hsc v w ≤ m := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwB
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dirDist_self]⟩
        · obtain ⟨t, _, htk, hwalk⟩ := (D.cumBall_eq_true_iff k v w).mp (Finset.mem_filter.mp hwB).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (dirDist_le_of_hasWalk D hsc hwalk).trans (htk.trans (Nat.min_le_left m q))⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_not] at hcard
      change min m q * d ≤ (D.kOutBall k v).card at hpb
      omega
  -- By vertex-transitivity, `K(β)` has constant row sums AND constant column sums `Z`!
  let v0 : Fin n := ⟨0, hn⟩
  let Z : ℝ := ∑ w : Fin n, gibbsKernel D hsc β v0 w
  have hZ_ge : 1 + (d : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) ≤ Z := by
    simpa [Z, gibbsKernel] using m47_row_gibbs_ge_of_ball_growth D hsc v0 d (hball v0) hβ
  have hM_pos : 0 < 1 + (d : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) := by
    have : 0 ≤ (d : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) :=
      mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    linarith
  have hZ_pos : 0 < Z := lt_of_lt_of_le hM_pos hZ_ge
  have haut_dist : ∀ (σ : Equiv.Perm (Fin n)),
      (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) →
      ∀ a b : Fin n, dirDist D hsc (σ a) (σ b) = dirDist D hsc a b := by
    intro σ hσ a b
    have hwalk_iff : ∀ t x y, D.hasWalk t (σ x) (σ y) ↔ D.hasWalk t x y := by
      intro t; induction t with
      | zero => intro x y; change σ x = σ y ↔ x = y; exact σ.injective.eq_iff
      | succ t ih =>
          intro x y; constructor
          · rintro ⟨z, hxz, hzy⟩
            refine ⟨σ.symm z, ?_, (ih (σ.symm z) y).mp (by simpa using hzy)⟩
            have h1 : D.adj (σ x) z = D.adj x (σ.symm z) := by simpa using hσ x (σ.symm z)
            exact h1.symm.trans hxz
          · rintro ⟨z, hxz, hzy⟩
            exact ⟨σ z, (hσ x z).trans hxz, (ih z y).mpr hzy⟩
    apply le_antisymm
    · exact dirDist_le_of_hasWalk D hsc ((hwalk_iff _ a b).mpr (dirDist_hasWalk D hsc a b))
    · exact dirDist_le_of_hasWalk D hsc ((hwalk_iff _ a b).mp (dirDist_hasWalk D hsc (σ a) (σ b)))
  have hrow : ∀ i : Fin n, ∑ j : Fin n, gibbsKernel D hsc β i j = Z := fun i => by
    obtain ⟨σ, hσ, hσ0⟩ := hvt v0 i
    subst hσ0
    dsimp only [Z, gibbsKernel, Matrix.of_apply]
    rw [← Equiv.sum_comp σ (fun w => Real.exp (-β * (dirDist D hsc (σ v0) w : ℝ)))]
    exact Finset.sum_congr rfl fun w _ => by rw [haut_dist σ hσ v0 w]
  have hcol : ∀ j : Fin n, ∑ i : Fin n, gibbsKernel D hsc β i j = Z := fun j => by
    have htot : ∑ j' : Fin n, ∑ i : Fin n, gibbsKernel D hsc β i j' = (n : ℝ) * Z := by
      rw [Finset.sum_comm]; simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcol_const : ∀ j' : Fin n, ∑ i : Fin n, gibbsKernel D hsc β i j' =
        ∑ i : Fin n, gibbsKernel D hsc β i j := fun j' => by
      obtain ⟨σ, hσ, hσj⟩ := hvt j j'
      subst hσj
      rw [← Equiv.sum_comp σ (fun i => gibbsKernel D hsc β i (σ j))]
      exact Finset.sum_congr rfl fun i _ => by simp only [gibbsKernel, Matrix.of_apply, haut_dist σ hσ i j]
    simp_rw [hcol_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hconst := constantRowColSum_sinkhorn_eq_gibbsPerron hn D hsc β hZ_pos hrow hcol
  have hlog_le : sinkhornBenchmark q (d : ℝ) β ≤ Real.log Z := Real.log_le_log hM_pos hZ_ge
  exact ⟨hconst.2.symm ▸ hlog_le, hconst.1.symm ▸ hlog_le⟩

/-- **Theorem 3D (`V69` — Diameter-`q` `(q - 1)`-Shortcut-Free All-`β` Gibbs–Perron Closure):**
    For EVERY strongly connected `QFree(q)` digraph `D` (`q ≥ 2`, `∀ i, 1 ≤ D.outDeg i`) of
    diameter `≤ q` (`∀ i j, dirDist D hsc i j ≤ q`) whose forward shells `1, ..., q - 1` have
    no shortcuts (`∀ m, 1 ≤ m → m ≤ q - 1 → ∀ i j, D.hasWalk m i j → dirDist D hsc i j = m`),
    for EVERY stationary distribution `π > 0` of `rwMat D` and Sinkhorn scaling `S` of `D` at
    marginal `π` and `β ≥ 0`:
    `sinkhornBenchmark q (geomOutDeg D π) β ≤ sinkhornFreeEnergy D hsc π β ≤ gibbsPerronFreeEnergy D hsc β`! -/
theorem diameterQ_shortcutFree_gibbsPerron_closure {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (D : OrientedDigraph n) (hsc : IsStronglyConnected D) (hfree : ¬D.hasDirectedCycleLe q)
    (hdeg : ∀ i : Fin n, 1 ≤ D.outDeg i)
    (hdiam : ∀ i j : Fin n, dirDist D hsc i j ≤ q)
    (hsf : ∀ (m : ℕ), 1 ≤ m → m ≤ q - 1 → ∀ i j : Fin n, D.hasWalk m i j → dirDist D hsc i j = m)
    {π : Fin n → ℝ} (hπ : IsProbVec π) (hπ_pos : ∀ i : Fin n, 0 < π i)
    (hstat : IsStationaryFor π (rwMat D))
    {β : ℝ} (hβ : 0 ≤ β)
    (S : Matrix (Fin n) (Fin n) ℝ) (p r : Fin n → ℝ)
    (hS : IsSinkhornScaling D hsc π β S p r) :
    sinkhornBenchmark q (geomOutDeg D π) β ≤ sinkhornFreeEnergy D hsc π β ∧
    sinkhornFreeEnergy D hsc π β ≤ gibbsPerronFreeEnergy D hsc β := by
  have hle_gp : sinkhornFreeEnergy D hsc π β ≤ gibbsPerronFreeEnergy D hsc β :=
    sinkhornFreeEnergy_le_gibbsPerronFreeEnergy hn D hsc hπ β
  refine ⟨?_, hle_gp⟩
  have ⟨hp, hr, hSij, hSrow, _⟩ := hS
  let a : Fin n → ℝ := fun i => p i * r i
  let b : Fin n → ℝ := fun j => p j / r j
  have ha_pos : ∀ i, 0 < a i := fun i => mul_pos (hp i) (hr i)
  have hb_pos : ∀ j, 0 < b j := fun j => div_pos (hp j) (hr j)
  have hS_ab : ∀ i j, S i j = a i * b j * Real.exp (-β * (dirDist D hsc i j : ℝ)) := fun i j => by
    rw [hSij i j]; dsimp [a, b]; ring
  have hSii : ∀ i, S i i = a i * b i := fun i => by
    rw [hS_ab i i, dirDist_self]; simp
  let Φ : ℝ := sinkhornFreeEnergy D hsc π β
  have hΦ_eq : Φ = -∑ i : Fin n, π i * Real.log (a i * b i / π i) := by
    have hval := sinkhorn_variational_eq_neg_log_diag hn D hsc hπ_pos hπ.2 β S p r hS
    dsimp only [Φ]; rw [hval]
    congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hSii i]
  -- Helper: elementary Jensen `∑ p_k * log(f_k / p_k) ≤ log(∑ f_k)` for finite sums!
  have hjensen : ∀ {ι : Type} [Fintype ι] (q_law f : ι → ℝ),
      (∀ k, 0 ≤ q_law k) → (∑ k, q_law k = 1) → (∀ k, 0 ≤ f k) →
      (∀ k, 0 < q_law k → 0 < f k) →
      Real.exp (∑ k, if q_law k = 0 then 0 else q_law k * Real.log (f k / q_law k)) ≤ ∑ k, f k := by
    intro ι _ q_law f hq_nn hq_sum hf_nn hsupp
    let S_tot := ∑ k, f k
    have hS_pos : 0 < S_tot := by
      obtain ⟨k0, hk0⟩ : ∃ k0 : ι, 0 < q_law k0 := by
        by_contra hall; push Not at hall
        have h0 : ∑ k, q_law k = 0 := Finset.sum_eq_zero fun k _ => le_antisymm (hall k) (hq_nn k)
        linarith
      exact lt_of_lt_of_le (hsupp k0 hk0) (Finset.single_le_sum (fun k _ => hf_nn k) (Finset.mem_univ k0))
    have hle : ∑ k, (if q_law k = 0 then 0 else q_law k * Real.log (f k / q_law k)) ≤ Real.log S_tot := by
      have hpt : ∀ k : ι,
          (if q_law k = 0 then 0 else q_law k * Real.log (f k / q_law k)) - q_law k * Real.log S_tot ≤
            f k / S_tot - q_law k := fun k => by
        by_cases hk : q_law k = 0
        · simp only [hk, ↓reduceIte, zero_mul, sub_zero, sub_zero]
          exact div_nonneg (hf_nn k) hS_pos.le
        · have hkp : 0 < q_law k := lt_of_le_of_ne (hq_nn k) (Ne.symm hk)
          have hfp : 0 < f k := hsupp k hkp
          simp only [hk, ↓reduceIte]
          have hlog := Real.log_le_sub_one_of_pos (div_pos hfp (mul_pos hkp hS_pos))
          have hmul := mul_le_mul_of_nonneg_left hlog hkp.le
          have hrhs : q_law k * (f k / (q_law k * S_tot) - 1) = f k / S_tot - q_law k := by
            field_simp [hkp.ne', hS_pos.ne']
          rw [hrhs, Real.log_div hfp.ne' (mul_pos hkp hS_pos).ne',
            Real.log_mul hkp.ne' hS_pos.ne'] at hmul
          rw [Real.log_div hfp.ne' hkp.ne']
          linarith
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul,
        ← Finset.sum_div, div_self hS_pos.ne', sub_self] at hsum
      linarith
    calc Real.exp (∑ k, if q_law k = 0 then 0 else q_law k * Real.log (f k / q_law k))
        ≤ Real.exp (Real.log S_tot) := Real.exp_le_exp.mpr hle
      _ = S_tot := Real.exp_log hS_pos
  -- Bilateral Half-Girth bound `1 + q * d_geom(π) ≤ exp(H(π))` from Module 40!
  have hBHG : 1 + (q : ℝ) * geomOutDeg D π ≤ Real.exp (shannonEntropy π) := by
    have hsf_bhg : ∀ (r s : ℕ), r < s → s ≤ (q + 1) / 2 →
        ∀ (i j : Fin n), D.hasWalk r i j → ¬D.hasWalk s i j := fun r s hrs hsq i j hr hs => by
      have hs_le : s ≤ q - 1 := by omega
      have hds : dirDist D hsc i j = s := hsf s (by omega) hs_le i j hs
      by_cases hr0 : r = 0
      · subst hr0; change i = j at hr; subst hr; rw [dirDist_self] at hds; omega
      · have hdr : dirDist D hsc i j = r := hsf r (by omega) (by omega) i j hr
        omega
    have hlog := (bilateral_halfGirth_entropy_ge_log_q_dgeom hn hq D hsc hfree hdeg hsf_bhg hπ_pos hπ.2 hstat).1
    have hpos : 0 < 1 + (q : ℝ) * geomOutDeg D π := by
      have : 0 < geomOutDeg D π := Real.exp_pos _
      positivity
    calc 1 + (q : ℝ) * geomOutDeg D π = Real.exp (Real.log (1 + (q : ℝ) * geomOutDeg D π)) :=
          (Real.exp_log hpos).symm
      _ ≤ Real.exp (shannonEntropy π) := Real.exp_le_exp.mpr hlog
  -- Bound 1: `exp(-Φ) ≤ ∑_i a_i b_i`!
  have hB0 : Real.exp (-Φ) ≤ ∑ i : Fin n, a i * b i := by
    have heq : -Φ = ∑ i : Fin n, if π i = 0 then 0 else π i * Real.log (a i * b i / π i) := by
      rw [hΦ_eq, neg_neg]
      exact Finset.sum_congr rfl fun i _ => by simp [(hπ_pos i).ne']
    rw [heq]
    exact hjensen π (fun i => a i * b i) hπ.1 hπ.2 (fun i => (mul_pos (ha_pos i) (hb_pos i)).le)
      (fun i _ => mul_pos (ha_pos i) (hb_pos i))
  -- Bound 2: `exp(-Φ + H(π)) ≤ (∑_i a_i) * (∑_j b_j)`!
  have hBq : Real.exp (-Φ) * Real.exp (shannonEntropy π) ≤ ∑ i : Fin n, ∑ j : Fin n, a i * b j := by
    rw [← Real.exp_add]
    have hprod_law : ∀ x : Fin n × Fin n, 0 ≤ π x.1 * π x.2 := fun x => mul_nonneg (hπ.1 x.1) (hπ.1 x.2)
    have hprod_sum : ∑ x : Fin n × Fin n, π x.1 * π x.2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hπ.2, mul_one]; exact hπ.2
    have hsum_ab : ∑ x : Fin n × Fin n, a x.1 * b x.2 = ∑ i : Fin n, ∑ j : Fin n, a i * b j :=
      Fintype.sum_prod_type _
    have hexp_eq : -Φ + shannonEntropy π =
        ∑ x : Fin n × Fin n, if π x.1 * π x.2 = 0 then 0
          else (π x.1 * π x.2) * Real.log ((a x.1 * b x.2) / (π x.1 * π x.2)) := by
      rw [Fintype.sum_prod_type, hΦ_eq, neg_neg]
      unfold shannonEntropy
      have hpt : ∀ i j : Fin n,
          (if π i * π j = 0 then 0 else (π i * π j) * Real.log ((a i * b j) / (π i * π j))) =
            π i * π j * (Real.log (a i / π i) + Real.log (b j) - Real.log (π j)) := fun i j => by
        have hpos : 0 < π i * π j := mul_pos (hπ_pos i) (hπ_pos j)
        simp only [hpos.ne', ↓reduceIte]
        rw [Real.log_div (mul_pos (ha_pos i) (hb_pos j)).ne' hpos.ne',
          Real.log_mul (ha_pos i).ne' (hb_pos j).ne',
          Real.log_mul (hπ_pos i).ne' (hπ_pos j).ne',
          Real.log_div (ha_pos i).ne' (hπ_pos i).ne']; ring
      simp_rw [hpt, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA : ∑ i : Fin n, ∑ j : Fin n, π i * π j * Real.log (a i / π i) =
          ∑ i : Fin n, π i * Real.log (a i / π i) :=
        Finset.sum_congr rfl fun i _ => by
          calc ∑ j : Fin n, π i * π j * Real.log (a i / π i)
              = (π i * Real.log (a i / π i)) * ∑ j : Fin n, π j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = π i * Real.log (a i / π i) := by rw [hπ.2, mul_one]
      have hB : ∑ i : Fin n, ∑ j : Fin n, π i * π j * Real.log (b j) =
          ∑ j : Fin n, π j * Real.log (b j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc ∑ i : Fin n, π i * π j * Real.log (b j)
            = (∑ i : Fin n, π i) * (π j * Real.log (b j)) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = π j * Real.log (b j) := by rw [hπ.2, one_mul]
      have hC : ∑ i : Fin n, ∑ j : Fin n, π i * π j * Real.log (π j) =
          ∑ j : Fin n, π j * Real.log (π j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc ∑ i : Fin n, π i * π j * Real.log (π j)
            = (∑ i : Fin n, π i) * (π j * Real.log (π j)) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = π j * Real.log (π j) := by rw [hπ.2, one_mul]
      rw [hA, hB, hC]
      have hcomb : (∑ i : Fin n, π i * Real.log (a i / π i)) + (∑ j : Fin n, π j * Real.log (b j)) =
          ∑ i : Fin n, π i * Real.log (a i * b i / π i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_div (ha_pos i).ne' (hπ_pos i).ne',
          Real.log_div (mul_pos (ha_pos i) (hb_pos i)).ne' (hπ_pos i).ne',
          Real.log_mul (ha_pos i).ne' (hb_pos i).ne']; ring
      linarith
    rw [hexp_eq, ← hsum_ab]
    exact hjensen (fun x : Fin n × Fin n => π x.1 * π x.2) (fun x => a x.1 * b x.2)
      hprod_law hprod_sum (fun x => (mul_pos (ha_pos x.1) (hb_pos x.2)).le)
      (fun x _ => mul_pos (ha_pos x.1) (hb_pos x.2))
  -- Bound 3: for every `1 ≤ m ≤ q - 1`, `exp(-Φ) * d_geom(π) ≤ ∑_{d(i, j) = m} a_i b_j`!
  let P := rwMat D
  have hP_st : IsRowStochastic P := rwMat_isRowStochastic D hdeg
  have hPpow : ∀ m : ℕ, IsRowStochastic (P ^ m) ∧ IsStationaryFor π (P ^ m) := by
    intro m; induction m with
    | zero =>
        exact ⟨⟨fun i j => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num,
          fun i => by simp [pow_zero, Matrix.one_apply]⟩, fun j => by simp [pow_zero, Matrix.one_apply]⟩
    | succ m ih =>
        refine ⟨⟨fun i j => by rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1.1 i k) (hP_st.1 k j),
          fun i => by
            simp_rw [pow_succ, Matrix.mul_apply]; rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum, hP_st.2, mul_one]; exact ih.1.2 i⟩, fun j => by
          simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
          have h1 : ∀ k : Fin n, ∑ i : Fin n, π i * ((P ^ m) i k * P k j) =
              (∑ i : Fin n, π i * (P ^ m) i k) * P k j := fun k => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [Finset.sum_congr rfl fun k _ => by rw [h1 k, ih.2 k]]; exact hstat j⟩
  have hP_supp : ∀ (m : ℕ) (i j : Fin n), 0 < (P ^ m) i j → D.hasWalk m i j := by
    intro m; induction m with
    | zero =>
        intro i j hpos; simp only [pow_zero, Matrix.one_apply] at hpos
        by_contra hne; change i ≠ j at hne; simp [hne] at hpos
    | succ m ih =>
        intro i j hpos; rw [pow_succ, Matrix.mul_apply] at hpos
        obtain ⟨k, hk⟩ : ∃ k : Fin n, 0 < (P ^ m) i k * P k j := by
          by_contra hall; push Not at hall
          have hle := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => hall k
          linarith
        have h1 : 0 < (P ^ m) i k := by
          by_contra hle
          have h0 : (P ^ m) i k = 0 := le_antisymm (not_lt.mp hle) ((hPpow m).1.1 i k)
          rw [h0, zero_mul] at hk; linarith
        have h2 : 0 < P k j := by
          by_contra hle
          have h0 : P k j = 0 := le_antisymm (not_lt.mp hle) (hP_st.1 k j)
          rw [h0, mul_zero] at hk; linarith
        have hadj : D.adj k j = true := by
          dsimp only [P, rwMat, OrientedDigraph.adjMat, Matrix.of_apply] at h2
          by_contra hf
          have hfalse : D.adj k j = false := Bool.eq_false_iff.mpr hf
          simp [hfalse] at h2
        exact D.hasWalk_trans (ih i k h1) ⟨j, hadj, rfl⟩
  -- Row entropy of `P^m` is `≥` 1-step entropy `∑ π_i log d⁺(i)` (data processing / convexity of `t log t`)!
  have hH_pow : ∀ m : ℕ, 1 ≤ m →
      ∑ i : Fin n, π i * Real.log (D.outDeg i : ℝ) ≤ ∑ i : Fin n, π i * shannonEntropy ((P ^ m) i) := by
    intro m hm
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    have hH1 : ∀ i : Fin n, shannonEntropy (P i) = Real.log (D.outDeg i : ℝ) := fun i => by
      have hd_pos : (0 : ℝ) < (D.outDeg i : ℝ) := by exact_mod_cast (by have := hdeg i; omega : 0 < D.outDeg i)
      unfold shannonEntropy
      have hpt : ∀ j : Fin n, P i j * Real.log (P i j) =
          if D.adj i j = true then -(Real.log (D.outDeg i : ℝ) / (D.outDeg i : ℝ)) else 0 := fun j => by
        simp only [P, rwMat, OrientedDigraph.adjMat, Matrix.of_apply]
        split_ifs with h
        · rw [Real.log_div one_ne_zero hd_pos.ne', Real.log_one, zero_sub]; ring
        · simp
      simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      change -((D.outDeg i : ℝ) * -(Real.log (D.outDeg i : ℝ) / (D.outDeg i : ℝ))) = _
      field_simp [hd_pos.ne']
    have hstep : ∀ i j : Fin n,
        (P ^ (t + 1)) i j * Real.log ((P ^ (t + 1)) i j) ≤
          ∑ k : Fin n, (P ^ t) i k * P k j * Real.log (P k j) := fun i j => by
      by_cases h0 : (P ^ (t + 1)) i j = 0
      · rw [h0, zero_mul]
        have ht0 : ∀ k : Fin n, (P ^ t) i k * P k j = 0 := fun k => by
          have hsum0 : ∑ u : Fin n, (P ^ t) i u * P u j = 0 := by simpa [pow_succ, Matrix.mul_apply] using h0
          exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg ((hPpow t).1.1 i u) (hP_st.1 u j)).mp
            hsum0 k (Finset.mem_univ k)
        have hsum_zero : ∑ k : Fin n, (P ^ t) i k * P k j * Real.log (P k j) = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [ht0 k, zero_mul]
        linarith
      · have hpos : 0 < (P ^ (t + 1)) i j := lt_of_le_of_ne ((hPpow (t + 1)).1.1 i j) (Ne.symm h0)
        have hpt : ∀ k : Fin n,
            (P ^ t) i k * (P k j - (P ^ (t + 1)) i j) ≤
              (P ^ t) i k * P k j * (Real.log (P k j) - Real.log ((P ^ (t + 1)) i j)) := fun k => by
          by_cases hpk : P k j = 0
          · simp only [hpk, zero_sub, mul_zero, zero_mul]
            exact mul_nonpos_of_nonneg_of_nonpos ((hPpow t).1.1 i k) (by linarith)
          · have hpk_pos : 0 < P k j := lt_of_le_of_ne (hP_st.1 k j) (Ne.symm hpk)
            have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hpk_pos)
            rw [Real.log_div hpos.ne' hpk_pos.ne'] at hlog
            have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg ((hPpow t).1.1 i k) hpk_pos.le)
            have hsimp : (P ^ t) i k * P k j * ((P ^ (t + 1)) i j / P k j - 1) =
                (P ^ t) i k * ((P ^ (t + 1)) i j - P k j) := by field_simp [hpk_pos.ne']
            rw [hsimp] at hmul; linarith
        have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
        have hlhs : ∑ k : Fin n, (P ^ t) i k * (P k j - (P ^ (t + 1)) i j) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hPpow t).1.2 i, one_mul]
          have : ∑ k : Fin n, (P ^ t) i k * P k j = (P ^ (t + 1)) i j := by rw [pow_succ, Matrix.mul_apply]
          linarith
        have hrhs : ∑ k : Fin n, (P ^ t) i k * P k j * (Real.log (P k j) - Real.log ((P ^ (t + 1)) i j)) =
            (∑ k : Fin n, (P ^ t) i k * P k j * Real.log (P k j)) -
              (P ^ (t + 1)) i j * Real.log ((P ^ (t + 1)) i j) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          have : ∑ k : Fin n, (P ^ t) i k * P k j = (P ^ (t + 1)) i j := by rw [pow_succ, Matrix.mul_apply]
          rw [this]
        linarith
    have hrow : ∀ i : Fin n, ∑ k : Fin n, (P ^ t) i k * shannonEntropy (P k) ≤ shannonEntropy ((P ^ (t + 1)) i) := fun i => by
      unfold shannonEntropy
      simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstep i j
      have hrew : ∑ j : Fin n, ∑ k : Fin n, (P ^ t) i k * (P k j * Real.log (P k j)) =
          ∑ j : Fin n, ∑ k : Fin n, (P ^ t) i k * P k j * Real.log (P k j) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      linarith
    calc ∑ i : Fin n, π i * Real.log (D.outDeg i : ℝ)
        = ∑ k : Fin n, (∑ i : Fin n, π i * (P ^ t) i k) * shannonEntropy (P k) :=
            Finset.sum_congr rfl fun k _ => by rw [(hPpow t).2 k, hH1 k]
      _ = ∑ i : Fin n, π i * (∑ k : Fin n, (P ^ t) i k * shannonEntropy (P k)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i : Fin n, π i * shannonEntropy ((P ^ (t + 1)) i) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hπ.1 i)
  have hBm : ∀ m : ℕ, 1 ≤ m → m ≤ q - 1 →
      Real.exp (-Φ) * geomOutDeg D π ≤
        ∑ i : Fin n, ∑ j : Fin n, if dirDist D hsc i j = m then a i * b j else 0 := fun m hm1 hmq => by
    let qm : Fin n × Fin n → ℝ := fun x => π x.1 * (P ^ m) x.1 x.2
    let fm : Fin n × Fin n → ℝ := fun x => if dirDist D hsc x.1 x.2 = m then a x.1 * b x.2 else 0
    have hqm_nn : ∀ x, 0 ≤ qm x := fun x => mul_nonneg (hπ.1 x.1) ((hPpow m).1.1 x.1 x.2)
    have hqm_sum : ∑ x : Fin n × Fin n, qm x = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [qm, ← Finset.mul_sum, (hPpow m).1.2, mul_one]; exact hπ.2
    have hfm_nn : ∀ x, 0 ≤ fm x := fun x => by dsimp [fm]; split_ifs; exact (mul_pos (ha_pos _) (hb_pos _)).le; exact le_rfl
    have hfm_supp : ∀ x : Fin n × Fin n, 0 < qm x → 0 < fm x := fun x hx => by
      have hPm : 0 < (P ^ m) x.1 x.2 := by
        by_contra hle
        have h0 : (P ^ m) x.1 x.2 = 0 := le_antisymm (not_lt.mp hle) ((hPpow m).1.1 x.1 x.2)
        dsimp [qm] at hx; rw [h0, mul_zero] at hx; linarith
      have hd : dirDist D hsc x.1 x.2 = m := hsf m hm1 hmq x.1 x.2 (hP_supp m x.1 x.2 hPm)
      dsimp only [fm]; simp only [hd, ↓reduceIte]; exact mul_pos (ha_pos _) (hb_pos _)
    have hj := hjensen qm fm hqm_nn hqm_sum hfm_nn hfm_supp
    have hsum_fm : ∑ x : Fin n × Fin n, fm x = ∑ i : Fin n, ∑ j : Fin n, if dirDist D hsc i j = m then a i * b j else 0 :=
      Fintype.sum_prod_type _
    have hexp_eq : ∑ x : Fin n × Fin n, (if qm x = 0 then 0 else qm x * Real.log (fm x / qm x)) =
        -Φ + ∑ i : Fin n, π i * shannonEntropy ((P ^ m) i) := by
      rw [Fintype.sum_prod_type, hΦ_eq, neg_neg]
      have hpt : ∀ i j : Fin n,
          (if qm (i, j) = 0 then 0 else qm (i, j) * Real.log (fm (i, j) / qm (i, j))) =
            π i * (P ^ m) i j * (Real.log (a i / π i) + Real.log (b j)) -
              π i * ((P ^ m) i j * Real.log ((P ^ m) i j)) := fun i j => by
        by_cases h0 : qm (i, j) = 0
        · have hPm0 : (P ^ m) i j = 0 := by
            dsimp [qm] at h0
            rcases mul_eq_zero.mp h0 with hpi | hpm
            · exact absurd hpi (hπ_pos i).ne'
            · exact hpm
          simp [h0, hPm0]
        · have hqp : 0 < qm (i, j) := lt_of_le_of_ne (hqm_nn (i, j)) (Ne.symm h0)
          have hPm : 0 < (P ^ m) i j := by
            by_contra hle
            have h0' : (P ^ m) i j = 0 := le_antisymm (not_lt.mp hle) ((hPpow m).1.1 i j)
            dsimp [qm] at hqp; rw [h0', mul_zero] at hqp; linarith
          have hd : dirDist D hsc i j = m := hsf m hm1 hmq i j (hP_supp m i j hPm)
          simp only [h0, ↓reduceIte, fm, hd, qm]
          rw [Real.log_div (mul_pos (ha_pos i) (hb_pos j)).ne' (mul_pos (hπ_pos i) hPm).ne',
            Real.log_mul (ha_pos i).ne' (hb_pos j).ne',
            Real.log_mul (hπ_pos i).ne' hPm.ne',
            Real.log_div (ha_pos i).ne' (hπ_pos i).ne']; ring
      simp_rw [hpt, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
      have hA : ∑ i : Fin n, ∑ j : Fin n, π i * (P ^ m) i j * Real.log (a i / π i) =
          ∑ i : Fin n, π i * Real.log (a i / π i) :=
        Finset.sum_congr rfl fun i _ => by
          calc ∑ j : Fin n, π i * (P ^ m) i j * Real.log (a i / π i)
              = (π i * Real.log (a i / π i)) * ∑ j : Fin n, (P ^ m) i j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = π i * Real.log (a i / π i) := by rw [(hPpow m).1.2 i, mul_one]
      have hB : ∑ i : Fin n, ∑ j : Fin n, π i * (P ^ m) i j * Real.log (b j) =
          ∑ j : Fin n, π j * Real.log (b j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc ∑ i : Fin n, π i * (P ^ m) i j * Real.log (b j)
            = (∑ i : Fin n, π i * (P ^ m) i j) * Real.log (b j) := by rw [Finset.sum_mul]
          _ = π j * Real.log (b j) := by rw [(hPpow m).2 j]
      have hC : -(∑ i : Fin n, ∑ j : Fin n, π i * ((P ^ m) i j * Real.log ((P ^ m) i j))) =
          ∑ i : Fin n, π i * shannonEntropy ((P ^ m) i) := by
        unfold shannonEntropy
        simp_rw [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hcomb : (∑ i : Fin n, π i * Real.log (a i / π i)) + (∑ j : Fin n, π j * Real.log (b j)) =
          ∑ i : Fin n, π i * Real.log (a i * b i / π i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_div (ha_pos i).ne' (hπ_pos i).ne',
          Real.log_div (mul_pos (ha_pos i) (hb_pos i)).ne' (hπ_pos i).ne',
          Real.log_mul (ha_pos i).ne' (hb_pos i).ne']; ring
      rw [hA, hB]; linarith
    rw [hexp_eq, hsum_fm] at hj
    calc Real.exp (-Φ) * geomOutDeg D π
        = Real.exp (-Φ + ∑ i : Fin n, π i * Real.log (D.outDeg i : ℝ)) := by
            unfold geomOutDeg; rw [Real.exp_add]
      _ ≤ Real.exp (-Φ + ∑ i : Fin n, π i * shannonEntropy ((P ^ m) i)) :=
            Real.exp_le_exp.mpr (add_le_add le_rfl (hH_pow m hm1))
      _ ≤ _ := hj
  -- Combine `1 = ∑_{i, j} S_{ij}` with diameter `≤ q`!
  let u : ℝ := Real.exp (-β)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_le : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hS_tot : ∑ i : Fin n, ∑ j : Fin n, S i j = 1 := by
    simp_rw [hSrow, hπ.2]
  have hdecomp : ∀ i j : Fin n,
      S i j = (u ^ q) * (a i * b j) + (1 - u ^ q) * (if i = j then a i * b j else 0) +
        ∑ m ∈ Finset.Icc 1 (q - 1), (u ^ m - u ^ q) * (if dirDist D hsc i j = m then a i * b j else 0) := fun i j => by
    rw [hS_ab i j]
    have hpow : Real.exp (-β * (dirDist D hsc i j : ℝ)) = u ^ (dirDist D hsc i j) := by
      dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    have hd_le := hdiam i j
    by_cases h0 : dirDist D hsc i j = 0
    · have hij : i = j := (dirDist_eq_zero_iff D hsc i j).mp h0
      rw [h0, pow_zero]
      have hsum0 : ∑ m ∈ Finset.Icc 1 (q - 1),
          (u ^ m - u ^ q) * (if 0 = m then a i * b j else 0) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          have hm1 := (Finset.mem_Icc.mp hm).1
          simp [show (0 : ℕ) ≠ m by omega]
      rw [hsum0, add_zero]; simp only [hij, ↓reduceIte]; ring
    · have hij : i ≠ j := fun h => h0 ((dirDist_eq_zero_iff D hsc i j).mpr h)
      simp only [hij, ↓reduceIte, mul_zero, add_zero]
      by_cases hdq : dirDist D hsc i j = q
      · rw [hdq]
        have hsum0 : ∑ m ∈ Finset.Icc 1 (q - 1),
            (u ^ m - u ^ q) * (if q = m then a i * b j else 0) = 0 :=
          Finset.sum_eq_zero fun m hm => by
            have hmq := (Finset.mem_Icc.mp hm).2
            simp [show q ≠ m by omega]
        rw [hsum0, add_zero]; ring
      · have hmem : dirDist D hsc i j ∈ Finset.Icc 1 (q - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single (dirDist D hsc i j)]
        · simp only [↓reduceIte]; ring
        · intro m _ hne; simp only [Ne.symm hne, ↓reduceIte, mul_zero]
        · intro hnot; exact absurd hmem hnot
  have h1_ge : Real.exp (-Φ) * ((1 - u ^ q) + geomOutDeg D π * (∑ m ∈ Finset.Icc 1 (q - 1), (u ^ m - u ^ q)) +
      Real.exp (shannonEntropy π) * u ^ q) ≤ 1 := by
    have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, S i j =
        u ^ q * (∑ i : Fin n, ∑ j : Fin n, a i * b j) +
        (1 - u ^ q) * (∑ i : Fin n, a i * b i) +
        ∑ m ∈ Finset.Icc 1 (q - 1), (u ^ m - u ^ q) *
          (∑ i : Fin n, ∑ j : Fin n, if dirDist D hsc i j = m then a i * b j else 0) := by
      simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · congr 1
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
      · calc ∑ i : Fin n, ∑ j : Fin n, ∑ m ∈ Finset.Icc 1 (q - 1),
              (u ^ m - u ^ q) * (if dirDist D hsc i j = m then a i * b j else 0)
            = ∑ i : Fin n, ∑ m ∈ Finset.Icc 1 (q - 1), ∑ j : Fin n,
                (u ^ m - u ^ q) * (if dirDist D hsc i j = m then a i * b j else 0) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ m ∈ Finset.Icc 1 (q - 1), ∑ i : Fin n, ∑ j : Fin n,
                (u ^ m - u ^ q) * (if dirDist D hsc i j = m then a i * b j else 0) :=
                Finset.sum_comm
          _ = ∑ m ∈ Finset.Icc 1 (q - 1), (u ^ m - u ^ q) *
                (∑ i : Fin n, ∑ j : Fin n, if dirDist D hsc i j = m then a i * b j else 0) :=
                Finset.sum_congr rfl fun m _ => by simp_rw [← Finset.mul_sum]
    have hdiff_nn : ∀ m ∈ Finset.Icc 1 (q - 1), 0 ≤ u ^ m - u ^ q := fun m hm => by
      have hmq : m ≤ q := by have := (Finset.mem_Icc.mp hm).2; omega
      have hpow_le : u ^ q ≤ u ^ m := pow_le_pow_of_le_one hu_pos.le hu_le hmq
      linarith
    have h1q_nn : 0 ≤ 1 - u ^ q := by
      have : u ^ q ≤ 1 := pow_le_one₀ hu_pos.le hu_le; linarith
    have ht1 : u ^ q * (Real.exp (-Φ) * Real.exp (shannonEntropy π)) ≤
        u ^ q * (∑ i : Fin n, ∑ j : Fin n, a i * b j) :=
      mul_le_mul_of_nonneg_left hBq (pow_nonneg hu_pos.le q)
    have ht2 : (1 - u ^ q) * Real.exp (-Φ) ≤ (1 - u ^ q) * (∑ i : Fin n, a i * b i) :=
      mul_le_mul_of_nonneg_left hB0 h1q_nn
    have ht3 : ∑ m ∈ Finset.Icc 1 (q - 1), (u ^ m - u ^ q) * (Real.exp (-Φ) * geomOutDeg D π) ≤
        ∑ m ∈ Finset.Icc 1 (q - 1), (u ^ m - u ^ q) *
          (∑ i : Fin n, ∑ j : Fin n, if dirDist D hsc i j = m then a i * b j else 0) :=
      Finset.sum_le_sum fun m hm =>
        mul_le_mul_of_nonneg_left (hBm m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2) (hdiff_nn m hm)
    have hrew : ∑ m ∈ Finset.Icc 1 (q - 1), (u ^ m - u ^ q) * (Real.exp (-Φ) * geomOutDeg D π) =
        Real.exp (-Φ) * (geomOutDeg D π * ∑ m ∈ Finset.Icc 1 (q - 1), (u ^ m - u ^ q)) := by
      rw [← Finset.sum_mul]; ring
    have hlhs_eq : Real.exp (-Φ) * ((1 - u ^ q) + geomOutDeg D π * (∑ m ∈ Finset.Icc 1 (q - 1), (u ^ m - u ^ q)) +
        Real.exp (shannonEntropy π) * u ^ q) =
        u ^ q * (Real.exp (-Φ) * Real.exp (shannonEntropy π)) + (1 - u ^ q) * Real.exp (-Φ) +
        Real.exp (-Φ) * (geomOutDeg D π * ∑ m ∈ Finset.Icc 1 (q - 1), (u ^ m - u ^ q)) := by ring
    linarith [hS_tot, hsum_eq, ht1, ht2, ht3, hrew, hlhs_eq]
  have hinner_ge : 1 + geomOutDeg D π * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) ≤
      (1 - u ^ q) + geomOutDeg D π * (∑ m ∈ Finset.Icc 1 (q - 1), (u ^ m - u ^ q)) +
        Real.exp (shannonEntropy π) * u ^ q := by
    have hIcc_split : ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) =
        (∑ m ∈ Finset.Icc 1 (q - 1), u ^ m) + u ^ q := by
      have hset : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : q ∉ Finset.Icc 1 (q - 1) := by simp; omega
      rw [hset, Finset.sum_insert hnot, add_comm]
      have hterm : ∀ m : ℕ, Real.exp (-(m : ℝ) * β) = u ^ m := fun m => by
        dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
      simp_rw [hterm]
    have hsub_eval : ∑ m ∈ Finset.Icc 1 (q - 1), (u ^ m - u ^ q) =
        (∑ m ∈ Finset.Icc 1 (q - 1), u ^ m) - ((q : ℝ) - 1) * u ^ q := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : (((q - 1 + 1 - 1 : ℕ) : ℝ)) = (q : ℝ) - 1 := by
        rw [show q - 1 + 1 - 1 = q - 1 by omega, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      rw [hcard]
    rw [hIcc_split, hsub_eval]
    have hmul_bhg := mul_le_mul_of_nonneg_right hBHG (pow_nonneg hu_pos.le q)
    linarith
  have hfinal_exp : 1 + geomOutDeg D π * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) ≤ Real.exp Φ := by
    have hmul := mul_le_mul_of_nonneg_left hinner_ge (Real.exp_pos (-Φ)).le
    have hle1 : Real.exp (-Φ) * (1 + geomOutDeg D π * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)) ≤ 1 :=
      hmul.trans h1_ge
    have hmul2 := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos Φ).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul2
    exact hmul2
  unfold sinkhornBenchmark
  have harg_pos : 0 < 1 + geomOutDeg D π * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) := by
    have h1 : 0 ≤ geomOutDeg D π * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) :=
      mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    linarith
  calc Real.log (1 + geomOutDeg D π * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β))
      ≤ Real.log (Real.exp Φ) := Real.log_le_log harg_pos hfinal_exp
    _ = Φ := Real.log_exp Φ

/-- Lexicographic product (composition) `D₁[D₂]` on `Fin (n₁ * n₂)`:
    `(i₁, i₂) → (j₁, j₂)` iff `D₁.adj i₁ j₁` or (`i₁ = j₁ ∧ D₂.adj i₂ j₂`). -/
def lexDigraph {n₁ n₂ : ℕ} (D₁ : OrientedDigraph n₁) (D₂ : OrientedDigraph n₂) :
    OrientedDigraph (n₁ * n₂) where
  adj x y :=
    let p := finProdFinEquiv.symm x
    let q := finProdFinEquiv.symm y
    if p.1 = q.1 then D₂.adj p.2 q.2 else D₁.adj p.1 q.1
  irrefl x := by simp [D₂.irrefl]
  antisymm x y hxy := by
    dsimp only at hxy ⊢
    split_ifs at hxy with h1
    · have h2 : (finProdFinEquiv.symm y).1 = (finProdFinEquiv.symm x).1 := h1.symm
      simp only [h2, ↓reduceIte]; exact D₂.antisymm _ _ hxy
    · have h2 : (finProdFinEquiv.symm y).1 ≠ (finProdFinEquiv.symm x).1 := Ne.symm h1
      simp only [h2, ↓reduceIte]; exact D₁.antisymm _ _ hxy

/-- **Theorem 3E (`V69` — Exact Lexicographic-Product Gibbs–Perron Lifting):**
    If `D₁` (`n₁ > 0`) admits a positive Collatz–Wielandt vector `b₁ > 0` for `(1 + d₁ S_q)` at `β ≥ 0`
    and `D₂` (`n₂ > 0`) has pointwise row-sum dominance `1 + d₂ S_q ≤ ∑_{y} exp(-β d_{D₂}(x, y))`,
    then `D₁[D₂]` satisfies `sinkhornBenchmark q (d₁ * n₂ + d₂) β ≤ gibbsPerronFreeEnergy (lexDigraph D₁ D₂) hsc β`! -/
theorem lexicographic_product_gibbsPerron_lift {n₁ n₂ q d₁ d₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (D₁ : OrientedDigraph n₁) (hsc₁ : IsStronglyConnected D₁)
    (D₂ : OrientedDigraph n₂) (hsc₂ : IsStronglyConnected D₂)
    (hsc₁₂ : IsStronglyConnected (lexDigraph D₁ D₂))
    {β : ℝ} (hβ : 0 ≤ β)
    {b₁ : Fin n₁ → ℝ} (hb₁ : ∀ i : Fin n₁, 0 < b₁ i)
    (hCW₁ : ∀ i : Fin n₁, (1 + (d₁ : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)) * b₁ i ≤
      ∑ j : Fin n₁, gibbsKernel D₁ hsc₁ β i j * b₁ j)
    (hRow₂ : ∀ i : Fin n₂, 1 + (d₂ : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) ≤
      ∑ j : Fin n₂, gibbsKernel D₂ hsc₂ β i j) :
    sinkhornBenchmark q ((d₁ * n₂ + d₂ : ℕ) : ℝ) β ≤
      gibbsPerronFreeEnergy (lexDigraph D₁ D₂) hsc₁₂ β := by
  have hn₁₂ : 0 < n₁ * n₂ := Nat.mul_pos hn₁ hn₂
  let Sq : ℝ := ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)
  have hSq_nn : 0 ≤ Sq := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hwalk_same : ∀ (t : ℕ) (i₁ : Fin n₁) (a b : Fin n₂), D₂.hasWalk t a b →
      (lexDigraph D₁ D₂).hasWalk t (finProdFinEquiv (i₁, a)) (finProdFinEquiv (i₁, b)) := by
    intro t; induction t with
    | zero => intro i₁ a b h; change a = b at h; subst h; rfl
    | succ t ih =>
        intro i₁ a b ⟨z, haz, hzb⟩
        refine ⟨finProdFinEquiv (i₁, z), ?_, ih i₁ z b hzb⟩
        dsimp only [lexDigraph]
        simp only [Equiv.symm_apply_apply, ↓reduceIte, haz]
  have hwalk_diff : ∀ (t : ℕ) (a b : Fin n₁) (i₂ j₂ : Fin n₂), 1 ≤ t → D₁.hasWalk t a b →
      (lexDigraph D₁ D₂).hasWalk t (finProdFinEquiv (a, i₂)) (finProdFinEquiv (b, j₂)) := by
    intro t; induction t with
    | zero => intro _ _ _ _ ht; omega
    | succ t ih =>
        intro a b i₂ j₂ _ ⟨z, haz, hzb⟩
        have haz_ne : a ≠ z := fun h => by subst h; rw [D₁.irrefl] at haz; cases haz
        cases t with
        | zero =>
            change z = b at hzb; subst hzb
            exact ⟨finProdFinEquiv (z, j₂), by dsimp only [lexDigraph]; simp only [Equiv.symm_apply_apply, haz_ne, ↓reduceIte, haz], rfl⟩
        | succ t =>
            exact ⟨finProdFinEquiv (z, i₂), by dsimp only [lexDigraph]; simp only [Equiv.symm_apply_apply, haz_ne, ↓reduceIte, haz],
              ih z b i₂ j₂ (by omega) hzb⟩
  let M : ℝ := 1 + ((d₁ * n₂ + d₂ : ℕ) : ℝ) * Sq
  have hM_pos : 0 < M := by
    have : 0 ≤ ((d₁ * n₂ + d₂ : ℕ) : ℝ) * Sq := mul_nonneg (Nat.cast_nonneg _) hSq_nn
    linarith
  let u : Fin (n₁ * n₂) → ℝ := fun x => b₁ (finProdFinEquiv.symm x).1
  refine gibbsPerron_collatz_wielandt_lower hn₁₂ (lexDigraph D₁ D₂) hsc₁₂ β
    (u := u) (fun x => hb₁ _) hM_pos fun x => ?_
  set i₁ := (finProdFinEquiv.symm x).1
  set i₂ := (finProdFinEquiv.symm x).2
  have hx_eq : x = finProdFinEquiv (i₁, i₂) := (Equiv.apply_symm_apply finProdFinEquiv x).symm
  have hsum_prod : ∑ y : Fin (n₁ * n₂), gibbsKernel (lexDigraph D₁ D₂) hsc₁₂ β x y * u y =
      ∑ j₁ : Fin n₁, ∑ j₂ : Fin n₂,
        gibbsKernel (lexDigraph D₁ D₂) hsc₁₂ β (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) * b₁ j₁ := by
    rw [← Equiv.sum_comp finProdFinEquiv (fun y => gibbsKernel (lexDigraph D₁ D₂) hsc₁₂ β x y * u y), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    dsimp only [u]; rw [Equiv.symm_apply_apply, hx_eq]
  rw [hsum_prod, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
  have hdiag_ge : (1 + (d₂ : ℝ) * Sq) * b₁ i₁ ≤
      ∑ j₂ : Fin n₂, gibbsKernel (lexDigraph D₁ D₂) hsc₁₂ β (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (i₁, j₂)) * b₁ i₁ := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hb₁ i₁).le
    refine (hRow₂ i₂).trans (Finset.sum_le_sum fun j₂ _ => ?_)
    simp only [gibbsKernel, Matrix.of_apply]
    apply Real.exp_le_exp.mpr
    have hd : dirDist (lexDigraph D₁ D₂) hsc₁₂ (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (i₁, j₂)) ≤
        dirDist D₂ hsc₂ i₂ j₂ :=
      dirDist_le_of_hasWalk _ hsc₁₂ (hwalk_same _ i₁ i₂ j₂ (dirDist_hasWalk D₂ hsc₂ i₂ j₂))
    have hR : (dirDist (lexDigraph D₁ D₂) hsc₁₂ (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (i₁, j₂)) : ℝ) ≤
        (dirDist D₂ hsc₂ i₂ j₂ : ℝ) := by exact_mod_cast hd
    nlinarith
  have hoff_ge : (n₂ : ℝ) * ((d₁ : ℝ) * Sq * b₁ i₁) ≤
      ∑ j₁ ∈ Finset.univ.erase i₁, ∑ j₂ : Fin n₂,
        gibbsKernel (lexDigraph D₁ D₂) hsc₁₂ β (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) * b₁ j₁ := by
    have hCW_off : (d₁ : ℝ) * Sq * b₁ i₁ ≤ ∑ j₁ ∈ Finset.univ.erase i₁, gibbsKernel D₁ hsc₁ β i₁ j₁ * b₁ j₁ := by
      have h1 := hCW₁ i₁
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)] at h1
      have hKii : gibbsKernel D₁ hsc₁ β i₁ i₁ = 1 := by simp [gibbsKernel, dirDist_self]
      rw [hKii, one_mul] at h1
      dsimp only [Sq] at *; linarith
    calc (n₂ : ℝ) * ((d₁ : ℝ) * Sq * b₁ i₁)
        ≤ (n₂ : ℝ) * ∑ j₁ ∈ Finset.univ.erase i₁, gibbsKernel D₁ hsc₁ β i₁ j₁ * b₁ j₁ :=
            mul_le_mul_of_nonneg_left hCW_off (Nat.cast_nonneg n₂)
      _ = ∑ j₁ ∈ Finset.univ.erase i₁, ∑ _j₂ : Fin n₂, gibbsKernel D₁ hsc₁ β i₁ j₁ * b₁ j₁ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₁ _ => by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j₁ ∈ Finset.univ.erase i₁, ∑ j₂ : Fin n₂,
            gibbsKernel (lexDigraph D₁ D₂) hsc₁₂ β (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) * b₁ j₁ := by
            refine Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (hb₁ j₁).le
            simp only [gibbsKernel, Matrix.of_apply]
            apply Real.exp_le_exp.mpr
            have hne : i₁ ≠ j₁ := Ne.symm (Finset.mem_erase.mp hj₁).1
            have hd1 : 1 ≤ dirDist D₁ hsc₁ i₁ j₁ := dirDist_pos_of_ne D₁ hsc₁ hne
            have hd : dirDist (lexDigraph D₁ D₂) hsc₁₂ (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) ≤
                dirDist D₁ hsc₁ i₁ j₁ :=
              dirDist_le_of_hasWalk _ hsc₁₂ (hwalk_diff _ i₁ j₁ i₂ j₂ hd1 (dirDist_hasWalk D₁ hsc₁ i₁ j₁))
            have hR : (dirDist (lexDigraph D₁ D₂) hsc₁₂ (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) : ℝ) ≤
                (dirDist D₁ hsc₁ i₁ j₁ : ℝ) := by exact_mod_cast hd
            nlinarith
  have hM_eq : M * u x = (1 + (d₂ : ℝ) * Sq) * b₁ i₁ + (n₂ : ℝ) * ((d₁ : ℝ) * Sq * b₁ i₁) := by
    dsimp only [M, u, i₁]; push_cast; ring
  linarith

/-! ==========================================================================
    §5.29D.2. Part 2 (`V71` Thms 1–3, 5C–5D, & Frontier II Gate 7) —
              `QFree(3)` Disjointness, Snell-Envelope Duality, Wald–Shannon,
              `(2 + log 2)` Acyclic-`I_D`, & Heterogeneous Substitution Closure
    ========================================================================== -/

/-- Weighted out-degree `d_w^+(v) = ∑_{u ∈ N^+(v)} w u`. -/
def wOutDeg {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ u ∈ D.outNbrs v, w u

/-- **Theorem 1a (`V71` — Weighted `QFree(3)` Ball Disjointness, 4 Lines):**
    On ANY `QFree(3)` digraph `D`, for EVERY vertex `v`, the sets `{v}`, `D.outNbrs v`,
    and `D.kInBall 2 v` are pairwise disjoint; hence for any nonnegative weights `w ≥ 0`,
    `w v + d_w^+(v) + ∑_{u ∈ B_2^-(v)} w u ≤ ∑_{u ∈ V} w u`. -/
theorem qfree3_weighted_ball_disjointness {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3) (v : Fin n) :
    v ∉ D.outNbrs v ∧ v ∉ D.kInBall 2 v ∧ Disjoint (D.outNbrs v) (D.kInBall 2 v) ∧
    (∀ w : Fin n → ℝ, (∀ u, 0 ≤ w u) →
      w v + wOutDeg D w v + ∑ u ∈ D.kInBall 2 v, w u ≤ ∑ u : Fin n, w u) := by
  have hvO : v ∉ D.outNbrs v := fun h => by
    have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
  have hvB : v ∉ D.kInBall 2 v := fun h => by
    obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 v v).mp (Finset.mem_filter.mp h).2
    exact hfree ⟨t, ht1, by omega, v, hw⟩
  have hdisj : Disjoint (D.outNbrs v) (D.kInBall 2 v) := Finset.disjoint_left.mpr fun u huO huB => by
    have hvu : D.adj v u = true := (Finset.mem_filter.mp huO).2
    obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 u v).mp (Finset.mem_filter.mp huB).2
    exact hfree ⟨t + 1, by omega, by omega, v, ⟨u, hvu, hw⟩⟩
  refine ⟨hvO, hvB, hdisj, fun w hw => ?_⟩
  have hsum : w v + wOutDeg D w v + ∑ u ∈ D.kInBall 2 v, w u =
      ∑ u ∈ insert v (D.outNbrs v ∪ D.kInBall 2 v), w u := by
    rw [Finset.sum_insert (by simp [hvO, hvB]), Finset.sum_union hdisj]; dsimp [wOutDeg]; ring
  rw [hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => hw u

/-- **Theorem 1b (`V71` — 4-Line Exact `QFree(3)` `PB(2) ⇒ LiteralCH3` Bridge):**
    1. Pointwise: on any `QFree(3)` digraph `D`, if `2 * D.outDeg v ≤ (D.kInBall 2 v).card`,
       then `3 * D.outDeg v + 1 ≤ n`.
    2. Global bridge: if every nonempty `QFree(3)` digraph satisfies `∃ v, 2 * D.outDeg v ≤ (D.kInBall 2 v).card`,
       then `LiteralCH3` holds! -/
theorem qfree3_pb2_implies_literalCH3 :
    (∀ {n : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∀ v : Fin n, 2 * D.outDeg v ≤ (D.kInBall 2 v).card → 3 * D.outDeg v + 1 ≤ n) ∧
    ((∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∃ v : Fin n, 2 * D.outDeg v ≤ (D.kInBall 2 v).card) → LiteralCH3) := by
  have hpt : ∀ {n : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∀ v : Fin n, 2 * D.outDeg v ≤ (D.kInBall 2 v).card → 3 * D.outDeg v + 1 ≤ n := by
    intro n D hfree v hpb
    have ⟨hvO, hvB, hdisj, _⟩ := qfree3_weighted_ball_disjointness D hfree v
    have hle : (insert v (D.outNbrs v ∪ D.kInBall 2 v)).card ≤ n := by
      simpa using Finset.card_le_univ (insert v (D.outNbrs v ∪ D.kInBall 2 v))
    rw [Finset.card_insert_of_notMem (by simp [hvO, hvB]), Finset.card_union_of_disjoint hdisj] at hle
    change 2 * (D.outNbrs v).card ≤ (D.kInBall 2 v).card at hpb
    change 3 * (D.outNbrs v).card + 1 ≤ n
    omega
  refine ⟨hpt, fun hPB n hn D hdeg => ?_⟩
  by_contra hnotTri
  have hfree : ¬D.hasDirectedCycleLe 3 := by
    rintro ⟨t, ht1, ht3, v, hw⟩
    interval_cases t
    · obtain ⟨u, huv, hu⟩ := hw; change u = v at hu; rw [hu, D.irrefl] at huv; cases huv
    · obtain ⟨u, huv, w, huw, hwv⟩ := hw; change w = v at hwv; rw [hwv] at huw
      rw [D.antisymm v u huv] at huw; cases huw
    · obtain ⟨u, huv, w, huw, z, hwz, hzv⟩ := hw; change z = v at hzv; rw [hzv] at hwz
      exact hnotTri ⟨v, u, w, huv, huw, hwz⟩
  obtain ⟨v, hv⟩ := hPB n hn D hfree
  have h1 := hpt D hfree v hv
  have h2 := hdeg v
  omega

/-- A backward Markov kernel `Q` supported on `D.rev` (`Q u x > 0 → D.adj x u = true`). -/
def IsBackMarkovKernel {n : ℕ} (D : OrientedDigraph n) (Q : Fin n → Fin n → ℝ) : Prop :=
  (∀ u x : Fin n, 0 ≤ Q u x) ∧ (∀ u : Fin n, ∑ x : Fin n, Q u x = 1) ∧
  (∀ u x : Fin n, 0 < Q u x → D.adj x u = true)

/-- Markovian time-state stopping flow `(m, s, a, ν)` in `𝒫_stop^{(k)}(v; Q)` (`V71` Thm 2A). -/
def IsSnellStoppingFlow {n k : ℕ} (hk : 1 ≤ k) (D : OrientedDigraph n)
    (Q : Fin n → Fin n → ℝ) (v : Fin n)
    (m s a : Fin k → Fin n → ℝ) (ν : Fin n → ℝ) : Prop :=
  (∀ t u, 0 ≤ m t u ∧ 0 ≤ s t u ∧ 0 ≤ a t u) ∧
  (∑ u : Fin n, m ⟨0, by omega⟩ u = 1) ∧
  (∀ u : Fin n, 0 < m ⟨0, by omega⟩ u → u ∈ D.inNbrs v) ∧
  (∀ t : Fin k, ∀ u : Fin n, s t u + a t u = m t u) ∧
  (∀ (t : Fin k) (ht : t.val + 1 < k), ∀ x : Fin n, m ⟨t.val + 1, ht⟩ x = ∑ u : Fin n, a t u * Q u x) ∧
  (∀ u : Fin n, a ⟨k - 1, by omega⟩ u = 0) ∧
  (∀ u : Fin n, ν u = ∑ t : Fin k, s t u)

/-- Backward Snell min-superharmonic DP `V_{k-r}(g; Q)` (`r = 0` is terminal `g`). -/
noncomputable def snellMinDP {n : ℕ} (Q : Fin n → Fin n → ℝ) (g : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0, u => g u
  | r + 1, u => min (g u) (∑ x : Fin n, Q u x * snellMinDP Q g r x)

/-- Backward Snell max-subharmonic DP `V̄_{k-r}(g; Q)`. -/
noncomputable def snellMaxDP {n : ℕ} (Q : Fin n → Fin n → ℝ) (g : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0, u => g u
  | r + 1, u => max (g u) (∑ x : Fin n, Q u x * snellMaxDP Q g r x)

/-- Weighted Rényi-2 collision sum `∑_u ν(u)² / w(u)` (so `exp(H_2^{(w)}(ν)) = (weightedRenyi2Sum w ν)⁻¹`). -/
noncomputable def weightedRenyi2Sum {n : ℕ} (w ν : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, (ν u) ^ 2 / w u

/-- Every `IsSnellStoppingFlow` induces a valid probability law `ν` supported in `D.kInBall k v`! -/
theorem snellStoppingFlow_prob_and_supp {n k : ℕ} (hk : 1 ≤ k) (D : OrientedDigraph n)
    (Q : Fin n → Fin n → ℝ) (hQ : IsBackMarkovKernel D Q) (v : Fin n)
    (m s a : Fin k → Fin n → ℝ) (ν : Fin n → ℝ)
    (hflow : IsSnellStoppingFlow hk D Q v m s a ν) :
    (∀ u : Fin n, 0 ≤ ν u) ∧ (∑ u : Fin n, ν u = 1) ∧
    (∀ u : Fin n, 0 < ν u → u ∈ D.kInBall k v) := by
  rcases hflow with ⟨hnn, hm0_sum, hm0_supp, hsa, htrans, ha_last, hν⟩
  have hν_nn : ∀ u, 0 ≤ ν u := fun u => by rw [hν u]; exact Finset.sum_nonneg fun t _ => (hnn t u).2.1
  -- Support of `m t`: `0 < m t u → D.hasWalk (t.val + 1) u v`!
  have hm_supp : ∀ (r : ℕ) (hr : r < k) (u : Fin n), 0 < m ⟨r, hr⟩ u → D.hasWalk (r + 1) u v := by
    intro r; induction r with
    | zero =>
        intro hr u hpos
        have huI := hm0_supp u hpos
        exact ⟨v, (Finset.mem_filter.mp huI).2, rfl⟩
    | succ r ih =>
        intro hr u hpos
        rw [htrans ⟨r, by omega⟩ hr u] at hpos
        obtain ⟨y, hy⟩ : ∃ y : Fin n, 0 < a ⟨r, by omega⟩ y * Q y u := by
          by_contra hall; push Not at hall
          have hle := Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) => hall y
          linarith
        have ha_pos : 0 < a ⟨r, by omega⟩ y := by
          by_contra hle
          have h0 : a ⟨r, by omega⟩ y = 0 := le_antisymm (not_lt.mp hle) (hnn _ y).2.2
          rw [h0, zero_mul] at hy; linarith
        have hQ_pos : 0 < Q y u := by
          by_contra hle
          have h0 : Q y u = 0 := le_antisymm (not_lt.mp hle) (hQ.1 y u)
          rw [h0, mul_zero] at hy; linarith
        have hm_pos : 0 < m ⟨r, by omega⟩ y := by linarith [(hnn ⟨r, by omega⟩ y).2.1, hsa ⟨r, by omega⟩ y]
        have hwalk_y : D.hasWalk (r + 1) y v := ih (by omega) y hm_pos
        exact ⟨y, hQ.2.2 y u hQ_pos, hwalk_y⟩
  have hν_supp : ∀ u, 0 < ν u → u ∈ D.kInBall k v := fun u hu => by
    rw [hν u] at hu
    obtain ⟨t, _, ht⟩ : ∃ t ∈ (Finset.univ : Finset (Fin k)), 0 < s t u := by
      by_contra hall; push Not at hall
      have hle := Finset.sum_nonpos fun t ht => hall t ht
      linarith
    have hmt : 0 < m t u := by linarith [(hnn t u).2.2, hsa t u]
    have hwalk := hm_supp t.val t.isLt u hmt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff k u v).mpr ⟨t.val + 1, by omega, by omega, hwalk⟩⟩
  -- Mass conservation: `∑_{t ≤ r} ∑_u s t u + ∑_u a r u = 1`!
  have hmass : ∀ (r : ℕ) (hr : r < k),
      (∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val ≤ r), ∑ u : Fin n, s t u) +
        (∑ u : Fin n, a ⟨r, hr⟩ u) = 1 := by
    intro r; induction r with
    | zero =>
        intro hr
        have hf0 : Finset.univ.filter (fun t : Fin k => t.val ≤ 0) = {⟨0, hr⟩} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hf0, Finset.sum_singleton, ← Finset.sum_add_distrib]
        simp_rw [hsa ⟨0, hr⟩]; exact hm0_sum
    | succ r ih =>
        intro hr
        have hsplit : Finset.univ.filter (fun t : Fin k => t.val ≤ r + 1) =
            insert ⟨r + 1, hr⟩ (Finset.univ.filter fun t : Fin k => t.val ≤ r) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨r + 1, hr⟩ : Fin k) ∉ Finset.univ.filter (fun t : Fin k => t.val ≤ r) := by simp
        rw [hsplit, Finset.sum_insert hnot]
        have hm_eq : ∑ u : Fin n, m ⟨r + 1, hr⟩ u = ∑ u : Fin n, a ⟨r, by omega⟩ u := by
          simp_rw [htrans ⟨r, by omega⟩ hr]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, hQ.2.1 u, mul_one]
        have hstep : (∑ u : Fin n, s ⟨r + 1, hr⟩ u) + (∑ u : Fin n, a ⟨r + 1, hr⟩ u) =
            ∑ u : Fin n, m ⟨r + 1, hr⟩ u := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => hsa ⟨r + 1, hr⟩ u
        linarith [ih (by omega)]
  have hν_sum : ∑ u : Fin n, ν u = 1 := by
    simp_rw [hν]; rw [Finset.sum_comm]
    have h1 := hmass (k - 1) (by omega)
    have hall : Finset.univ.filter (fun t : Fin k => t.val ≤ k - 1) = Finset.univ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := t.isLt; omega
    have ha0 : ∑ u : Fin n, a ⟨k - 1, by omega⟩ u = 0 := Finset.sum_eq_zero fun u _ => ha_last u
    rw [hall, ha0, add_zero] at h1
    exact h1
  exact ⟨hν_nn, hν_sum, hν_supp⟩

/-- **Theorem 2B (`V71` — All-`k` Exact Snell-Envelope Rényi-2 & Shannon Weak Duality):**
    For EVERY backward Markov kernel `Q`, EVERY `k ≥ 1`, EVERY stopping flow `(m, s, a, ν)` at `v`,
    and positive weights `w > 0`:
    1. Exact Snell telescoping bounds for ANY `g : Fin n → ℝ`:
       `∑ y, m 0 y * snellMinDP Q g (k - 1) y ≤ ∑ u, ν u * g u ≤ ∑ y, m 0 y * snellMaxDP Q g (k - 1) y`.
    2. **Rényi-2 (`α = 2`) Snell Weak Duality:** if `λ ≥ 0` satisfies `∀ y ∈ I_D(v), 1 ≤ snellMinDP Q λ (k - 1) y`,
       then `1 ≤ weightedRenyi2Sum w ν * ∑ u ∈ D.kInBall k v, w u * (λ u)²`.
    3. **Shannon (`α = 1`) Log-Snell Weak Duality:** if `z > 0` satisfies
       `∀ y ∈ I_D(v), 0 ≤ snellMinDP Q (fun u => Real.log (z u)) (k - 1) y`, then
       `Real.exp (weightedShannonEntropy w ν) ≤ ∑ u ∈ D.kInBall k v, w u * z u`! -/
theorem snell_envelope_weak_duality_renyi2_and_shannon {n k : ℕ} (hk : 1 ≤ k)
    (D : OrientedDigraph n) (Q : Fin n → Fin n → ℝ) (hQ : IsBackMarkovKernel D Q) (v : Fin n)
    (m s a : Fin k → Fin n → ℝ) (ν : Fin n → ℝ)
    (hflow : IsSnellStoppingFlow hk D Q v m s a ν)
    (w : Fin n → ℝ) (hw : ∀ u : Fin n, 0 < w u) :
    -- (1) Exact linear Snell telescoping bounds
    (∀ g : Fin n → ℝ,
      (∑ y : Fin n, m ⟨0, by omega⟩ y * snellMinDP Q g (k - 1) y) ≤ ∑ u : Fin n, ν u * g u ∧
      ∑ u : Fin n, ν u * g u ≤ ∑ y : Fin n, m ⟨0, by omega⟩ y * snellMaxDP Q g (k - 1) y) ∧
    -- (2) Rényi-2 (`α = 2`) Snell weak duality
    (∀ lam : Fin n → ℝ, (∀ u, 0 ≤ lam u) →
      (∀ y ∈ D.inNbrs v, 1 ≤ snellMinDP Q lam (k - 1) y) →
      1 ≤ weightedRenyi2Sum w ν * ∑ u ∈ D.kInBall k v, w u * (lam u) ^ 2) ∧
    -- (3) Shannon (`α = 1`) Log-Snell weak duality
    (∀ z : Fin n → ℝ, (∀ u, 0 < z u) →
      (∀ y ∈ D.inNbrs v, 0 ≤ snellMinDP Q (fun u => Real.log (z u)) (k - 1) y) →
      Real.exp (weightedShannonEntropy w ν) ≤ ∑ u ∈ D.kInBall k v, w u * z u) := by
  have ⟨hν_nn, hν_sum, hν_supp⟩ := snellStoppingFlow_prob_and_supp hk D Q hQ v m s a ν hflow
  rcases hflow with ⟨hnn, hm0_sum, hm0_supp, hsa, htrans, ha_last, hν⟩
  have htel : ∀ g : Fin n → ℝ,
      (∑ y : Fin n, m ⟨0, by omega⟩ y * snellMinDP Q g (k - 1) y) ≤ ∑ u : Fin n, ν u * g u ∧
      ∑ u : Fin n, ν u * g u ≤ ∑ y : Fin n, m ⟨0, by omega⟩ y * snellMaxDP Q g (k - 1) y := by
    intro g
    -- Prove by induction on `r` (`0 ≤ r < k`):
    -- `∑_u m(k-1-r, u) V_{r}(u) ≤ ∑_{t ≥ k-1-r} ∑_u s(t, u) g u ≤ ∑_u m(k-1-r, u) V̄_{r}(u)`!
    have hind : ∀ (r : ℕ) (hr : r < k),
        (∑ u : Fin n, m ⟨k - 1 - r, by omega⟩ u * snellMinDP Q g r u) ≤
          (∑ t ∈ Finset.univ.filter (fun t : Fin k => k - 1 - r ≤ t.val), ∑ u : Fin n, s t u * g u) ∧
        (∑ t ∈ Finset.univ.filter (fun t : Fin k => k - 1 - r ≤ t.val), ∑ u : Fin n, s t u * g u) ≤
          (∑ u : Fin n, m ⟨k - 1 - r, by omega⟩ u * snellMaxDP Q g r u) := by
      intro r; induction r with
      | zero =>
          intro hr
          have hf : Finset.univ.filter (fun t : Fin k => k - 1 - 0 ≤ t.val) = {⟨k - 1, by omega⟩} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            have := t.isLt; omega
          rw [hf, Finset.sum_singleton]
          have hseq : ∀ u : Fin n, m ⟨k - 1 - 0, by omega⟩ u = s ⟨k - 1, by omega⟩ u := fun u => by
            have h1 := hsa ⟨k - 1, by omega⟩ u
            rw [ha_last u, add_zero] at h1
            exact h1.symm
          have hsum_eq : ∑ u : Fin n, m ⟨k - 1 - 0, by omega⟩ u * g u =
              ∑ u : Fin n, s ⟨k - 1, by omega⟩ u * g u := Finset.sum_congr rfl fun u _ => by rw [hseq u]
          simp only [snellMinDP, snellMaxDP, hsum_eq]; exact ⟨le_rfl, le_rfl⟩
      | succ r ih =>
          intro hr
          obtain ⟨ihL, ihR⟩ := ih (by omega)
          let t0 : Fin k := ⟨k - 1 - (r + 1), by omega⟩
          let t1 : Fin k := ⟨k - 1 - r, by omega⟩
          have ht_succ : t0.val + 1 = t1.val := by dsimp [t0, t1]; omega
          have hsplit : Finset.univ.filter (fun t : Fin k => k - 1 - (r + 1) ≤ t.val) =
              insert t0 (Finset.univ.filter fun t : Fin k => k - 1 - r ≤ t.val) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, t0]
            omega
          have hnot : t0 ∉ Finset.univ.filter (fun t : Fin k => k - 1 - r ≤ t.val) := by
            simp [t0]; omega
          rw [hsplit, Finset.sum_insert hnot]
          have hnext_eq : ∀ f : Fin n → ℝ,
              ∑ u : Fin n, a t0 u * (∑ x : Fin n, Q u x * f x) = ∑ x : Fin n, m t1 x * f x := fun f => by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            have htx : m t1 x = ∑ u : Fin n, a t0 u * Q u x := by
              have h := htrans t0 (by dsimp [t0]; omega) x
              have heq : (⟨t0.val + 1, by dsimp [t0]; omega⟩ : Fin k) = t1 := Fin.ext ht_succ
              rwa [heq] at h
            rw [htx, Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ => by ring
          constructor
          · calc ∑ u : Fin n, m t0 u * snellMinDP Q g (r + 1) u
                = (∑ u : Fin n, s t0 u * snellMinDP Q g (r + 1) u) +
                    (∑ u : Fin n, a t0 u * snellMinDP Q g (r + 1) u) := by
                      rw [← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl fun u _ => by rw [← add_mul, hsa t0 u]
              _ ≤ (∑ u : Fin n, s t0 u * g u) +
                    (∑ u : Fin n, a t0 u * (∑ x : Fin n, Q u x * snellMinDP Q g r x)) :=
                      add_le_add
                        (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hnn t0 u).2.1)
                        (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hnn t0 u).2.2)
              _ = (∑ u : Fin n, s t0 u * g u) + (∑ x : Fin n, m t1 x * snellMinDP Q g r x) := by
                    rw [hnext_eq]
              _ ≤ _ := add_le_add le_rfl ihL
          · calc (∑ u : Fin n, s t0 u * g u) +
                    (∑ t ∈ Finset.univ.filter (fun t : Fin k => k - 1 - r ≤ t.val), ∑ u : Fin n, s t u * g u)
                ≤ (∑ u : Fin n, s t0 u * g u) + (∑ x : Fin n, m t1 x * snellMaxDP Q g r x) :=
                    add_le_add le_rfl ihR
              _ = (∑ u : Fin n, s t0 u * g u) +
                    (∑ u : Fin n, a t0 u * (∑ x : Fin n, Q u x * snellMaxDP Q g r x)) := by
                    rw [hnext_eq]
              _ ≤ (∑ u : Fin n, s t0 u * snellMaxDP Q g (r + 1) u) +
                    (∑ u : Fin n, a t0 u * snellMaxDP Q g (r + 1) u) :=
                      add_le_add
                        (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hnn t0 u).2.1)
                        (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hnn t0 u).2.2)
              _ = ∑ u : Fin n, m t0 u * snellMaxDP Q g (r + 1) u := by
                    rw [← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun u _ => by rw [← add_mul, hsa t0 u]
    have hfull := hind (k - 1) (by omega)
    have hall : Finset.univ.filter (fun t : Fin k => k - 1 - (k - 1) ≤ t.val) = Finset.univ := by
      ext t; simp
    have hidx0 : (⟨k - 1 - (k - 1), by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by simp)
    have hsum_ν : ∑ t : Fin k, ∑ u : Fin n, s t u * g u = ∑ u : Fin n, ν u * g u := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul, hν u]
    rw [hall, hidx0, hsum_ν] at hfull
    exact hfull
  refine ⟨htel, ?_, ?_⟩
  · -- Rényi-2 (`α = 2`) weak duality via Cauchy–Schwarz!
    intro lam hlam_nn hlam_dp
    have h1 : 1 ≤ ∑ u : Fin n, ν u * lam u := by
      calc (1 : ℝ) = ∑ y : Fin n, m ⟨0, by omega⟩ y * 1 := by simp [hm0_sum]
        _ ≤ ∑ y : Fin n, m ⟨0, by omega⟩ y * snellMinDP Q lam (k - 1) y := by
              refine Finset.sum_le_sum fun y _ => ?_
              by_cases h0 : m ⟨0, by omega⟩ y = 0
              · simp [h0]
              · have hpos : 0 < m ⟨0, by omega⟩ y := lt_of_le_of_ne (hnn _ y).1 (Ne.symm h0)
                exact mul_le_mul_of_nonneg_left (hlam_dp y (hm0_supp y hpos)) hpos.le
        _ ≤ ∑ u : Fin n, ν u * lam u := (htel lam).1
    have hsupp_eq : ∑ u : Fin n, ν u * lam u = ∑ u ∈ D.kInBall k v, (ν u / Real.sqrt (w u)) * (Real.sqrt (w u) * lam u) := by
      rw [← Finset.sum_subset (Finset.subset_univ (D.kInBall k v))]
      · refine Finset.sum_congr rfl fun u _ => by
          have hs : Real.sqrt (w u) ≠ 0 := (Real.sqrt_pos.mpr (hw u)).ne'
          field_simp [hs]
      · intro u _ hnot
        have h0 : ν u = 0 := by
          by_contra hne
          exact hnot (hν_supp u (lt_of_le_of_ne (hν_nn u) (Ne.symm hne)))
        simp [h0]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (D.kInBall k v)
      (fun u => ν u / Real.sqrt (w u)) (fun u => Real.sqrt (w u) * lam u)
    rw [← hsupp_eq] at hcs
    have hsq1 : ∑ u ∈ D.kInBall k v, (ν u / Real.sqrt (w u)) ^ 2 ≤ weightedRenyi2Sum w ν := by
      have hterm : ∀ u : Fin n, (ν u / Real.sqrt (w u)) ^ 2 = (ν u) ^ 2 / w u := fun u => by
        rw [div_pow, Real.sq_sqrt (hw u).le]
      simp_rw [hterm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
        div_nonneg (sq_nonneg _) (hw u).le
    have hsq2 : ∑ u ∈ D.kInBall k v, (Real.sqrt (w u) * lam u) ^ 2 = ∑ u ∈ D.kInBall k v, w u * (lam u) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [mul_pow, Real.sq_sqrt (hw u).le]
    rw [hsq2] at hcs
    have h1sq : (1 : ℝ) ≤ (∑ u : Fin n, ν u * lam u) ^ 2 := by nlinarith
    have hprod_le : (∑ u ∈ D.kInBall k v, (ν u / Real.sqrt (w u)) ^ 2) * (∑ u ∈ D.kInBall k v, w u * (lam u) ^ 2) ≤
        weightedRenyi2Sum w ν * ∑ u ∈ D.kInBall k v, w u * (lam u) ^ 2 :=
      mul_le_mul_of_nonneg_right hsq1 (Finset.sum_nonneg fun u _ => mul_nonneg (hw u).le (sq_nonneg _))
    linarith
  · -- Shannon (`α = 1`) Log-Snell weak duality via `log x ≤ x - 1`!
    intro z hz_pos hz_dp
    have h0_le : 0 ≤ ∑ u : Fin n, ν u * Real.log (z u) := by
      calc (0 : ℝ) = ∑ y : Fin n, m ⟨0, by omega⟩ y * 0 := by simp
        _ ≤ ∑ y : Fin n, m ⟨0, by omega⟩ y * snellMinDP Q (fun u => Real.log (z u)) (k - 1) y := by
              refine Finset.sum_le_sum fun y _ => ?_
              by_cases h0 : m ⟨0, by omega⟩ y = 0
              · simp [h0]
              · have hpos : 0 < m ⟨0, by omega⟩ y := lt_of_le_of_ne (hnn _ y).1 (Ne.symm h0)
                exact mul_le_mul_of_nonneg_left (hz_dp y (hm0_supp y hpos)) hpos.le
        _ ≤ ∑ u : Fin n, ν u * Real.log (z u) := (htel (fun u => Real.log (z u))).1
    let Z : ℝ := ∑ u ∈ D.kInBall k v, w u * z u
    have hZ_pos : 0 < Z := by
      obtain ⟨u0, hu0⟩ : ∃ u0 : Fin n, 0 < ν u0 := by
        by_contra hall; push Not at hall
        have h0 : ∑ u, ν u = 0 := Finset.sum_eq_zero fun u _ => le_antisymm (hall u) (hν_nn u)
        linarith
      exact lt_of_lt_of_le (mul_pos (hw u0) (hz_pos u0))
        (Finset.single_le_sum (fun u _ => mul_nonneg (hw u).le (hz_pos u).le) (hν_supp u0 hu0))
    have hpt : ∀ u : Fin n,
        (if ν u = 0 then 0 else -ν u * Real.log (ν u / w u)) + ν u * Real.log (z u) - ν u * Real.log Z ≤
          (if u ∈ D.kInBall k v then w u * z u / Z else 0) - ν u := fun u => by
      by_cases h0 : ν u = 0
      · simp only [h0, ↓reduceIte, zero_mul, add_zero, sub_zero]
        split_ifs
        · exact div_nonneg (mul_pos (hw u) (hz_pos u)).le hZ_pos.le
        · exact le_rfl
      · have hpos : 0 < ν u := lt_of_le_of_ne (hν_nn u) (Ne.symm h0)
        have huB : u ∈ D.kInBall k v := hν_supp u hpos
        simp only [h0, huB, ↓reduceIte]
        have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos (hw u) (hz_pos u)) (mul_pos hpos hZ_pos))
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hrhs : ν u * (w u * z u / (ν u * Z) - 1) = w u * z u / Z - ν u := by
          field_simp [hpos.ne', hZ_pos.ne']
        rw [hrhs, Real.log_div (mul_pos (hw u) (hz_pos u)).ne' (mul_pos hpos hZ_pos).ne',
          Real.log_mul (hw u).ne' (hz_pos u).ne', Real.log_mul hpos.ne' hZ_pos.ne'] at hmul
        rw [Real.log_div hpos.ne' (hw u).ne']
        linarith
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hpt u
    have hZ_sum : ∑ u : Fin n, (if u ∈ D.kInBall k v then w u * z u / Z else 0) = 1 := by
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun u => u ∈ D.kInBall k v) = D.kInBall k v := by ext u; simp
      rw [hf, ← Finset.sum_div]; exact div_self hZ_pos.ne'
    have hent_eq : ∑ u : Fin n, (if ν u = 0 then 0 else -ν u * Real.log (ν u / w u)) =
        weightedShannonEntropy w ν := by
      unfold weightedShannonEntropy
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hν_sum, one_mul,
      hZ_sum, sub_self, hent_eq] at hsum
    have hlog_le : weightedShannonEntropy w ν ≤ Real.log Z := by linarith
    calc Real.exp (weightedShannonEntropy w ν) ≤ Real.exp (Real.log Z) := Real.exp_le_exp.mpr hlog_le
      _ = Z := Real.exp_log hZ_pos

/-- **Theorem 2C (`V71` — 5-Line Exact Subtree-Proportional BFS Tree Equivalence):**
    For EVERY finite weighted digraph `(D, w)` (`w > 0`, every vertex has an in-neighbor),
    EVERY `k ≥ 1`, and EVERY `v : Fin n`, there exists a backward Markov kernel `Q` and an
    `IsSnellStoppingFlow D Q k v m s a ν` achieving the **EXACT uniform weighted marginal**
    on `D.kInBall k v`, so BOTH `exp(H_1^{(w)}(ν)) = |B_k^-(v)|_w` AND
    `(weightedRenyi2Sum w ν)⁻¹ = |B_k^-(v)|_w`! -/
theorem snell_subtree_bfs_exact_attainment {n k : ℕ} (hk : 1 ≤ k)
    (D : OrientedDigraph n) (hin : ∀ u : Fin n, (D.inNbrs u).Nonempty)
    (w : Fin n → ℝ) (hw : ∀ u : Fin n, 0 < w u) (v : Fin n) :
    ∃ (Q : Fin n → Fin n → ℝ) (m s a : Fin k → Fin n → ℝ) (ν : Fin n → ℝ),
      IsBackMarkovKernel D Q ∧
      IsSnellStoppingFlow hk D Q v m s a ν ∧
      (∀ u : Fin n, ν u = if u ∈ D.kInBall k v then w u / (∑ x ∈ D.kInBall k v, w x) else 0) ∧
      Real.exp (weightedShannonEntropy w ν) = ∑ x ∈ D.kInBall k v, w x ∧
      (weightedRenyi2Sum w ν)⁻¹ = ∑ x ∈ D.kInBall k v, w x := by
  classical
  let B := D.kInBall k v
  have hB_ne : B.Nonempty := by
    obtain ⟨y, hy⟩ := hin v
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff k y v).mpr ⟨1, le_rfl, hk, ⟨v, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩
  let Wtot : ℝ := ∑ x ∈ B, w x
  have hWtot_pos : 0 < Wtot := Finset.sum_pos (fun x _ => hw x) hB_ne
  -- Step 1: Backward BFS distance `dist u ∈ {1, ..., k}` on `B`!
  have hex_walk : ∀ u : Fin n, u ∈ B → ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ D.hasWalk t u v := fun u hu =>
    (D.cumBall_eq_true_iff k u v).mp (Finset.mem_filter.mp hu).2
  let dist : Fin n → ℕ := fun u =>
    if h : u ∈ B then Nat.find (hex_walk u h) else 0
  have hdist_spec : ∀ u ∈ B, 1 ≤ dist u ∧ dist u ≤ k ∧ D.hasWalk (dist u) u v := fun u hu => by
    dsimp only [dist]; simp only [hu, ↓reduceDIte]; exact Nat.find_spec (hex_walk u hu)
  have hdist_min : ∀ u ∈ B, ∀ t : ℕ, 1 ≤ t → t ≤ k → D.hasWalk t u v → dist u ≤ t := fun u hu t ht1 htk hw => by
    dsimp only [dist]; simp only [hu, ↓reduceDIte]; exact Nat.find_min' (hex_walk u hu) ⟨ht1, htk, hw⟩
  -- Step 2: Pick a BFS parent `par u ∈ B` for each `u ∈ B` with `dist u ≥ 2` (`D.adj u (par u) = true`, `dist (par u) = dist u - 1`)!
  have hex_par : ∀ u : Fin n, u ∈ B → 2 ≤ dist u →
      ∃ p : Fin n, p ∈ B ∧ D.adj u p = true ∧ dist p = dist u - 1 := fun u hu hd2 => by
    obtain ⟨_, hdk, hwalk⟩ := hdist_spec u hu
    obtain ⟨d, hd_eq⟩ : ∃ d, dist u = d + 1 := ⟨dist u - 1, by omega⟩
    rw [hd_eq] at hwalk
    obtain ⟨p, hup, hpv⟩ := hwalk
    have hpB : p ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff k p v).mpr ⟨d, by omega, by omega, hpv⟩⟩
    have hdp_le : dist p ≤ d := hdist_min p hpB d (by omega) (by omega) hpv
    have hdp_ge : d ≤ dist p := by
      obtain ⟨hdp1, hdpk, hwp⟩ := hdist_spec p hpB
      have hwalk_u : D.hasWalk (dist p + 1) u v := ⟨p, hup, hwp⟩
      have hmin := hdist_min u hu (dist p + 1) (by omega) (by omega) hwalk_u
      omega
    exact ⟨p, hpB, hup, by omega⟩
  let par : Fin n → Fin n := fun u =>
    if h : u ∈ B ∧ 2 ≤ dist u then Classical.choose (hex_par u h.1 h.2) else v
  have hpar_spec : ∀ u ∈ B, 2 ≤ dist u →
      par u ∈ B ∧ D.adj u (par u) = true ∧ dist (par u) = dist u - 1 := fun u hu hd2 => by
    dsimp only [par]; simp only [hu, hd2, and_self, ↓reduceDIte]
    exact Classical.choose_spec (hex_par u hu hd2)
  -- Step 3: Tree children `ch y` and subtrees `subT y`!
  let ch (y : Fin n) : Finset (Fin n) := B.filter fun x => 2 ≤ dist x ∧ par x = y
  let isDesc : ℕ → Fin n → Fin n → Prop := fun r x y =>
    Nat.recOn r (fun x => x = y) (fun _ ih x => x ∈ B ∧ 2 ≤ dist x ∧ ih (par x)) x
  have hisDesc_dist : ∀ (r : ℕ) (x y : Fin n), isDesc r x y → x ∈ B → dist x = dist y + r ∧ y ∈ B := by
    intro r; induction r with
    | zero => intro x y h hx; change x = y at h; subst h; exact ⟨by omega, hx⟩
    | succ r ih =>
        intro x y ⟨hxB, hd2, hrest⟩ _
        obtain ⟨hpB, _, hdp⟩ := hpar_spec x hxB hd2
        obtain ⟨heq, hyB⟩ := ih (par x) y hrest hpB
        exact ⟨by omega, hyB⟩
  let isDescB : ℕ → Fin n → Fin n → Bool := fun r x y =>
    Nat.recOn r (fun x => decide (x = y))
      (fun _ ih x => decide (x ∈ B) && decide (2 ≤ dist x) && ih (par x)) x
  have hisDescB_iff : ∀ r x y, isDescB r x y = true ↔ isDesc r x y := by
    intro r; induction r with
    | zero => intro x y; change decide (x = y) = true ↔ x = y; simp only [decide_eq_true_eq]
    | succ r ih =>
        intro x y
        change ((decide (x ∈ B) && decide (2 ≤ dist x) && isDescB r (par x) y) = true) ↔
          (x ∈ B ∧ 2 ≤ dist x ∧ isDesc r (par x) y)
        simp only [Bool.and_eq_true, decide_eq_true_eq, ih, and_assoc]
  let subT (y : Fin n) : Finset (Fin n) :=
    B.filter fun x => (List.range (k + 1)).any (fun r => isDescB r x y) = true
  have hmem_subT : ∀ y x, x ∈ subT y ↔ x ∈ B ∧ ∃ r : ℕ, isDesc r x y ∧ r ≤ k := fun y x => by
    simp only [subT, Finset.mem_filter, List.any_eq_true, List.mem_range, hisDescB_iff]
    constructor
    · rintro ⟨hxB, r, hr, hd⟩; exact ⟨hxB, r, hd, by omega⟩
    · rintro ⟨hxB, r, hd, hr⟩; exact ⟨hxB, r, by omega, hd⟩
  -- Crucial partition identity: for `y ∈ B`, `subT y = insert y (ch y).biUnion subT` (pairwise disjoint)!
  have hy_in_subT : ∀ y ∈ B, y ∈ subT y := fun y hy =>
    (hmem_subT y y).mpr ⟨hy, 0, rfl, Nat.zero_le k⟩
  have hsubT_part : ∀ y ∈ B, subT y = insert y ((ch y).biUnion subT) ∧
      y ∉ (ch y).biUnion subT ∧
      ∀ c₁ ∈ ch y, ∀ c₂ ∈ ch y, c₁ ≠ c₂ → Disjoint (subT c₁) (subT c₂) := by
    intro y hyB
    have hdisj_ch : ∀ c₁ ∈ ch y, ∀ c₂ ∈ ch y, c₁ ≠ c₂ → Disjoint (subT c₁) (subT c₂) := by
      intro c₁ hc₁ c₂ hc₂ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
      have hxB : x ∈ B := ((hmem_subT c₁ x).mp hx₁).1
      obtain ⟨r₁, hd₁, _⟩ := ((hmem_subT c₁ x).mp hx₁).2
      obtain ⟨r₂, hd₂, _⟩ := ((hmem_subT c₂ x).mp hx₂).2
      have hdc₁ : dist c₁ = dist y + 1 := by
        have h := (Finset.mem_filter.mp hc₁).2
        have hp := (hpar_spec c₁ (Finset.mem_filter.mp hc₁).1 h.1).2.2
        rw [h.2] at hp; omega
      have hdc₂ : dist c₂ = dist y + 1 := by
        have h := (Finset.mem_filter.mp hc₂).2
        have hp := (hpar_spec c₂ (Finset.mem_filter.mp hc₂).1 h.1).2.2
        rw [h.2] at hp; omega
      have hr_eq : r₁ = r₂ := by
        have h1 := (hisDesc_dist r₁ x c₁ hd₁ hxB).1
        have h2 := (hisDesc_dist r₂ x c₂ hd₂ hxB).1
        omega
      subst hr_eq
      -- `isDesc r x a ∧ isDesc r x b → a = b`!
      have huniq : ∀ (r : ℕ) (a b z : Fin n), isDesc r z a → isDesc r z b → a = b := by
        intro r; induction r with
        | zero => intro a b z h1 h2; change z = a at h1; change z = b at h2; exact h1.symm.trans h2
        | succ r ih => intro a b z h1 h2; exact ih a b (par z) h1.2.2 h2.2.2
      exact hne (huniq r₁ c₁ c₂ x hd₁ hd₂)
    have hy_not : y ∉ (ch y).biUnion subT := by
      intro hmem
      obtain ⟨c, hc, hyc⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨r, hdr, _⟩ := ((hmem_subT c y).mp hyc).2
      have h1 := (hisDesc_dist r y c hdr hyB).1
      have hc_spec := Finset.mem_filter.mp hc
      have hpc := (hpar_spec c hc_spec.1 hc_spec.2.1).2.2
      rw [hc_spec.2.2] at hpc
      omega
    have hset : subT y = insert y ((ch y).biUnion subT) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_biUnion]
      constructor
      · intro hx
        have hxB : x ∈ B := ((hmem_subT y x).mp hx).1
        obtain ⟨r, hdr, hrk⟩ := ((hmem_subT y x).mp hx).2
        cases r with
        | zero => exact Or.inl hdr
        | succ r =>
            right
            -- Peel the last step `r` before `y` by proving `∀ r x, isDesc (r + 1) x y → ∃ c ∈ ch y, isDesc r x c`!
            have hpeel : ∀ (s : ℕ) (z : Fin n), isDesc (s + 1) z y → ∃ c ∈ ch y, isDesc s z c := by
              intro s; induction s with
              | zero =>
                  intro z ⟨hzB, hzd, hpy⟩
                  change par z = y at hpy
                  exact ⟨z, Finset.mem_filter.mpr ⟨hzB, hzd, hpy⟩, rfl⟩
              | succ s ihs =>
                  intro z ⟨hzB, hzd, hrest⟩
                  obtain ⟨c, hc, hzc⟩ := ihs (par z) hrest
                  exact ⟨c, hc, hzB, hzd, hzc⟩
            obtain ⟨c, hc, hxc⟩ := hpeel r x hdr
            exact ⟨c, hc, (hmem_subT c x).mpr ⟨hxB, r, hxc, by omega⟩⟩
      · rintro (rfl | ⟨c, hc, hxc⟩)
        · exact hy_in_subT x hyB
        · have hxB : x ∈ B := ((hmem_subT c x).mp hxc).1
          obtain ⟨r, hdx, _⟩ := ((hmem_subT c x).mp hxc).2
          have hc_spec := Finset.mem_filter.mp hc
          -- Append one step `c → y` to `isDesc r x c`!
          have happ : ∀ (s : ℕ) (z : Fin n), isDesc s z c → isDesc (s + 1) z y := by
            intro s; induction s with
            | zero =>
                intro z hz; change z = c at hz; subst hz
                exact ⟨hc_spec.1, hc_spec.2.1, hc_spec.2.2⟩
            | succ s ihs =>
                intro z ⟨hzB, hzd, hrest⟩
                exact ⟨hzB, hzd, ihs (par z) hrest⟩
          have hd_eq := (hisDesc_dist (r + 1) x y (happ r x hdx) hxB).1
          have hdx_k := (hdist_spec x hxB).2.1
          have hdy_1 := (hdist_spec y hyB).1
          exact (hmem_subT y x).mpr ⟨hxB, r + 1, happ r x hdx, by omega⟩
    exact ⟨hset, hy_not, hdisj_ch⟩
  let W : Fin n → ℝ := fun y => ∑ x ∈ subT y, w x
  have hW_pos : ∀ y ∈ B, 0 < W y := fun y hy => Finset.sum_pos (fun x _ => hw x) ⟨y, hy_in_subT y hy⟩
  have hW_rec : ∀ y ∈ B, W y = w y + ∑ c ∈ ch y, W c := fun y hy => by
    obtain ⟨hset, hnot, hdisj⟩ := hsubT_part y hy
    dsimp only [W]
    rw [hset, Finset.sum_insert hnot, Finset.sum_biUnion fun c₁ hc₁ c₂ hc₂ hne => hdisj c₁ hc₁ c₂ hc₂ hne]
  -- Partition of `B` into subtrees of roots `{y ∈ B | dist y = 1}`!
  let Roots : Finset (Fin n) := B.filter fun y => dist y = 1
  have hB_part : B = Roots.biUnion subT ∧ ∀ y₁ ∈ Roots, ∀ y₂ ∈ Roots, y₁ ≠ y₂ → Disjoint (subT y₁) (subT y₂) := by
    have hdisj : ∀ y₁ ∈ Roots, ∀ y₂ ∈ Roots, y₁ ≠ y₂ → Disjoint (subT y₁) (subT y₂) := by
      intro y₁ hy₁ y₂ hy₂ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
      have hxB : x ∈ B := ((hmem_subT y₁ x).mp hx₁).1
      obtain ⟨r₁, hd₁, _⟩ := ((hmem_subT y₁ x).mp hx₁).2
      obtain ⟨r₂, hd₂, _⟩ := ((hmem_subT y₂ x).mp hx₂).2
      have h1 := (hisDesc_dist r₁ x y₁ hd₁ hxB).1
      have h2 := (hisDesc_dist r₂ x y₂ hd₂ hxB).1
      have hd1 := (Finset.mem_filter.mp hy₁).2
      have hd2 := (Finset.mem_filter.mp hy₂).2
      have hr : r₁ = r₂ := by omega
      subst hr
      have huniq : ∀ (r : ℕ) (a b z : Fin n), isDesc r z a → isDesc r z b → a = b := by
        intro r; induction r with
        | zero => intro a b z h1 h2; change z = a at h1; change z = b at h2; exact h1.symm.trans h2
        | succ r ih => intro a b z h1 h2; exact ih a b (par z) h1.2.2 h2.2.2
      exact hne (huniq r₁ y₁ y₂ x hd₁ hd₂)
    have hset : B = Roots.biUnion subT := by
      ext x; simp only [Finset.mem_biUnion]
      constructor
      · intro hxB
        -- Climb `par` until `dist = 1`!
        have hclimb : ∀ (d : ℕ) (z : Fin n), z ∈ B → dist z = d + 1 →
            ∃ y ∈ Roots, isDesc d z y := by
          intro d; induction d with
          | zero =>
              intro z hz hdz
              exact ⟨z, Finset.mem_filter.mpr ⟨hz, hdz⟩, rfl⟩
          | succ d ih =>
              intro z hz hdz
              obtain ⟨hpB, _, hdp⟩ := hpar_spec z hz (by omega)
              obtain ⟨y, hyR, hdesc⟩ := ih (par z) hpB (by omega)
              exact ⟨y, hyR, hz, by omega, hdesc⟩
        have hd1 := (hdist_spec x hxB).1; have hdk := (hdist_spec x hxB).2.1
        obtain ⟨y, hyR, hdesc⟩ := hclimb (dist x - 1) x hxB (by omega)
        exact ⟨y, hyR, (hmem_subT y x).mpr ⟨hxB, dist x - 1, hdesc, by omega⟩⟩
      · rintro ⟨_, _, hx⟩; exact ((hmem_subT _ _).mp hx).1
    exact ⟨hset, hdisj⟩
  have hRoots_sum : ∑ y ∈ Roots, W y = Wtot := by
    dsimp only [Wtot, W]
    rw [hB_part.1, Finset.sum_biUnion fun y₁ hy₁ y₂ hy₂ hne => hB_part.2 y₁ hy₁ y₂ hy₂ hne]
  -- Step 4: Construct `Q`, `m`, `s`, `a`, `ν`!
  let Q : Fin n → Fin n → ℝ := fun u x =>
    if h : u ∈ B ∧ (ch u).Nonempty then
      if x ∈ ch u then W x / (∑ c ∈ ch u, W c) else 0
    else
      if x = Classical.choose (hin u) then 1 else 0
  have hQ_markov : IsBackMarkovKernel D Q := by
    refine ⟨fun u x => ?_, fun u => ?_, fun u x hpos => ?_⟩
    · dsimp only [Q]; split_ifs with h1 h2
      · have hden : 0 < ∑ c ∈ ch u, W c :=
          Finset.sum_pos (fun c hc => hW_pos c (Finset.mem_filter.mp hc).1) h1.2
        exact div_nonneg (hW_pos x (Finset.mem_filter.mp h2).1).le hden.le
      · exact le_rfl
      · norm_num
      · exact le_rfl
    · dsimp only [Q]; split_ifs with h1
      · rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun x => x ∈ ch u) = ch u := by ext x; simp
        have hden : 0 < ∑ c ∈ ch u, W c :=
          Finset.sum_pos (fun c hc => hW_pos c (Finset.mem_filter.mp hc).1) h1.2
        rw [hf, ← Finset.sum_div, div_self hden.ne']
      · simp
    · dsimp only [Q] at hpos
      split_ifs at hpos with h1 h2 h3
      · have hx := Finset.mem_filter.mp h2
        have hpar := hpar_spec x hx.1 hx.2.1
        rw [hx.2.2] at hpar; exact hpar.2.1
      · linarith
      · subst h3; exact (Finset.mem_filter.mp (Classical.choose_spec (hin u))).2
      · linarith
  let m : Fin k → Fin n → ℝ := fun t u =>
    if u ∈ B ∧ dist u = t.val + 1 then W u / Wtot else 0
  let s : Fin k → Fin n → ℝ := fun t u =>
    if u ∈ B ∧ dist u = t.val + 1 then w u / Wtot else 0
  let a : Fin k → Fin n → ℝ := fun t u =>
    if u ∈ B ∧ dist u = t.val + 1 then (W u - w u) / Wtot else 0
  let ν : Fin n → ℝ := fun u => if u ∈ B then w u / Wtot else 0
  have hflow : IsSnellStoppingFlow hk D Q v m s a ν := by
    refine ⟨fun t u => ?_, ?_, ?_, fun t u => ?_, fun t ht x => ?_, fun u => ?_, fun u => ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · dsimp only [m]; split_ifs with h; exact div_nonneg (hW_pos u h.1).le hWtot_pos.le; exact le_rfl
      · dsimp only [s]; split_ifs; exact div_nonneg (hw u).le hWtot_pos.le; exact le_rfl
      · dsimp only [a]; split_ifs with h
        · have hge : w u ≤ W u := by
            rw [hW_rec u h.1]
            have : 0 ≤ ∑ c ∈ ch u, W c := Finset.sum_nonneg fun c hc => (hW_pos c (Finset.mem_filter.mp hc).1).le
            linarith
          exact div_nonneg (by linarith) hWtot_pos.le
        · exact le_rfl
    · dsimp only [m]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun u => u ∈ B ∧ dist u = 0 + 1) = Roots := by
        ext u; simp [Roots]
      rw [hf, ← Finset.sum_div, hRoots_sum, div_self hWtot_pos.ne']
    · intro u hpos
      dsimp only [m] at hpos
      split_ifs at hpos with h
      · have hwalk := (hdist_spec u h.1).2.2
        rw [h.2] at hwalk
        obtain ⟨z, huz, hzv⟩ := hwalk; change z = v at hzv; subst hzv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩
      · linarith
    · dsimp only [m, s, a]; split_ifs <;> ring
    · -- Flow conservation `m (t + 1) x = ∑ u, a t u * Q u x`!
      by_cases hx : x ∈ B ∧ dist x = t.val + 2
      · dsimp only [m]
        have hx_cond : x ∈ B ∧ dist x = (⟨t.val + 1, ht⟩ : Fin k).val + 1 := ⟨hx.1, hx.2⟩
        rw [ite_eq_left hx_cond]
        have hpar_x := hpar_spec x hx.1 (by omega)
        set p := par x
        have hp_cond : p ∈ B ∧ dist p = t.val + 1 := ⟨hpar_x.1, by omega⟩
        have hx_ch : x ∈ ch p := Finset.mem_filter.mpr ⟨hx.1, by omega, rfl⟩
        rw [Finset.sum_eq_single p]
        · dsimp only [a, Q]
          have hch_ne : (ch p).Nonempty := ⟨x, hx_ch⟩
          rw [ite_eq_left hp_cond, dite_eq_left ⟨hpar_x.1, hch_ne⟩, ite_eq_left hx_ch]
          have hsum_ch : ∑ c ∈ ch p, W c = W p - w p := by linarith [hW_rec p hpar_x.1]
          have hch_pos : 0 < W p - w p := by
            rw [← hsum_ch]; exact Finset.sum_pos (fun c hc => hW_pos c (Finset.mem_filter.mp hc).1) hch_ne
          rw [hsum_ch]; field_simp [hch_pos.ne', hWtot_pos.ne']
        · intro u _ hup
          dsimp only [a, Q]
          by_cases hu : u ∈ B ∧ dist u = t.val + 1
          · rw [ite_eq_left hu]
            by_cases hch : (ch u).Nonempty
            · rw [dite_eq_left ⟨hu.1, hch⟩]
              have hnot : x ∉ ch u := fun hmem => hup (Finset.mem_filter.mp hmem).2.2.symm
              rw [ite_eq_right hnot, mul_zero]
            · have hch0 : ch u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hch
              have hWeq : W u = w u := by rw [hW_rec u hu.1, hch0, Finset.sum_empty, add_zero]
              rw [hWeq, sub_self, zero_div, zero_mul]
          · rw [ite_eq_right hu, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ p) hnot
      · dsimp only [m]
        have hx_not : ¬(x ∈ B ∧ dist x = (⟨t.val + 1, ht⟩ : Fin k).val + 1) := hx
        rw [ite_eq_right hx_not]
        symm; refine Finset.sum_eq_zero fun u _ => ?_
        dsimp only [a, Q]
        by_cases hu : u ∈ B ∧ dist u = t.val + 1
        · rw [ite_eq_left hu]
          by_cases hch : (ch u).Nonempty
          · rw [dite_eq_left ⟨hu.1, hch⟩]
            have hnot : x ∉ ch u := fun hmem => by
              have hspec := Finset.mem_filter.mp hmem
              have hpx := (hpar_spec x hspec.1 hspec.2.1).2.2
              rw [hspec.2.2, hu.2] at hpx
              exact hx ⟨hspec.1, by omega⟩
            rw [ite_eq_right hnot, mul_zero]
          · have hch0 : ch u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hch
            have hWeq : W u = w u := by rw [hW_rec u hu.1, hch0, Finset.sum_empty, add_zero]
            rw [hWeq, sub_self, zero_div, zero_mul]
        · rw [ite_eq_right hu, zero_mul]
    · -- At `t = k - 1`, `ch u = ∅` so `W u = w u`, hence `a (k - 1) u = 0`!
      dsimp only [a]
      split_ifs with hu
      · have hch0 : ch u = ∅ := by
          ext c; simp only [ch, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hcB hc2 hpar_c
          have hdk := (hdist_spec c hcB).2.1
          have hdp := (hpar_spec c hcB hc2).2.2
          have hdu := hu.2
          rw [hpar_c] at hdp; omega
        have hWeq : W u = w u := by rw [hW_rec u hu.1, hch0, Finset.sum_empty, add_zero]
        rw [hWeq, sub_self, zero_div]
      · rfl
    · -- `ν u = ∑ t, s t u`!
      by_cases huB : u ∈ B
      · dsimp only [ν, s]
        rw [ite_eq_left huB]
        have hd1 := (hdist_spec u huB).1; have hdk := (hdist_spec u huB).2.1
        let tu : Fin k := ⟨dist u - 1, by omega⟩
        rw [Finset.sum_eq_single tu]
        · have htu : u ∈ B ∧ dist u = tu.val + 1 := ⟨huB, by dsimp [tu]; omega⟩
          rw [ite_eq_left htu]
        · intro t _ hne
          have hnot : ¬(u ∈ B ∧ dist u = t.val + 1) := fun h => hne (Fin.ext (by dsimp [tu]; omega))
          rw [ite_eq_right hnot]
        · intro hnot; exact absurd (Finset.mem_univ tu) hnot
      · dsimp only [ν, s]
        rw [ite_eq_right huB]
        symm; exact Finset.sum_eq_zero fun t _ => ite_eq_right (fun h => huB h.1)
  -- Evaluate `exp(H_1^{(w)}(ν)) = Wtot` and `(weightedRenyi2Sum w ν)⁻¹ = Wtot`!
  have hH1 : Real.exp (weightedShannonEntropy w ν) = Wtot := by
    have hent : weightedShannonEntropy w ν = Real.log Wtot := by
      unfold weightedShannonEntropy
      have hpt : ∀ u : Fin n,
          (if ν u = 0 then 0 else ν u * Real.log (ν u / w u)) =
            if u ∈ B then -(w u / Wtot) * Real.log Wtot else 0 := fun u => by
        by_cases huB : u ∈ B
        · have hν_eq : ν u = w u / Wtot := ite_eq_left huB
          have hpos : 0 < ν u := hν_eq ▸ div_pos (hw u) hWtot_pos
          rw [ite_eq_right hpos.ne', ite_eq_left huB, hν_eq]
          have hdiv : w u / Wtot / w u = 1 / Wtot := by field_simp [(hw u).ne', hWtot_pos.ne']
          rw [hdiv, Real.log_div one_ne_zero hWtot_pos.ne', Real.log_one, zero_sub]; ring
        · have h0 : ν u = 0 := ite_eq_right huB
          rw [ite_eq_left h0, ite_eq_right huB]
      simp_rw [hpt, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun u => u ∈ B) = B := by ext u; simp
      rw [hf]
      have hsum : ∑ u ∈ B, -(w u / Wtot) * Real.log Wtot = -Real.log Wtot := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.sum_div, div_self hWtot_pos.ne']; ring
      rw [hsum, neg_neg]
    rw [hent, Real.exp_log hWtot_pos]
  have hH2 : (weightedRenyi2Sum w ν)⁻¹ = Wtot := by
    have hsum : weightedRenyi2Sum w ν = Wtot⁻¹ := by
      unfold weightedRenyi2Sum
      have hpt : ∀ u : Fin n, (ν u) ^ 2 / w u = if u ∈ B then w u / Wtot ^ 2 else 0 := fun u => by
        by_cases huB : u ∈ B
        · have hν_eq : ν u = w u / Wtot := ite_eq_left huB
          rw [ite_eq_left huB, hν_eq]; field_simp [(hw u).ne', hWtot_pos.ne']
        · have h0 : ν u = 0 := ite_eq_right huB
          rw [ite_eq_right huB, h0]; ring
      simp_rw [hpt, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun u => u ∈ B) = B := by ext u; simp
      rw [hf, ← Finset.sum_div]
      change Wtot / Wtot ^ 2 = Wtot⁻¹
      field_simp [hWtot_pos.ne']
    rw [hsum, inv_inv]
  exact ⟨Q, m, s, a, ν, hQ_markov, hflow, fun _ => rfl, hH1, hH2⟩

/-- **Theorem 3 (`V71` — Exact 6-Term Wald–Shannon Stopped Markov Balance Identity & TT-Confusion Annihilation):**
    For EVERY finite weighted digraph `(D, w)` (`w > 0`, `∀ u, 0 < wOutDeg D w u`), stationary
    `π > 0` (`∑ π = 1`) for the weighted random walk `P(x, y) = (w y / d_w^+(x)) * 1_{x→y}`,
    reversed kernel `P*(v, y) = π y * P y v / π v`, potential `Φ u = log (π u / w u)`, and ANY
    causal `k = 2` stopping rule `σ : Fin n → Fin n → ℝ` (`0 ≤ σ v y ≤ 1`):
    1. Exact 6-term Wald–Shannon identity equating `∑ v, π v * H_1^{(w)}(ν_v^{(σ)})` to
       `stopped-marginal log-degree + stopping decision entropy + step-1 KL surplus + 2-step branching surplus + ΔΦ - TT confusion`.
    2. Nonnegativity of `klStep1 ≥ 0`, `branchSurplus ≥ 0`, and `ttConfusion ≥ 0`.
    3. Exact TT-confusion annihilation: if `σ v y = 0` on every transitive-triangle overlap
       `y ∈ I_D(v) ∩ R_2^-(v)`, then `ttConfusion = 0` identically! -/
theorem wald_shannon_stopped_markov_balance_and_tt_annihilation {n : ℕ}
    (D : OrientedDigraph n) (w : Fin n → ℝ) (hw : ∀ u : Fin n, 0 < w u)
    (hdeg : ∀ u : Fin n, 0 < wOutDeg D w u)
    (π : Fin n → ℝ) (hπ_pos : ∀ u : Fin n, 0 < π u) (_hπ_sum : ∑ u : Fin n, π u = 1)
    (hstat : ∀ v : Fin n, ∑ x : Fin n, π x * (if D.adj x v = true then w v / wOutDeg D w x else 0) = π v)
    (σ : Fin n → Fin n → ℝ) (hσ : ∀ v y : Fin n, 0 ≤ σ v y ∧ σ v y ≤ 1) :
    let P : Fin n → Fin n → ℝ := fun x y => if D.adj x y = true then w y / wOutDeg D w x else 0
    let Prev : Fin n → Fin n → ℝ := fun v y => π y * P y v / π v
    let Φ : Fin n → ℝ := fun u => Real.log (π u / w u)
    let p2 : Fin n → ℝ := fun v => ∑ y : Fin n, Prev v y * (1 - σ v y)
    let ν1 : Fin n → Fin n → ℝ := fun v u => Prev v u * σ v u
    let ν2 : Fin n → Fin n → ℝ := fun v u => ∑ y : Fin n, Prev v y * (1 - σ v y) * Prev y u
    let ν : Fin n → Fin n → ℝ := fun v u => ν1 v u + ν2 v u
    let νbar : Fin n → ℝ := fun u => ∑ v : Fin n, π v * ν v u
    let h2 : ℝ → ℝ := fun p => -(if p = 0 then 0 else p * Real.log p) - (if 1 - p = 0 then 0 else (1 - p) * Real.log (1 - p))
    let klStep1 : ℝ := ∑ v : Fin n, π v * ∑ y : Fin n,
      if Prev v y * (1 - σ v y) = 0 then 0 else Prev v y * (1 - σ v y) * Real.log ((1 - σ v y) / p2 v)
    let branchSurplus : ℝ := ∑ v : Fin n, π v * ∑ y : Fin n, ∑ x : Fin n,
      if Prev v y * (1 - σ v y) * Prev y x = 0 then 0
      else Prev v y * (1 - σ v y) * Prev y x * Real.log ((Prev y x * p2 v) / ν2 v x)
    let ΔΦ : ℝ := ∑ v : Fin n, π v * (∑ y : Fin n, Prev v y * σ v y * (Φ v - Φ y) +
      ∑ y : Fin n, ∑ x : Fin n, Prev v y * (1 - σ v y) * Prev y x * (Φ y - Φ x))
    let ttConfusion : ℝ := ∑ v : Fin n, π v * ∑ u : Fin n,
      ((if ν1 v u = 0 then 0 else -ν1 v u * Real.log (ν1 v u / ν v u)) +
       (if ν2 v u = 0 then 0 else -ν2 v u * Real.log (ν2 v u / ν v u)))
    -- (1) Exact 6-term Wald–Shannon balance identity
    (∑ v : Fin n, π v * weightedShannonEntropy w (ν v) =
      (∑ u : Fin n, νbar u * Real.log (wOutDeg D w u)) +
      (∑ v : Fin n, π v * ∑ y : Fin n, Prev v y * h2 (σ v y)) +
      klStep1 + branchSurplus + ΔΦ - ttConfusion) ∧
    -- (2) Nonnegativity of `klStep1`, `branchSurplus`, and `ttConfusion`
    (0 ≤ klStep1 ∧ 0 ≤ branchSurplus ∧ 0 ≤ ttConfusion) ∧
    -- (3) Exact TT-confusion annihilation when `σ|_{I_D(v) ∩ R_2^-(v)} = 0`
    ((∀ v y : Fin n, y ∈ D.inNbrs v → y ∈ exactInReach D 2 v → σ v y = 0) → ttConfusion = 0) := by
  intro P Prev Φ p2 ν1 ν2 ν νbar h2 klStep1 branchSurplus ΔΦ ttConfusion
  have hP_nn : ∀ x y, 0 ≤ P x y := fun x y => by
    dsimp [P]; split_ifs; exact div_nonneg (hw y).le (hdeg x).le; exact le_rfl
  have hPrev_nn : ∀ v y, 0 ≤ Prev v y := fun v y => div_nonneg (mul_nonneg (hπ_pos y).le (hP_nn y v)) (hπ_pos v).le
  have hPrev_row : ∀ v, ∑ y : Fin n, Prev v y = 1 := fun v => by
    dsimp only [Prev]; rw [← Finset.sum_div, hstat v, div_self (hπ_pos v).ne']
  have hPrev_log : ∀ v y : Fin n, 0 < Prev v y →
      -Real.log (Prev v y / w y) = Real.log (wOutDeg D w y) + Φ v - Φ y := fun v y hpos => by
    have hadj : D.adj y v = true := by
      by_contra hf; have hfalse : D.adj y v = false := Bool.eq_false_iff.mpr hf
      dsimp [Prev, P] at hpos; simp [hfalse] at hpos
    have hval : Prev v y / w y = (π y / w y) / (wOutDeg D w y * (π v / w v)) := by
      dsimp only [Prev, P]; simp only [hadj, ↓reduceIte]
      field_simp [(hπ_pos v).ne', (hw v).ne', (hw y).ne', (hdeg y).ne']
    rw [hval, Real.log_div (div_pos (hπ_pos y) (hw y)).ne' (mul_pos (hdeg y) (div_pos (hπ_pos v) (hw v))).ne',
      Real.log_mul (hdeg y).ne' (div_pos (hπ_pos v) (hw v)).ne']
    dsimp only [Φ]; ring
  have hν1_nn : ∀ v u, 0 ≤ ν1 v u := fun v u => mul_nonneg (hPrev_nn v u) (hσ v u).1
  have hν2_nn : ∀ v u, 0 ≤ ν2 v u := fun v u =>
    Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hPrev_nn v y) (by linarith [(hσ v y).2])) (hPrev_nn y u)
  have hν_nn : ∀ v u, 0 ≤ ν v u := fun v u => add_nonneg (hν1_nn v u) (hν2_nn v u)
  have hp2_nn : ∀ v, 0 ≤ p2 v := fun v =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hPrev_nn v y) (by linarith [(hσ v y).2])
  -- Step 1: Exact algebraic expansion of `weightedShannonEntropy w (ν v) + ttConfusion_v`!
  have hsplit_tt : ∀ v : Fin n,
      weightedShannonEntropy w (ν v) +
        ∑ u : Fin n, ((if ν1 v u = 0 then 0 else -ν1 v u * Real.log (ν1 v u / ν v u)) +
                      (if ν2 v u = 0 then 0 else -ν2 v u * Real.log (ν2 v u / ν v u))) =
        (∑ u : Fin n, if ν1 v u = 0 then 0 else -ν1 v u * Real.log (ν1 v u / w u)) +
        (∑ u : Fin n, if ν2 v u = 0 then 0 else -ν2 v u * Real.log (ν2 v u / w u)) := fun v => by
    unfold weightedShannonEntropy
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h1 : ν1 v u = 0 <;> by_cases h2 : ν2 v u = 0
    · have h0 : ν v u = 0 := by dsimp [ν]; linarith
      simp [h1, h2, h0]
    · have h2p : 0 < ν2 v u := lt_of_le_of_ne (hν2_nn v u) (Ne.symm h2)
      have heq : ν v u = ν2 v u := by dsimp [ν]; linarith
      simp only [h1, h2, heq, ↓reduceIte, div_self h2p.ne', Real.log_one, mul_zero,
        zero_add, add_zero]; ring
    · have h1p : 0 < ν1 v u := lt_of_le_of_ne (hν1_nn v u) (Ne.symm h1)
      have heq : ν v u = ν1 v u := by dsimp [ν]; linarith
      simp only [h1, h2, heq, ↓reduceIte, div_self h1p.ne', Real.log_one, mul_zero,
        add_zero]; ring
    · have h1p : 0 < ν1 v u := lt_of_le_of_ne (hν1_nn v u) (Ne.symm h1)
      have h2p : 0 < ν2 v u := lt_of_le_of_ne (hν2_nn v u) (Ne.symm h2)
      have hnp : 0 < ν v u := add_pos h1p h2p
      simp only [h1, h2, hnp.ne', ↓reduceIte]
      rw [Real.log_div hnp.ne' (hw u).ne', Real.log_div h1p.ne' hnp.ne',
        Real.log_div h2p.ne' hnp.ne', Real.log_div h1p.ne' (hw u).ne',
        Real.log_div h2p.ne' (hw u).ne']
      have : ν v u = ν1 v u + ν2 v u := rfl
      rw [this]; ring
  -- Step 2: Expand the `τ = 1` entropy term at each `v`!
  have hexp_τ1 : ∀ v : Fin n,
      (∑ u : Fin n, if ν1 v u = 0 then 0 else -ν1 v u * Real.log (ν1 v u / w u)) =
        (∑ y : Fin n, ν1 v y * (Real.log (wOutDeg D w y) + Φ v - Φ y)) +
        (∑ y : Fin n, Prev v y * (-(if σ v y = 0 then 0 else σ v y * Real.log (σ v y)))) := fun v => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h0 : ν1 v y = 0
    · simp only [h0, ↓reduceIte, zero_mul, zero_add]
      dsimp only [ν1] at h0
      rcases mul_eq_zero.mp h0 with hp0 | hs0
      · simp [hp0]
      · simp [hs0]
    · have hpos : 0 < ν1 v y := lt_of_le_of_ne (hν1_nn v y) (Ne.symm h0)
      have hp_pos : 0 < Prev v y := by
        by_contra hle; have hz : Prev v y = 0 := le_antisymm (not_lt.mp hle) (hPrev_nn v y)
        dsimp [ν1] at hpos; rw [hz, zero_mul] at hpos; linarith
      have hs_pos : 0 < σ v y := by
        by_contra hle; have hz : σ v y = 0 := le_antisymm (not_lt.mp hle) (hσ v y).1
        dsimp [ν1] at hpos; rw [hz, mul_zero] at hpos; linarith
      simp only [h0, hs_pos.ne', ↓reduceIte]
      have hmul_div : ν1 v y / w y = (Prev v y / w y) * σ v y := by dsimp [ν1]; ring
      rw [hmul_div, Real.log_mul (div_pos hp_pos (hw y)).ne' hs_pos.ne']
      have hl := hPrev_log v y hp_pos
      have hl' : Real.log (Prev v y / w y) = -(Real.log (wOutDeg D w y) + Φ v - Φ y) := by linarith
      dsimp only [ν1]; rw [hl']; ring
  -- Step 3: Expand the `τ = 2` entropy term + `klStep1_v` + `branchSurplus_v` at each `v`!
  have hexp_τ2 : ∀ v : Fin n,
      (∑ x : Fin n, if ν2 v x = 0 then 0 else -ν2 v x * Real.log (ν2 v x / w x)) =
        (∑ y : Fin n, ∑ x : Fin n, Prev v y * (1 - σ v y) * Prev y x * (Real.log (wOutDeg D w x) + Φ y - Φ x)) +
        (∑ y : Fin n, Prev v y * (-(if 1 - σ v y = 0 then 0 else (1 - σ v y) * Real.log (1 - σ v y)))) +
        (∑ y : Fin n, if Prev v y * (1 - σ v y) = 0 then 0 else Prev v y * (1 - σ v y) * Real.log ((1 - σ v y) / p2 v)) +
        (∑ y : Fin n, ∑ x : Fin n, if Prev v y * (1 - σ v y) * Prev y x = 0 then 0
          else Prev v y * (1 - σ v y) * Prev y x * Real.log ((Prev y x * p2 v) / ν2 v x)) := fun v => by
    -- Express every single sum as a double sum over `(y, x)` using `∑_x Prev y x = 1` and `∑_y Prev v y (1 - σ v y) Prev y x = ν2 v x`!
    have hL : (∑ x : Fin n, if ν2 v x = 0 then 0 else -ν2 v x * Real.log (ν2 v x / w x)) =
        ∑ y : Fin n, ∑ x : Fin n,
          if Prev v y * (1 - σ v y) * Prev y x = 0 then 0
          else -(Prev v y * (1 - σ v y) * Prev y x) * Real.log (ν2 v x / w x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h0 : ν2 v x = 0
      · simp only [h0, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun y _ => ?_
        have hterm0 : Prev v y * (1 - σ v y) * Prev y x = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
            mul_nonneg (mul_nonneg (hPrev_nn v z) (by linarith [(hσ v z).2])) (hPrev_nn z x)).mp h0 y (Finset.mem_univ y)
        simp [hterm0]
      · simp only [h0, ↓reduceIte]
        have hsum_eq : ∑ y : Fin n, (if Prev v y * (1 - σ v y) * Prev y x = 0 then 0
            else -(Prev v y * (1 - σ v y) * Prev y x) * Real.log (ν2 v x / w x)) =
            -(∑ y : Fin n, Prev v y * (1 - σ v y) * Prev y x) * Real.log (ν2 v x / w x) := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs with ht
          · simp [ht]
          · ring
        exact hsum_eq.symm
    have hR2 : (∑ y : Fin n, Prev v y * (-(if 1 - σ v y = 0 then 0 else (1 - σ v y) * Real.log (1 - σ v y)))) +
        (∑ y : Fin n, if Prev v y * (1 - σ v y) = 0 then 0 else Prev v y * (1 - σ v y) * Real.log ((1 - σ v y) / p2 v)) =
        ∑ y : Fin n, ∑ x : Fin n,
          if Prev v y * (1 - σ v y) * Prev y x = 0 then 0
          else -(Prev v y * (1 - σ v y) * Prev y x) * Real.log (p2 v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy0 : Prev v y * (1 - σ v y) = 0
      · have hzeroR : ∑ x : Fin n, (if Prev v y * (1 - σ v y) * Prev y x = 0 then 0
            else -(Prev v y * (1 - σ v y) * Prev y x) * Real.log (p2 v)) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [hy0]
        rw [hzeroR]; simp only [hy0, ↓reduceIte, add_zero]
        rcases mul_eq_zero.mp hy0 with hp0 | hs0
        · simp [hp0]
        · simp [hs0]
      · have hyp : 0 < Prev v y * (1 - σ v y) := lt_of_le_of_ne
          (mul_nonneg (hPrev_nn v y) (by linarith [(hσ v y).2])) (Ne.symm hy0)
        have h1s_pos : 0 < 1 - σ v y := by
          by_contra hle; have hz : 1 - σ v y = 0 := le_antisymm (not_lt.mp hle) (by linarith [(hσ v y).2])
          rw [hz, mul_zero] at hyp; linarith
        have hp2_pos : 0 < p2 v := lt_of_lt_of_le hyp
          (Finset.single_le_sum (f := fun z => Prev v z * (1 - σ v z))
            (fun z _ => mul_nonneg (hPrev_nn v z) (by linarith [(hσ v z).2])) (Finset.mem_univ y))
        simp only [hy0, h1s_pos.ne', ↓reduceIte]
        rw [Real.log_div h1s_pos.ne' hp2_pos.ne']
        have hsum_x : ∑ x : Fin n, (if Prev v y * (1 - σ v y) * Prev y x = 0 then 0
            else -(Prev v y * (1 - σ v y) * Prev y x) * Real.log (p2 v)) =
            -(Prev v y * (1 - σ v y)) * Real.log (p2 v) := by
          have h1 : ∀ x : Fin n, (if Prev v y * (1 - σ v y) * Prev y x = 0 then 0
              else -(Prev v y * (1 - σ v y) * Prev y x) * Real.log (p2 v)) =
              (-(Prev v y * (1 - σ v y)) * Real.log (p2 v)) * Prev y x := fun x => by
            split_ifs with ht
            · have hPx : Prev y x = 0 := (mul_eq_zero.mp ht).resolve_left hy0
              simp [hPx]
            · ring
          simp_rw [h1, ← Finset.mul_sum, hPrev_row y, mul_one]
        rw [hsum_x]; ring
    rw [hL, add_assoc (∑ y, ∑ x, _), hR2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases ht : Prev v y * (1 - σ v y) * Prev y x = 0
    · simp [ht]
    · have ht_pos : 0 < Prev v y * (1 - σ v y) * Prev y x := lt_of_le_of_ne
        (mul_nonneg (mul_nonneg (hPrev_nn v y) (by linarith [(hσ v y).2])) (hPrev_nn y x)) (Ne.symm ht)
      have hPy_pos : 0 < Prev y x := by
        by_contra hle; have hz : Prev y x = 0 := le_antisymm (not_lt.mp hle) (hPrev_nn y x)
        rw [hz, mul_zero] at ht_pos; linarith
      have hp2_pos : 0 < p2 v := by
        have h1 : 0 < Prev v y * (1 - σ v y) := by
          by_contra hle
          have hz : Prev v y * (1 - σ v y) = 0 := le_antisymm (not_lt.mp hle)
            (mul_nonneg (hPrev_nn v y) (by linarith [(hσ v y).2]))
          rw [hz, zero_mul] at ht_pos; linarith
        exact lt_of_lt_of_le h1
          (Finset.single_le_sum (f := fun z => Prev v z * (1 - σ v z))
            (fun z _ => mul_nonneg (hPrev_nn v z) (by linarith [(hσ v z).2])) (Finset.mem_univ y))
      have hν2_pos : 0 < ν2 v x := lt_of_lt_of_le ht_pos
        (Finset.single_le_sum (f := fun z => Prev v z * (1 - σ v z) * Prev z x)
          (fun z _ => mul_nonneg (mul_nonneg (hPrev_nn v z) (by linarith [(hσ v z).2])) (hPrev_nn z x))
          (Finset.mem_univ y))
      simp only [ht, ↓reduceIte]
      have hl := hPrev_log y x hPy_pos
      have hl' : Real.log (Prev y x) = Real.log (w x) - (Real.log (wOutDeg D w x) + Φ y - Φ x) := by
        rw [Real.log_div hPy_pos.ne' (hw x).ne'] at hl; linarith
      rw [Real.log_div (mul_pos hPy_pos hp2_pos).ne' hν2_pos.ne',
        Real.log_mul hPy_pos.ne' hp2_pos.ne',
        Real.log_div hν2_pos.ne' (hw x).ne', hl']
      ring
  -- Step 4: Assemble the exact 6-term identity!
  have hid : ∑ v : Fin n, π v * weightedShannonEntropy w (ν v) =
      (∑ u : Fin n, νbar u * Real.log (wOutDeg D w u)) +
      (∑ v : Fin n, π v * ∑ y : Fin n, Prev v y * h2 (σ v y)) +
      klStep1 + branchSurplus + ΔΦ - ttConfusion := by
    have hsum_v := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) =>
      congrArg (fun t => π v * t) (hsplit_tt v)
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum_v
    have hrew_log : ∑ v : Fin n, π v * ((∑ y : Fin n, ν1 v y * Real.log (wOutDeg D w y)) +
        ∑ y : Fin n, ∑ x : Fin n, Prev v y * (1 - σ v y) * Prev y x * Real.log (wOutDeg D w x)) =
        ∑ u : Fin n, νbar u * Real.log (wOutDeg D w u) := by
      have hinner : ∀ v : Fin n,
          (∑ y : Fin n, ν1 v y * Real.log (wOutDeg D w y)) +
            (∑ y : Fin n, ∑ x : Fin n, Prev v y * (1 - σ v y) * Prev y x * Real.log (wOutDeg D w x)) =
          ∑ u : Fin n, ν v u * Real.log (wOutDeg D w u) := fun v => by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        have h2 : ∑ x : Fin n, ∑ y : Fin n, Prev v y * (1 - σ v y) * Prev y x * Real.log (wOutDeg D w x) =
            ∑ x : Fin n, ν2 v x * Real.log (wOutDeg D w x) :=
          Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul]
        rw [h2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by dsimp [ν]; ring
      simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [νbar]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hcombine : ∀ v : Fin n,
        (∑ u : Fin n, if ν1 v u = 0 then 0 else -ν1 v u * Real.log (ν1 v u / w u)) +
        (∑ u : Fin n, if ν2 v u = 0 then 0 else -ν2 v u * Real.log (ν2 v u / w u)) =
        ((∑ y : Fin n, ν1 v y * Real.log (wOutDeg D w y)) +
          ∑ y : Fin n, ∑ x : Fin n, Prev v y * (1 - σ v y) * Prev y x * Real.log (wOutDeg D w x)) +
        (∑ y : Fin n, Prev v y * h2 (σ v y)) +
        (∑ y : Fin n, if Prev v y * (1 - σ v y) = 0 then 0 else Prev v y * (1 - σ v y) * Real.log ((1 - σ v y) / p2 v)) +
        (∑ y : Fin n, ∑ x : Fin n, if Prev v y * (1 - σ v y) * Prev y x = 0 then 0
          else Prev v y * (1 - σ v y) * Prev y x * Real.log ((Prev y x * p2 v) / ν2 v x)) +
        (∑ y : Fin n, Prev v y * σ v y * (Φ v - Φ y) +
          ∑ y : Fin n, ∑ x : Fin n, Prev v y * (1 - σ v y) * Prev y x * (Φ y - Φ x)) := fun v => by
      rw [hexp_τ1 v, hexp_τ2 v]
      have h1_split : ∑ y : Fin n, ν1 v y * (Real.log (wOutDeg D w y) + Φ v - Φ y) =
          (∑ y : Fin n, ν1 v y * Real.log (wOutDeg D w y)) + ∑ y : Fin n, Prev v y * σ v y * (Φ v - Φ y) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => by dsimp [ν1]; ring
      have h2_split : ∑ y : Fin n, ∑ x : Fin n, Prev v y * (1 - σ v y) * Prev y x * (Real.log (wOutDeg D w x) + Φ y - Φ x) =
          (∑ y : Fin n, ∑ x : Fin n, Prev v y * (1 - σ v y) * Prev y x * Real.log (wOutDeg D w x)) +
          ∑ y : Fin n, ∑ x : Fin n, Prev v y * (1 - σ v y) * Prev y x * (Φ y - Φ x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
      have hh2 : (∑ y : Fin n, Prev v y * (-(if σ v y = 0 then 0 else σ v y * Real.log (σ v y)))) +
          (∑ y : Fin n, Prev v y * (-(if 1 - σ v y = 0 then 0 else (1 - σ v y) * Real.log (1 - σ v y)))) =
          ∑ y : Fin n, Prev v y * h2 (σ v y) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => by dsimp [h2]; ring
      rw [h1_split, h2_split]; linarith
    have htot := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => congrArg (fun t => π v * t) (hcombine v)
    simp_rw [mul_add, Finset.sum_add_distrib] at htot
    have hrew_log' : (∑ v : Fin n, π v * ∑ y : Fin n, ν1 v y * Real.log (wOutDeg D w y)) +
        (∑ v : Fin n, π v * ∑ y : Fin n, ∑ x : Fin n, Prev v y * (1 - σ v y) * Prev y x * Real.log (wOutDeg D w x)) =
        ∑ u : Fin n, νbar u * Real.log (wOutDeg D w u) := by
      rw [← hrew_log]; simp_rw [mul_add, Finset.sum_add_distrib]
    have hΔΦ_eq : ΔΦ = (∑ v : Fin n, π v * ∑ y : Fin n, Prev v y * σ v y * (Φ v - Φ y)) +
        (∑ v : Fin n, π v * ∑ y : Fin n, ∑ x : Fin n, Prev v y * (1 - σ v y) * Prev y x * (Φ y - Φ x)) := by
      dsimp only [ΔΦ]; simp_rw [mul_add, Finset.sum_add_distrib]
    have htt_eq : ttConfusion =
        ∑ v : Fin n, π v * ((∑ u : Fin n, if ν1 v u = 0 then 0 else -ν1 v u * Real.log (ν1 v u / ν v u)) +
          ∑ u : Fin n, if ν2 v u = 0 then 0 else -ν2 v u * Real.log (ν2 v u / ν v u)) := by
      dsimp only [ttConfusion]; simp_rw [Finset.sum_add_distrib]
    dsimp only [klStep1, branchSurplus] at *
    linarith [hsum_v, htot, hrew_log', hΔΦ_eq, htt_eq]
  -- Step 5: Nonnegativity of `klStep1`, `branchSurplus`, `ttConfusion`!
  have hkl_nn : 0 ≤ klStep1 := by
    refine Finset.sum_nonneg fun v _ => mul_nonneg (hπ_pos v).le ?_
    by_cases hp0 : p2 v = 0
    · have h0 : ∀ y : Fin n, Prev v y * (1 - σ v y) = 0 := fun y =>
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hPrev_nn v z) (by linarith [(hσ v z).2])).mp hp0 y (Finset.mem_univ y)
      exact (Finset.sum_eq_zero fun y _ => by simp [h0 y]).ge
    · have hp_pos : 0 < p2 v := lt_of_le_of_ne (hp2_nn v) (Ne.symm hp0)
      have hpt : ∀ y : Fin n,
          Prev v y * (1 - σ v y) - Prev v y * p2 v ≤
            if Prev v y * (1 - σ v y) = 0 then 0
            else Prev v y * (1 - σ v y) * Real.log ((1 - σ v y) / p2 v) := fun y => by
        by_cases h0 : Prev v y * (1 - σ v y) = 0
        · simp only [h0, ↓reduceIte, zero_sub]
          have : 0 ≤ Prev v y * p2 v := mul_nonneg (hPrev_nn v y) hp_pos.le; linarith
        · have hyp : 0 < Prev v y * (1 - σ v y) := lt_of_le_of_ne
            (mul_nonneg (hPrev_nn v y) (by linarith [(hσ v y).2])) (Ne.symm h0)
          have h1s : 0 < 1 - σ v y := by
            by_contra hle; have hz : 1 - σ v y = 0 := le_antisymm (not_lt.mp hle) (by linarith [(hσ v y).2])
            rw [hz, mul_zero] at hyp; linarith
          simp only [h0, ↓reduceIte]
          have hlog := Real.log_le_sub_one_of_pos (div_pos hp_pos h1s)
          have hinv : Real.log (p2 v / (1 - σ v y)) = -Real.log ((1 - σ v y) / p2 v) := by
            rw [Real.log_div hp_pos.ne' h1s.ne', Real.log_div h1s.ne' hp_pos.ne']; ring
          rw [hinv] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hyp.le
          have hsimp : Prev v y * (1 - σ v y) * (p2 v / (1 - σ v y) - 1) =
              Prev v y * p2 v - Prev v y * (1 - σ v y) := by field_simp [h1s.ne']
          rw [hsimp] at hmul; linarith
      have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hPrev_row v, one_mul] at hsum
      have : ∑ y : Fin n, Prev v y * (1 - σ v y) = p2 v := rfl
      linarith
  have hbr_nn : 0 ≤ branchSurplus := by
    refine Finset.sum_nonneg fun v _ => mul_nonneg (hπ_pos v).le ?_
    by_cases hp0 : p2 v = 0
    · have h0 : ∀ y : Fin n, Prev v y * (1 - σ v y) = 0 := fun y =>
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hPrev_nn v z) (by linarith [(hσ v z).2])).mp hp0 y (Finset.mem_univ y)
      exact (Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => by simp [h0 y]).ge
    · have hp_pos : 0 < p2 v := lt_of_le_of_ne (hp2_nn v) (Ne.symm hp0)
      have hpt : ∀ y x : Fin n,
          Prev v y * (1 - σ v y) * Prev y x - (Prev v y * (1 - σ v y) / p2 v) * ν2 v x ≤
            if Prev v y * (1 - σ v y) * Prev y x = 0 then 0
            else Prev v y * (1 - σ v y) * Prev y x * Real.log ((Prev y x * p2 v) / ν2 v x) := fun y x => by
        by_cases h0 : Prev v y * (1 - σ v y) * Prev y x = 0
        · simp only [h0, ↓reduceIte, zero_sub]
          have : 0 ≤ (Prev v y * (1 - σ v y) / p2 v) * ν2 v x :=
            mul_nonneg (div_nonneg (mul_nonneg (hPrev_nn v y) (by linarith [(hσ v y).2])) hp_pos.le) (hν2_nn v x)
          linarith
        · have ht_pos : 0 < Prev v y * (1 - σ v y) * Prev y x := lt_of_le_of_ne
            (mul_nonneg (mul_nonneg (hPrev_nn v y) (by linarith [(hσ v y).2])) (hPrev_nn y x)) (Ne.symm h0)
          have hPy_pos : 0 < Prev y x := by
            by_contra hle; have hz : Prev y x = 0 := le_antisymm (not_lt.mp hle) (hPrev_nn y x)
            rw [hz, mul_zero] at ht_pos; linarith
          have hν2_pos : 0 < ν2 v x := lt_of_lt_of_le ht_pos
            (Finset.single_le_sum (f := fun z => Prev v z * (1 - σ v z) * Prev z x)
              (fun z _ => mul_nonneg (mul_nonneg (hPrev_nn v z) (by linarith [(hσ v z).2])) (hPrev_nn z x))
              (Finset.mem_univ y))
          simp only [h0, ↓reduceIte]
          have hlog := Real.log_le_sub_one_of_pos (div_pos hν2_pos (mul_pos hPy_pos hp_pos))
          have hinv : Real.log (ν2 v x / (Prev y x * p2 v)) = -Real.log ((Prev y x * p2 v) / ν2 v x) := by
            rw [Real.log_div hν2_pos.ne' (mul_pos hPy_pos hp_pos).ne',
              Real.log_div (mul_pos hPy_pos hp_pos).ne' hν2_pos.ne']; ring
          rw [hinv] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog ht_pos.le
          have hsimp : Prev v y * (1 - σ v y) * Prev y x * (ν2 v x / (Prev y x * p2 v) - 1) =
              (Prev v y * (1 - σ v y) / p2 v) * ν2 v x - Prev v y * (1 - σ v y) * Prev y x := by
            field_simp [hPy_pos.ne', hp_pos.ne']
          rw [hsimp] at hmul; linarith
      have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
        Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt y x
      have hlhs : ∑ y : Fin n, ∑ x : Fin n,
          (Prev v y * (1 - σ v y) * Prev y x - (Prev v y * (1 - σ v y) / p2 v) * ν2 v x) = 0 := by
        simp_rw [Finset.sum_sub_distrib]
        have h1 : ∑ y : Fin n, ∑ x : Fin n, Prev v y * (1 - σ v y) * Prev y x = p2 v :=
          Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, hPrev_row y, mul_one]
        have h2 : ∑ y : Fin n, ∑ x : Fin n, (Prev v y * (1 - σ v y) / p2 v) * ν2 v x = p2 v := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
          have hsum_ν2 : ∑ x : Fin n, ν2 v x = p2 v := by
            dsimp only [ν2]; rw [Finset.sum_comm]; exact h1
          rw [hsum_ν2, div_self hp_pos.ne', one_mul]
        linarith
      linarith
  have htt_nn : 0 ≤ ttConfusion := by
    refine Finset.sum_nonneg fun v _ => mul_nonneg (hπ_pos v).le (Finset.sum_nonneg fun u _ => add_nonneg ?_ ?_)
    · split_ifs with h0
      · exact le_rfl
      · have h1p : 0 < ν1 v u := lt_of_le_of_ne (hν1_nn v u) (Ne.symm h0)
        have hnp : 0 < ν v u := lt_of_lt_of_le h1p (by dsimp [ν]; linarith [hν2_nn v u])
        have hle1 : ν1 v u / ν v u ≤ 1 := (div_le_one hnp).mpr (by dsimp [ν]; linarith [hν2_nn v u])
        have hlog_np := Real.log_nonpos (div_pos h1p hnp).le hle1
        nlinarith
    · split_ifs with h0
      · exact le_rfl
      · have h2p : 0 < ν2 v u := lt_of_le_of_ne (hν2_nn v u) (Ne.symm h0)
        have hnp : 0 < ν v u := lt_of_lt_of_le h2p (by dsimp [ν]; linarith [hν1_nn v u])
        have hle1 : ν2 v u / ν v u ≤ 1 := (div_le_one hnp).mpr (by dsimp [ν]; linarith [hν1_nn v u])
        have hlog_np := Real.log_nonpos (div_pos h2p hnp).le hle1
        nlinarith
  -- Step 6: Exact TT-confusion annihilation when `σ|_{I_D(v) ∩ R_2^-(v)} = 0`!
  have hann : (∀ v y : Fin n, y ∈ D.inNbrs v → y ∈ exactInReach D 2 v → σ v y = 0) → ttConfusion = 0 := by
    intro hσ0
    refine Finset.sum_eq_zero fun v _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => ?_)
    have hdisj : ν1 v u = 0 ∨ ν2 v u = 0 := by
      by_contra hboth; push Not at hboth
      have h1p : 0 < ν1 v u := lt_of_le_of_ne (hν1_nn v u) (Ne.symm hboth.1)
      have h2p : 0 < ν2 v u := lt_of_le_of_ne (hν2_nn v u) (Ne.symm hboth.2)
      have hp1 : 0 < Prev v u := by
        by_contra hle; have hz : Prev v u = 0 := le_antisymm (not_lt.mp hle) (hPrev_nn v u)
        dsimp [ν1] at h1p; rw [hz, zero_mul] at h1p; linarith
      have huI : u ∈ D.inNbrs v := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hf; have hfalse : D.adj u v = false := Bool.eq_false_iff.mpr hf
        dsimp [Prev, P] at hp1; simp [hfalse] at hp1
      obtain ⟨y, hy⟩ : ∃ y : Fin n, 0 < Prev v y * (1 - σ v y) * Prev y u := by
        by_contra hall; push Not at hall
        have hle := Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) => hall y
        linarith
      have hPvy : 0 < Prev v y := by
        by_contra hle; have hz : Prev v y = 0 := le_antisymm (not_lt.mp hle) (hPrev_nn v y)
        rw [hz, zero_mul, zero_mul] at hy; linarith
      have hPyu : 0 < Prev y u := by
        by_contra hle; have hz : Prev y u = 0 := le_antisymm (not_lt.mp hle) (hPrev_nn y u)
        rw [hz, mul_zero] at hy; linarith
      have hadj1 : D.adj y v = true := by
        by_contra hf; have hfalse : D.adj y v = false := Bool.eq_false_iff.mpr hf
        dsimp [Prev, P] at hPvy; simp [hfalse] at hPvy
      have hadj2 : D.adj u y = true := by
        by_contra hf; have hfalse : D.adj u y = false := Bool.eq_false_iff.mpr hf
        dsimp [Prev, P] at hPyu; simp [hfalse] at hPyu
      have huR2 : u ∈ exactInReach D 2 v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hadj2, ⟨v, hadj1, rfl⟩⟩⟩
      have hσu := hσ0 v u huI huR2
      dsimp [ν1] at h1p; rw [hσu, mul_zero] at h1p; linarith
    rcases hdisj with h1 | h2
    · by_cases h2' : ν2 v u = 0
      · simp [h1, h2']
      · have heq : ν v u = ν2 v u := by dsimp [ν]; linarith
        simp [h1, h2', heq]
    · by_cases h1' : ν1 v u = 0
      · simp [h1', h2]
      · have heq : ν v u = ν1 v u := by dsimp [ν]; linarith
        simp [h1', h2, heq]
  exact ⟨hid, ⟨hkl_nn, hbr_nn, htt_nn⟩, hann⟩

/-- **Theorem 5C (`V71` — 6-Line Zero-Calculus `(2 + log 2) δ_w⁺` Acyclic-`I_D` `QFree(3)` Bound):**
    For ANY finite weighted digraph `(D, w)` (`w > 0`) with weighted minimum out-degree `d > 0`,
    positive stationary distribution `π > 0` for the weighted random walk, and `v*` maximizing
    `ψ u = π u / (w u * wOutDeg D w u)`: whenever the induced subdigraph `D[I_D(v*)]` is acyclic
    (allowing arbitrary transitive triangles up to full `TT_r`!):
    1. `(1 + Real.log 2) * d + (wOutDeg D w v* - d) ≤ ∑ u ∈ D.kInBall 2 v*, w u`;
    2. If moreover `¬D.hasDirectedCycleLe 3`, then
       `w v* + (2 + Real.log 2) * d + 2 * (wOutDeg D w v* - d) ≤ ∑ u : Fin n, w u`! -/
theorem acyclic_inNbrs_qfree3_two_add_log2_bound {n : ℕ}
    (D : OrientedDigraph n) (w : Fin n → ℝ) (hw : ∀ u : Fin n, 0 < w u)
    {d : ℝ} (hd_pos : 0 < d) (hdeg : ∀ u : Fin n, d ≤ wOutDeg D w u)
    (π : Fin n → ℝ) (hπ_pos : ∀ u : Fin n, 0 < π u)
    (hstat : ∀ v : Fin n, ∑ x : Fin n, π x * (if D.adj x v = true then w v / wOutDeg D w x else 0) = π v)
    (vstar : Fin n)
    (hvstar_max : ∀ u : Fin n, π u / (w u * wOutDeg D w u) ≤ π vstar / (w vstar * wOutDeg D w vstar))
    (hacyc : ∀ (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
      (∀ i, p i ∈ D.inNbrs vstar) → p (Fin.last t) = p 0 →
      ¬∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true) :
    (1 + Real.log 2) * d + (wOutDeg D w vstar - d) ≤ ∑ u ∈ D.kInBall 2 vstar, w u ∧
    (¬D.hasDirectedCycleLe 3 →
      w vstar + (2 + Real.log 2) * d + 2 * (wOutDeg D w vstar - d) ≤ ∑ u : Fin n, w u) := by
  have hdeg_pos : ∀ u, 0 < wOutDeg D w u := fun u => lt_of_lt_of_le hd_pos (hdeg u)
  let ψ : Fin n → ℝ := fun u => π u / (w u * wOutDeg D w u)
  have hψ_pos : ∀ u, 0 < ψ u := fun u => div_pos (hπ_pos u) (mul_pos (hw u) (hdeg_pos u))
  let q : Fin n → ℝ := fun u => ψ u / ψ vstar
  have hq_pos : ∀ u, 0 < q u := fun u => div_pos (hψ_pos u) (hψ_pos vstar)
  have hq_le1 : ∀ u, q u ≤ 1 := fun u => (div_le_one (hψ_pos vstar)).mpr (hvstar_max u)
  have hq_vstar : q vstar = 1 := div_self (hψ_pos vstar).ne'
  -- Normalized stationarity: `wOutDeg D w y * q y = ∑_{x ∈ D.inNbrs y} w x * q x`!
  have hq_stat : ∀ y : Fin n, wOutDeg D w y * q y = ∑ x ∈ D.inNbrs y, w x * q x := fun y => by
    have hs := hstat y
    have hrew : ∑ x : Fin n, π x * (if D.adj x y = true then w y / wOutDeg D w x else 0) =
        w y * ∑ x ∈ D.inNbrs y, w x * ψ x := by
      rw [Finset.mul_sum]
      change ∑ x : Fin n, _ = ∑ x ∈ Finset.univ.filter (fun x => D.adj x y = true), _
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : D.adj x y = true
      · simp only [h, ↓reduceIte, ψ]; field_simp [(hw x).ne', (hdeg_pos x).ne']
      · simp [h]
    rw [hrew] at hs
    have hmul := congrArg (fun t => t / (w y * ψ vstar)) hs
    have hlhs : w y * (∑ x ∈ D.inNbrs y, w x * ψ x) / (w y * ψ vstar) = ∑ x ∈ D.inNbrs y, w x * q x := by
      rw [mul_div_mul_left _ _ (hw y).ne', Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by dsimp [q]; ring
    have hrhs : π y / (w y * ψ vstar) = wOutDeg D w y * q y := by
      dsimp only [q, ψ]; field_simp [(hw y).ne', (hdeg_pos y).ne', (hψ_pos vstar).ne']
    linarith
  let I := D.inNbrs vstar
  let E2 := D.kInBall 2 vstar \ I
  have hI_sub : I ⊆ D.kInBall 2 vstar := fun y hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 y vstar).mpr ⟨1, le_rfl, by omega, ⟨vstar, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩
  have hB2_split : ∑ u ∈ D.kInBall 2 vstar, w u = (∑ u ∈ I, w u) + (∑ u ∈ E2, w u) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hI_sub]
  let L : ℝ := ∑ u ∈ I, w u
  let s : ℝ := ∑ u ∈ E2, w u
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun u _ => (hw u).le
  let D0 : ℝ := wOutDeg D w vstar
  have hD0_ge : d ≤ D0 := hdeg vstar
  have hL_ge_D0 : D0 ≤ L := by
    have h1 := hq_stat vstar; rw [hq_vstar, mul_one] at h1
    calc D0 = ∑ u ∈ I, w u * q u := h1
      _ ≤ ∑ u ∈ I, w u * 1 := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hq_le1 u) (hw u).le
      _ = L := by simp [L]
  have hcore : (1 + Real.log 2) * d + (D0 - d) ≤ L + s := by
    let γ : ℝ := s / d
    have hγ_nn : 0 ≤ γ := div_nonneg hs_nn hd_pos.le
    by_cases hγ1 : 1 ≤ γ
    · have hs_ge : d ≤ s := (one_le_div hd_pos).mp hγ1
      have hlog2_lt1 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      nlinarith
    · push Not at hγ1
      -- Topological ordering `e : Fin r ≃ I` of the finite acyclic set `I = D.inNbrs vstar`!
      let r := I.card
      obtain ⟨e, he_topo⟩ := m47_acyclic_exists_topo_order D r I rfl hacyc
      let S : ℕ → ℝ := fun k => ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < k), w (e i).1 * q (e i).1
      have hS0 : S 0 = 0 := by simp [S]
      have hSr : S r = D0 := by
        have hall : Finset.univ.filter (fun i : Fin r => i.val < r) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
        dsimp only [S]
        rw [hall, Equiv.sum_comp e (fun x : I => w x.1 * q x.1), Finset.sum_coe_sort I (fun x => w x * q x)]
        have h1 := hq_stat vstar; rw [hq_vstar, mul_one] at h1; exact h1.symm
      have hS_step : ∀ j : Fin r, S (j.val + 1) = S j.val + w (e j).1 * q (e j).1 := fun j => by
        dsimp only [S]
        have hset : Finset.univ.filter (fun i : Fin r => i.val < j.val + 1) =
            insert j (Finset.univ.filter fun i : Fin r => i.val < j.val) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot : j ∉ Finset.univ.filter (fun i : Fin r => i.val < j.val) := by simp
        rw [hset, Finset.sum_insert hnot, add_comm]
      -- Stepwise bound: `q (e j) ≤ min 1 (γ + S j / d)` for every `j : Fin r`!
      have hq_bound : ∀ j : Fin r, q (e j).1 ≤ min 1 (γ + S j.val / d) := fun j => by
        refine le_min (hq_le1 _) ?_
        have hstat_j := hq_stat (e j).1
        have hdeg_j : d ≤ wOutDeg D w (e j).1 := hdeg (e j).1
        have hsplit : ∑ x ∈ D.inNbrs (e j).1, w x * q x =
            (∑ x ∈ D.inNbrs (e j).1 ∩ I, w x * q x) + (∑ x ∈ D.inNbrs (e j).1 \ I, w x * q x) := by
          have hdisj : Disjoint (D.inNbrs (e j).1 ∩ I) (D.inNbrs (e j).1 \ I) :=
            Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          have hunion : (D.inNbrs (e j).1 ∩ I) ∪ (D.inNbrs (e j).1 \ I) = D.inNbrs (e j).1 := by
            ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          rw [← Finset.sum_union hdisj, hunion]
        have hpart1 : ∑ x ∈ D.inNbrs (e j).1 ∩ I, w x * q x ≤ S j.val := by
          have hsub : D.inNbrs (e j).1 ∩ I ⊆ (Finset.univ.filter fun i : Fin r => i.val < j.val).image (fun i => (e i).1) := by
            intro x hx
            obtain ⟨hxO, hxI⟩ := Finset.mem_inter.mp hx
            let i := e.symm ⟨x, hxI⟩
            have hi_lt : i.val < j.val := he_topo i j (by simpa [i] using (Finset.mem_filter.mp hxO).2)
            exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩, by simp [i]⟩
          calc ∑ x ∈ D.inNbrs (e j).1 ∩ I, w x * q x
              ≤ ∑ x ∈ (Finset.univ.filter fun i : Fin r => i.val < j.val).image (fun i => (e i).1), w x * q x :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => mul_nonneg (hw x).le (hq_pos x).le
            _ = S j.val := Finset.sum_image fun i₁ _ i₂ _ heq => e.injective (Subtype.ext heq)
        have hpart2 : ∑ x ∈ D.inNbrs (e j).1 \ I, w x * q x ≤ s := by
          have hsub : D.inNbrs (e j).1 \ I ⊆ E2 := fun x hx => by
            obtain ⟨hxIn, hxnotI⟩ := Finset.mem_sdiff.mp hx
            have hxej : D.adj x (e j).1 = true := (Finset.mem_filter.mp hxIn).2
            have hejv : D.adj (e j).1 vstar = true := (Finset.mem_filter.mp (e j).2).2
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff 2 x vstar).mpr ⟨2, by omega, le_rfl, ⟨(e j).1, hxej, ⟨vstar, hejv, rfl⟩⟩⟩⟩, hxnotI⟩
          calc ∑ x ∈ D.inNbrs (e j).1 \ I, w x * q x
              ≤ ∑ x ∈ D.inNbrs (e j).1 \ I, w x * 1 :=
                  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hq_le1 x) (hw x).le
            _ = ∑ x ∈ D.inNbrs (e j).1 \ I, w x := by simp
            _ ≤ s := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => (hw x).le
        have hmul_le : d * q (e j).1 ≤ S j.val + s := by
          have h1 : d * q (e j).1 ≤ wOutDeg D w (e j).1 * q (e j).1 :=
            mul_le_mul_of_nonneg_right hdeg_j (hq_pos _).le
          linarith
        have hdiv := div_le_div_of_nonneg_right hmul_le hd_pos.le
        rw [mul_div_cancel_left₀ _ hd_pos.ne', add_div] at hdiv
        dsimp only [γ]; linarith
      -- Since `I` is nonempty (`D0 ≥ d > 0`), `r ≥ 1`, so `0 < q (e 0) ≤ γ`, hence `0 < γ`!
      have hr_pos : 0 < r := by
        by_contra h0; have hr0 : r = 0 := by omega
        have hI0 : I = ∅ := Finset.card_eq_zero.mp hr0
        have : L = 0 := by dsimp [L]; rw [hI0, Finset.sum_empty]
        linarith
      have hγ_pos : 0 < γ := by
        have h0 := hq_bound ⟨0, hr_pos⟩
        rw [hS0, zero_div, add_zero] at h0
        exact lt_of_lt_of_le (hq_pos _) (h0.trans (min_le_right _ _))
      -- Piecewise concave `F(t) = if t ≤ 1 - γ then log(γ + t) else t - (1 - γ)` with zero-calculus secant bound!
      let F : ℝ → ℝ := fun t => if t ≤ 1 - γ then Real.log (γ + t) else t - (1 - γ)
      have hF_conc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → F b - F a ≤ (b - a) / min 1 (γ + a) := by
        intro a b ha hab
        by_cases ha1 : a ≤ 1 - γ <;> by_cases hb1 : b ≤ 1 - γ
        · simp only [F, ha1, hb1, ↓reduceIte]
          have hga_pos : 0 < γ + a := by linarith
          have hgb_pos : 0 < γ + b := by linarith
          have hmin : min 1 (γ + a) = γ + a := min_eq_right (by linarith)
          rw [hmin, ← Real.log_div hgb_pos.ne' hga_pos.ne']
          have hlog := Real.log_le_sub_one_of_pos (div_pos hgb_pos hga_pos)
          have hsimp : (γ + b) / (γ + a) - 1 = (b - a) / (γ + a) := by field_simp [hga_pos.ne']; ring
          linarith
        · simp only [F, ha1, hb1, ↓reduceIte]
          have hga_pos : 0 < γ + a := by linarith
          have hmin : min 1 (γ + a) = γ + a := min_eq_right (by linarith)
          rw [hmin]
          -- `F b - F a = (b - (1 - γ)) + (0 - log(γ + a))`!
          have hlog : -Real.log (γ + a) ≤ (1 - γ - a) / (γ + a) := by
            have h := Real.log_le_sub_one_of_pos (div_pos one_pos hga_pos)
            rw [Real.log_div one_ne_zero hga_pos.ne', Real.log_one, zero_sub] at h
            have hsimp : 1 / (γ + a) - 1 = (1 - γ - a) / (γ + a) := by field_simp [hga_pos.ne']; ring
            linarith
          have hge_lin : b - (1 - γ) ≤ (b - (1 - γ)) / (γ + a) := by
            rw [le_div_iff₀ hga_pos]
            have h1 : γ + a ≤ 1 := by linarith
            nlinarith
          have hadd : (b - (1 - γ)) / (γ + a) + (1 - γ - a) / (γ + a) = (b - a) / (γ + a) := by
            rw [← add_div]; congr 1; ring
          linarith
        · exfalso; linarith
        · simp only [F, ha1, hb1, ↓reduceIte]
          have hmin : min 1 (γ + a) = 1 := min_eq_left (by linarith)
          rw [hmin, div_one]; linarith
      -- Telescope `F(S (j + 1) / d) - F(S j / d) ≤ w (e j) / d`!
      have hstep_F : ∀ j : Fin r, F (S (j.val + 1) / d) - F (S j.val / d) ≤ w (e j).1 / d := fun j => by
        have hSj_nn : 0 ≤ S j.val := Finset.sum_nonneg fun i _ => mul_nonneg (hw _).le (hq_pos _).le
        have hdiff : S (j.val + 1) / d - S j.val / d = w (e j).1 * q (e j).1 / d := by
          rw [hS_step j, add_div]; ring
        have hmin_pos : 0 < min 1 (γ + S j.val / d) := lt_min zero_lt_one (by positivity)
        have hle := hF_conc (S j.val / d) (S (j.val + 1) / d) (div_nonneg hSj_nn hd_pos.le)
          (by rw [hS_step j]; exact div_le_div_of_nonneg_right (by linarith [mul_pos (hw (e j).1) (hq_pos (e j).1)]) hd_pos.le)
        rw [hdiff] at hle
        have hq_div : q (e j).1 / min 1 (γ + S j.val / d) ≤ 1 := (div_le_one hmin_pos).mpr (hq_bound j)
        have hmul := mul_le_mul_of_nonneg_left hq_div (div_nonneg (hw (e j).1).le hd_pos.le)
        have hrew : (w (e j).1 / d) * (q (e j).1 / min 1 (γ + S j.val / d)) =
            (w (e j).1 * q (e j).1 / d) / min 1 (γ + S j.val / d) := by ring
        linarith
      have htel : F (S r / d) - F (S 0 / d) ≤ L / d := by
        have htel_eq : ∀ k : ℕ, k ≤ r →
            ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k), (F (S (j.val + 1) / d) - F (S j.val / d)) =
              F (S k / d) - F (S 0 / d) := by
          intro k; induction k with
          | zero => intro _; simp
          | succ k ih =>
              intro hkr
              have hset : Finset.univ.filter (fun j : Fin r => j.val < k + 1) =
                  insert ⟨k, by omega⟩ (Finset.univ.filter fun j : Fin r => j.val < k) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
              have hnot : (⟨k, by omega⟩ : Fin r) ∉ Finset.univ.filter (fun j : Fin r => j.val < k) := by simp
              rw [hset, Finset.sum_insert hnot, ih (by omega)]; ring
        have hall : Finset.univ.filter (fun j : Fin r => j.val < r) = Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact j.isLt
        have hsum_eq := htel_eq r le_rfl; rw [hall] at hsum_eq
        rw [← hsum_eq]
        calc ∑ j : Fin r, (F (S (j.val + 1) / d) - F (S j.val / d))
            ≤ ∑ j : Fin r, w (e j).1 / d := Finset.sum_le_sum fun j _ => hstep_F j
          _ = L / d := by
                rw [← Finset.sum_div, Equiv.sum_comp e (fun x : I => w x.1), Finset.sum_coe_sort I w]
      have hF0 : F (S 0 / d) = Real.log γ := by
        rw [hS0, zero_div]; dsimp only [F]; simp only [show (0 : ℝ) ≤ 1 - γ by linarith, ↓reduceIte, add_zero]
      have hFr : F (S r / d) = D0 / d - (1 - γ) := by
        rw [hSr]; dsimp only [F]
        have hgt : ¬(D0 / d ≤ 1 - γ) := by
          have h1 : 1 ≤ D0 / d := (one_le_div hd_pos).mpr hD0_ge; linarith
        simp only [hgt, ↓reduceIte]
      rw [hF0, hFr] at htel
      -- Minimize `2 γ - log γ ≥ 1 + log 2` via `log(2 γ) ≤ 2 γ - 1`!
      have hopt : 1 + Real.log 2 ≤ 2 * γ - Real.log γ := by
        have h := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hγ_pos)
        rw [Real.log_mul (by norm_num) hγ_pos.ne'] at h
        linarith
      have hdiv_tot : (1 + Real.log 2) + (D0 / d - 1) ≤ (L + s) / d := by
        rw [add_div]; change _ ≤ L / d + γ; linarith
      have hmul := mul_le_mul_of_nonneg_right hdiv_tot hd_pos.le
      rw [div_mul_cancel₀ _ hd_pos.ne'] at hmul
      have hlhs : ((1 + Real.log 2) + (D0 / d - 1)) * d = (1 + Real.log 2) * d + (D0 - d) := by
        field_simp [hd_pos.ne']
      linarith
  refine ⟨hB2_split.symm ▸ hcore, fun hfree => ?_⟩
  have hdisj := (qfree3_weighted_ball_disjointness D hfree vstar).2.2.2 w (fun u => (hw u).le)
  linarith [hB2_split]

/-- Uniform-Time Shannon `(2.1)` predicate on a weighted digraph `(D, w)` at depth `k`:
    there exists `v` such that either `d_w^+(v) = 0` or there is a probability law `ν` supported
    in `D.kInBall k v` with `k * d_w^+(v) ≤ exp(H_1^{(w)}(ν))`. -/
def HasWeightedShannon21 {n : ℕ} (D : OrientedDigraph n) (k : ℕ) (w : Fin n → ℝ) : Prop :=
  ∃ v : Fin n, wOutDeg D w v = 0 ∨
    ∃ ν : Fin n → ℝ, (∀ u : Fin n, 0 ≤ ν u) ∧ (∑ u : Fin n, ν u = 1) ∧
      (∀ u : Fin n, 0 < ν u → u ∈ D.kInBall k v) ∧
      (k : ℝ) * wOutDeg D w v ≤ Real.exp (weightedShannonEntropy w ν)

/-- Weighted `PB(k)` predicate on `(D, w)`: `∃ v, k * d_w^+(v) ≤ |B_k^-(v)|_w`. -/
def HasWeightedPBK {n : ℕ} (D : OrientedDigraph n) (k : ℕ) (w : Fin n → ℝ) : Prop :=
  ∃ v : Fin n, (k : ℝ) * wOutDeg D w v ≤ ∑ u ∈ D.kInBall k v, w u

/-- Weighted Shannon `(2.1)` immediately implies weighted `PB(k)` (Gibbs/Jensen bound)! -/
theorem weightedShannon21_implies_weightedPBK {n k : ℕ} (D : OrientedDigraph n)
    (w : Fin n → ℝ) (hw : ∀ u : Fin n, 0 < w u) (hS : HasWeightedShannon21 D k w) :
    HasWeightedPBK D k w := by
  obtain ⟨v, h0 | ⟨ν, hν_nn, hν_sum, hν_supp, hle⟩⟩ := hS
  · exact ⟨v, by rw [h0, mul_zero]; exact Finset.sum_nonneg fun u _ => (hw u).le⟩
  · refine ⟨v, hle.trans ?_⟩
    let Z : ℝ := ∑ u ∈ D.kInBall k v, w u
    have hZ_pos : 0 < Z := by
      obtain ⟨u0, hu0⟩ : ∃ u0 : Fin n, 0 < ν u0 := by
        by_contra hall; push Not at hall
        have hsum0 : ∑ u, ν u = 0 := Finset.sum_eq_zero fun u _ => le_antisymm (hall u) (hν_nn u)
        linarith
      exact lt_of_lt_of_le (hw u0) (Finset.single_le_sum (fun u _ => (hw u).le) (hν_supp u0 hu0))
    have hpt : ∀ u : Fin n,
        (if ν u = 0 then 0 else -ν u * Real.log (ν u / w u)) - ν u * Real.log Z ≤
          (if u ∈ D.kInBall k v then w u / Z else 0) - ν u := fun u => by
      by_cases hu0 : ν u = 0
      · simp only [hu0, ↓reduceIte, zero_mul, sub_zero]
        split_ifs
        · exact div_nonneg (hw u).le hZ_pos.le
        · exact le_rfl
      · have hpos : 0 < ν u := lt_of_le_of_ne (hν_nn u) (Ne.symm hu0)
        have huB : u ∈ D.kInBall k v := hν_supp u hpos
        simp only [hu0, huB, ↓reduceIte]
        have hlog := Real.log_le_sub_one_of_pos (div_pos (hw u) (mul_pos hpos hZ_pos))
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hrhs : ν u * (w u / (ν u * Z) - 1) = w u / Z - ν u := by field_simp [hpos.ne', hZ_pos.ne']
        rw [hrhs, Real.log_div (hw u).ne' (mul_pos hpos hZ_pos).ne',
          Real.log_mul hpos.ne' hZ_pos.ne'] at hmul
        rw [Real.log_div hpos.ne' (hw u).ne']
        linarith
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hpt u
    have hZ_sum : ∑ u : Fin n, (if u ∈ D.kInBall k v then w u / Z else 0) = 1 := by
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun u => u ∈ D.kInBall k v) = D.kInBall k v := by ext u; simp
      rw [hf, ← Finset.sum_div]; exact div_self hZ_pos.ne'
    have hent_eq : ∑ u : Fin n, (if ν u = 0 then 0 else -ν u * Real.log (ν u / w u)) =
        weightedShannonEntropy w ν := by
      unfold weightedShannonEntropy; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hν_sum, one_mul, hZ_sum, sub_self, hent_eq] at hsum
    calc Real.exp (weightedShannonEntropy w ν) ≤ Real.exp (Real.log Z) := Real.exp_le_exp.mpr (by linarith)
      _ = Z := Real.exp_log hZ_pos

/-- **Theorem 5D(1) (`V71` — Exact Disjoint-Support Entropy Additivity for Shannon & Rényi-2):**
    For any two probability laws `ν₁, ν₂` with disjoint supports (`∀ u, ν₁ u = 0 ∨ ν₂ u = 0`)
    and positive weights `w > 0`:
    1. Setting `A := exp(H_1^{(w)}(ν₁))`, `B := exp(H_1^{(w)}(ν₂))`, and `ν := (A/(A+B)) ν₁ + (B/(A+B)) ν₂`
       yields `exp(H_1^{(w)}(ν)) = A + B` identically!
    2. Setting `A₂ := (weightedRenyi2Sum w ν₁)⁻¹`, `B₂ := (weightedRenyi2Sum w ν₂)⁻¹`, and
       `ν' := (A₂/(A₂+B₂)) ν₁ + (B₂/(A₂+B₂)) ν₂` yields `(weightedRenyi2Sum w ν')⁻¹ = A₂ + B₂` identically! -/
theorem disjoint_support_entropy_additivity {n : ℕ} (w ν₁ ν₂ : Fin n → ℝ)
    (hw : ∀ u : Fin n, 0 < w u)
    (h1_nn : ∀ u, 0 ≤ ν₁ u) (h1_sum : ∑ u, ν₁ u = 1)
    (h2_nn : ∀ u, 0 ≤ ν₂ u) (h2_sum : ∑ u, ν₂ u = 1)
    (hdisj : ∀ u : Fin n, ν₁ u = 0 ∨ ν₂ u = 0) :
    let A := Real.exp (weightedShannonEntropy w ν₁)
    let B := Real.exp (weightedShannonEntropy w ν₂)
    let ν := fun u => (A / (A + B)) * ν₁ u + (B / (A + B)) * ν₂ u
    let A₂ := (weightedRenyi2Sum w ν₁)⁻¹
    let B₂ := (weightedRenyi2Sum w ν₂)⁻¹
    let ν' := fun u => (A₂ / (A₂ + B₂)) * ν₁ u + (B₂ / (A₂ + B₂)) * ν₂ u
    Real.exp (weightedShannonEntropy w ν) = A + B ∧
    (weightedRenyi2Sum w ν')⁻¹ = A₂ + B₂ := by
  intro A B ν A₂ B₂ ν'
  have hA_pos : 0 < A := Real.exp_pos _
  have hB_pos : 0 < B := Real.exp_pos _
  have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
  have hlam1_pos : 0 < A / (A + B) := div_pos hA_pos hAB_pos
  have hlam2_pos : 0 < B / (A + B) := div_pos hB_pos hAB_pos
  constructor
  · have hent : weightedShannonEntropy w ν = Real.log (A + B) := by
      unfold weightedShannonEntropy
      have hpt : ∀ u : Fin n,
          (if ν u = 0 then 0 else ν u * Real.log (ν u / w u)) =
            (A / (A + B)) * (if ν₁ u = 0 then 0 else ν₁ u * Real.log (ν₁ u / w u)) +
            (B / (A + B)) * (if ν₂ u = 0 then 0 else ν₂ u * Real.log (ν₂ u / w u)) +
            (A / (A + B)) * Real.log (A / (A + B)) * ν₁ u +
            (B / (A + B)) * Real.log (B / (A + B)) * ν₂ u := fun u => by
        rcases hdisj u with h1 | h2
        · by_cases h2' : ν₂ u = 0
          · have h0 : ν u = 0 := by dsimp [ν]; rw [h1, h2']; ring
            simp [h0, h1, h2']
          · have h2p : 0 < ν₂ u := lt_of_le_of_ne (h2_nn u) (Ne.symm h2')
            have hν_eq : ν u = (B / (A + B)) * ν₂ u := by dsimp [ν]; rw [h1]; ring
            have hν_pos : 0 < ν u := hν_eq ▸ mul_pos hlam2_pos h2p
            simp only [h1, h2', hν_pos.ne', ↓reduceIte, mul_zero, zero_add]
            rw [hν_eq]
            have hdiv : (B / (A + B)) * ν₂ u / w u = (B / (A + B)) * (ν₂ u / w u) := by ring
            rw [hdiv, Real.log_mul hlam2_pos.ne' (div_pos h2p (hw u)).ne']; ring
        · by_cases h1' : ν₁ u = 0
          · have h0 : ν u = 0 := by dsimp [ν]; rw [h1', h2]; ring
            simp [h0, h1', h2]
          · have h1p : 0 < ν₁ u := lt_of_le_of_ne (h1_nn u) (Ne.symm h1')
            have hν_eq : ν u = (A / (A + B)) * ν₁ u := by dsimp [ν]; rw [h2]; ring
            have hν_pos : 0 < ν u := hν_eq ▸ mul_pos hlam1_pos h1p
            simp only [h1', h2, hν_pos.ne', ↓reduceIte, mul_zero, add_zero]
            rw [hν_eq]
            have hdiv : (A / (A + B)) * ν₁ u / w u = (A / (A + B)) * (ν₁ u / w u) := by ring
            rw [hdiv, Real.log_mul hlam1_pos.ne' (div_pos h1p (hw u)).ne']; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, h1_sum, h2_sum, mul_one]
      have hlogA : Real.log A = weightedShannonEntropy w ν₁ := Real.log_exp _
      have hlogB : Real.log B = weightedShannonEntropy w ν₂ := Real.log_exp _
      rw [Real.log_div hA_pos.ne' hAB_pos.ne', Real.log_div hB_pos.ne' hAB_pos.ne', hlogA, hlogB]
      unfold weightedShannonEntropy
      field_simp [hAB_pos.ne']; ring
    rw [hent, Real.exp_log hAB_pos]
  · -- Rényi-2 exact additivity!
    have hr1_pos : 0 < weightedRenyi2Sum w ν₁ := by
      obtain ⟨u0, hu0⟩ : ∃ u0, 0 < ν₁ u0 := by
        by_contra hall; push Not at hall
        have h0 : ∑ u, ν₁ u = 0 := Finset.sum_eq_zero fun u _ => le_antisymm (hall u) (h1_nn u)
        linarith
      exact lt_of_lt_of_le (div_pos (sq_pos_of_pos hu0) (hw u0))
        (Finset.single_le_sum (fun u _ => div_nonneg (sq_nonneg _) (hw u).le) (Finset.mem_univ u0))
    have hr2_pos : 0 < weightedRenyi2Sum w ν₂ := by
      obtain ⟨u0, hu0⟩ : ∃ u0, 0 < ν₂ u0 := by
        by_contra hall; push Not at hall
        have h0 : ∑ u, ν₂ u = 0 := Finset.sum_eq_zero fun u _ => le_antisymm (hall u) (h2_nn u)
        linarith
      exact lt_of_lt_of_le (div_pos (sq_pos_of_pos hu0) (hw u0))
        (Finset.single_le_sum (fun u _ => div_nonneg (sq_nonneg _) (hw u).le) (Finset.mem_univ u0))
    have hA2_pos : 0 < A₂ := inv_pos.mpr hr1_pos
    have hB2_pos : 0 < B₂ := inv_pos.mpr hr2_pos
    have hAB2_pos : 0 < A₂ + B₂ := add_pos hA2_pos hB2_pos
    have hsum_eq : weightedRenyi2Sum w ν' = (A₂ + B₂)⁻¹ := by
      unfold weightedRenyi2Sum
      have hpt : ∀ u : Fin n, (ν' u) ^ 2 / w u =
          (A₂ / (A₂ + B₂)) ^ 2 * ((ν₁ u) ^ 2 / w u) + (B₂ / (A₂ + B₂)) ^ 2 * ((ν₂ u) ^ 2 / w u) := fun u => by
        rcases hdisj u with h1 | h2
        · dsimp only [ν']; rw [h1]; ring
        · dsimp only [ν']; rw [h2]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      change (A₂ / (A₂ + B₂)) ^ 2 * weightedRenyi2Sum w ν₁ + (B₂ / (A₂ + B₂)) ^ 2 * weightedRenyi2Sum w ν₂ = _
      have h1 : weightedRenyi2Sum w ν₁ = A₂⁻¹ := by dsimp [A₂]; rw [inv_inv]
      have h2 : weightedRenyi2Sum w ν₂ = B₂⁻¹ := by dsimp [B₂]; rw [inv_inv]
      rw [h1, h2]
      field_simp [hA2_pos.ne', hB2_pos.ne', hAB2_pos.ne']
    rw [hsum_eq, inv_inv]

/-- Heterogeneous substitution `D = H[G_0, ..., G_{m-1}]` presented via a surjective block
    projection `proj : Fin n → Fin m` whose inter-block arcs match `H`. -/
def IsHeteroSubstitution {n m : ℕ} (D : OrientedDigraph n) (H : OrientedDigraph m)
    (proj : Fin n → Fin m) : Prop :=
  (∀ a : Fin m, ∃ u : Fin n, proj u = a) ∧
  (∀ u v : Fin n, proj u ≠ proj v → D.adj u v = H.adj (proj u) (proj v))

/-- Induced inner block digraph on a fiber `proj⁻¹(a)`. -/
noncomputable def fiberDigraph {n m : ℕ} (D : OrientedDigraph n) (proj : Fin n → Fin m) (a : Fin m) :
    OrientedDigraph (Finset.univ.filter fun u : Fin n => proj u = a).card where
  adj i j := D.adj ((Finset.univ.filter fun u : Fin n => proj u = a).equivFin.symm i).1
                   ((Finset.univ.filter fun u : Fin n => proj u = a).equivFin.symm j).1
  irrefl _i := D.irrefl _
  antisymm _i _j h := D.antisymm _ _ h

/-- **Theorem 5D(2) (`V71` — 5-Line Heterogeneous Substitution Closure for Uniform-Time Shannon `(2.1)` & All-`k` `PB(k)`):**
    Let `D = H[G_0, ..., G_{m-1}]` (`IsHeteroSubstitution D H proj`) with `H` `QFree(k)` (`k ≥ 1`),
    positive weights `w > 0`, and block weights `W a = ∑_{u : proj u = a} w u`:
    1. If `(H, W)` satisfies `HasWeightedShannon21 H k W` and every inner fiber `G_a` satisfies
       `HasWeightedShannon21 G_a k w_a` (automatic for any DAG since a sink has `wOutDeg = 0`!),
       then `(D, w)` satisfies `HasWeightedShannon21 D k w`!
    2. If `(H, W)` satisfies `HasWeightedPBK H k W` and every inner fiber `G_a` satisfies
       `HasWeightedPBK G_a k w_a`, then `(D, w)` satisfies `HasWeightedPBK D k w`! -/
theorem heterogeneous_substitution_shannon21_and_pbK_closure {n m k : ℕ} (_hk : 1 ≤ k)
    (D : OrientedDigraph n) (H : OrientedDigraph m) (proj : Fin n → Fin m)
    (hsub : IsHeteroSubstitution D H proj) (hHfree : ¬H.hasDirectedCycleLe k)
    (w : Fin n → ℝ) (hw : ∀ u : Fin n, 0 < w u) :
    let fiber (a : Fin m) : Finset (Fin n) := Finset.univ.filter fun u => proj u = a
    let W (a : Fin m) : ℝ := ∑ u ∈ fiber a, w u
    let wF (a : Fin m) : Fin (fiber a).card → ℝ := fun i => w ((fiber a).equivFin.symm i).1
    ((HasWeightedShannon21 H k W ∧ ∀ a : Fin m, HasWeightedShannon21 (fiberDigraph D proj a) k (wF a)) →
      HasWeightedShannon21 D k w) ∧
    ((HasWeightedPBK H k W ∧ ∀ a : Fin m, HasWeightedPBK (fiberDigraph D proj a) k (wF a)) →
      HasWeightedPBK D k w) := by
  intro fiber W wF
  have hW_pos : ∀ a : Fin m, 0 < W a := fun a => by
    obtain ⟨u, hu⟩ := hsub.1 a
    exact Finset.sum_pos (fun x _ => hw x) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  -- Helper 1: Out-degree additivity `wOutDeg D w v = wOutDeg (fiberDigraph a) (wF a) i + wOutDeg H W a`!
  have hout_add : ∀ (a : Fin m) (i : Fin (fiber a).card),
      let v := ((fiber a).equivFin.symm i).1
      wOutDeg D w v = wOutDeg (fiberDigraph D proj a) (wF a) i + wOutDeg H W a := by
    intro a i v
    have hpa : proj v = a := (Finset.mem_filter.mp ((fiber a).equivFin.symm i).2).2
    have hsplit : D.outNbrs v = (D.outNbrs v ∩ fiber a) ∪ (D.outNbrs v \ fiber a) := by
      ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj_f : Disjoint (D.outNbrs v ∩ fiber a) (D.outNbrs v \ fiber a) :=
      Finset.disjoint_left.mpr fun u h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    dsimp only [wOutDeg]
    rw [hsplit, Finset.sum_union hdisj_f]
    congr 1
    · symm
      refine Finset.sum_bij (fun j _ => ((fiber a).equivFin.symm j).1)
        (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
          ((fiber a).equivFin.symm j).2⟩)
        (fun j₁ _ j₂ _ heq => (fiber a).equivFin.symm.injective (Subtype.ext heq))
        (fun u hu => by
          obtain ⟨huO, huF⟩ := Finset.mem_inter.mp hu
          refine ⟨(fiber a).equivFin ⟨u, huF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          dsimp only [fiberDigraph]
          change D.adj ((fiber a).equivFin.symm i).1 ((fiber a).equivFin.symm ((fiber a).equivFin ⟨u, huF⟩)).1 = true
          rw [Equiv.symm_apply_apply]
          exact (Finset.mem_filter.mp huO).2)
        (fun _ _ => rfl)
    · -- `D.outNbrs v \ fiber a = (H.outNbrs a).biUnion fiber`!
      have hbi : D.outNbrs v \ fiber a = (H.outNbrs a).biUnion fiber := by
        ext u
        dsimp only [OrientedDigraph.outNbrs, fiber]
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro ⟨hvu, hne⟩
          exact ⟨proj u, by rw [← hpa, ← hsub.2 v u (by rw [hpa]; exact Ne.symm hne)]; exact hvu, rfl⟩
        · rintro ⟨c, hac, hpu⟩
          have hne : a ≠ c := fun h => by subst h; rw [H.irrefl] at hac; cases hac
          exact ⟨by rw [hsub.2 v u (by rw [hpa, hpu]; exact hne), hpa, hpu]; exact hac, by rw [hpu]; exact Ne.symm hne⟩
      rw [hbi, Finset.sum_biUnion fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun u h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
  -- Helper 2: Walks in `H` lift to walks in `D`, and walks in `fiberDigraph` lift to walks in `D`!
  have hwalk_H : ∀ (t : ℕ) (c a : Fin m), 1 ≤ t → H.hasWalk t c a →
      ∀ u ∈ fiber c, ∀ v ∈ fiber a, D.hasWalk t u v := by
    intro t; induction t with
    | zero => intro _ _ ht; omega
    | succ t ih =>
        intro c a _ ⟨b, hcb, hba⟩ u hu v hv
        have hpc : proj u = c := (Finset.mem_filter.mp hu).2
        have hpa : proj v = a := (Finset.mem_filter.mp hv).2
        have hne : c ≠ b := fun h => by subst h; rw [H.irrefl] at hcb; cases hcb
        cases t with
        | zero =>
            change b = a at hba; subst hba
            exact ⟨v, by rw [hsub.2 u v (by rw [hpc, hpa]; exact hne), hpc, hpa]; exact hcb, rfl⟩
        | succ t =>
            obtain ⟨z, hz⟩ := hsub.1 b
            have hzF : z ∈ fiber b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
            exact ⟨z, by rw [hsub.2 u z (by rw [hpc, hz]; exact hne), hpc, hz]; exact hcb,
              ih b a (by omega) hba z hzF v hv⟩
  have hwalk_F : ∀ (a : Fin m) (t : ℕ) (i j : Fin (fiber a).card),
      (fiberDigraph D proj a).hasWalk t i j →
      D.hasWalk t ((fiber a).equivFin.symm i).1 ((fiber a).equivFin.symm j).1 := by
    intro a t; induction t with
    | zero => intro i j h; change i = j at h; subst h; rfl
    | succ t ih =>
        intro i j ⟨z, hiz, hzj⟩
        exact ⟨((fiber a).equivFin.symm z).1, hiz, ih z j hzj⟩
  have hball_out : ∀ (a : Fin m) (v : Fin n), v ∈ fiber a →
      (H.kInBall k a).biUnion fiber ⊆ D.kInBall k v := fun a v hv u hu => by
    obtain ⟨c, hcB, huF⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨t, ht1, htk, hwH⟩ := (H.cumBall_eq_true_iff k c a).mp (Finset.mem_filter.mp hcB).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff k u v).mpr ⟨t, ht1, htk, hwalk_H t c a ht1 hwH u huF v hv⟩⟩
  have hball_in : ∀ (a : Fin m) (i : Fin (fiber a).card),
      ((fiberDigraph D proj a).kInBall k i).image (fun j => ((fiber a).equivFin.symm j).1) ⊆
        D.kInBall k ((fiber a).equivFin.symm i).1 := fun a i u hu => by
    obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨t, ht1, htk, hwF⟩ := ((fiberDigraph D proj a).cumBall_eq_true_iff k j i).mp (Finset.mem_filter.mp hjB).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff k _ _).mpr ⟨t, ht1, htk, hwalk_F a t j i hwF⟩⟩
  have ha_not_in_ball : ∀ a : Fin m, a ∉ H.kInBall k a := fun a ha => by
    obtain ⟨t, ht1, htk, hw⟩ := (H.cumBall_eq_true_iff k a a).mp (Finset.mem_filter.mp ha).2
    exact hHfree ⟨t, ht1, htk, a, hw⟩
  constructor
  · -- Part (1): Uniform-Time Shannon `(2.1)` closure!
    rintro ⟨⟨a, hHa⟩, hFa⟩
    obtain ⟨i, hFi⟩ := hFa a
    set v := ((fiber a).equivFin.symm i).1
    have hvF : v ∈ fiber a := ((fiber a).equivFin.symm i).2
    have hdeg_v := hout_add a i
    dsimp only at hdeg_v
    -- Helper: lift outer Shannon law `νH` on `H` to `ν_out` on `D` preserving exact entropy!
    have hlift_H : ∀ νH : Fin m → ℝ, (∀ c, 0 ≤ νH c) → (∑ c, νH c = 1) →
        (∀ c, 0 < νH c → c ∈ H.kInBall k a) →
        let νout : Fin n → ℝ := fun u => νH (proj u) * (w u / W (proj u))
        (∀ u, 0 ≤ νout u) ∧ (∑ u, νout u = 1) ∧ (∀ u, 0 < νout u → u ∈ D.kInBall k v) ∧
        (∀ u, 0 < νout u → u ∉ fiber a) ∧
        weightedShannonEntropy w νout = weightedShannonEntropy W νH := by
      intro νH hνH_nn hνH_sum hνH_supp νout
      refine ⟨fun u => mul_nonneg (hνH_nn _) (div_nonneg (hw u).le (hW_pos _).le), ?_, ?_, ?_, ?_⟩
      · rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m))) (g := proj)
          (fun _ _ => Finset.mem_univ _)]
        have hblk : ∀ c : Fin m, ∑ u ∈ Finset.univ.filter (fun u => proj u = c), νout u = νH c := fun c => by
          have hpt : ∀ u ∈ Finset.univ.filter (fun u => proj u = c), νout u = νH c * (w u / W c) := fun u hu => by
            dsimp only [νout]; rw [(Finset.mem_filter.mp hu).2]
          rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, ← Finset.sum_div]
          change νH c * (W c / W c) = νH c
          rw [div_self (hW_pos c).ne', mul_one]
        simp_rw [hblk]; exact hνH_sum
      · intro u hu
        have hHpos : 0 < νH (proj u) := by
          by_contra hle; have h0 : νH (proj u) = 0 := le_antisymm (not_lt.mp hle) (hνH_nn _)
          dsimp [νout] at hu; rw [h0, zero_mul] at hu; linarith
        exact hball_out a v hvF (Finset.mem_biUnion.mpr ⟨proj u, hνH_supp _ hHpos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
      · intro u hu huF
        have hHpos : 0 < νH (proj u) := by
          by_contra hle; have h0 : νH (proj u) = 0 := le_antisymm (not_lt.mp hle) (hνH_nn _)
          dsimp [νout] at hu; rw [h0, zero_mul] at hu; linarith
        have hpa : proj u = a := (Finset.mem_filter.mp huF).2
        exact ha_not_in_ball a (hpa ▸ hνH_supp _ hHpos)
      · unfold weightedShannonEntropy; congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m))) (g := proj)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases h0 : νH c = 0
        · simp only [h0, ↓reduceIte]
          exact Finset.sum_eq_zero fun u hu => by
            have hpu := (Finset.mem_filter.mp hu).2
            have hν0 : νout u = 0 := by dsimp [νout]; rw [hpu, h0, zero_mul]
            simp [hν0]
        · have hcp : 0 < νH c := lt_of_le_of_ne (hνH_nn c) (Ne.symm h0)
          simp only [h0, ↓reduceIte]
          have hpt : ∀ u ∈ fiber c,
              (if νout u = 0 then 0 else νout u * Real.log (νout u / w u)) =
                (w u / W c) * (νH c * Real.log (νH c / W c)) := fun u hu => by
            have hpu : proj u = c := (Finset.mem_filter.mp hu).2
            have hval : νout u = νH c * (w u / W c) := by dsimp [νout]; rw [hpu]
            have hpos : 0 < νout u := hval ▸ mul_pos hcp (div_pos (hw u) (hW_pos c))
            simp only [hpos.ne', ↓reduceIte]
            rw [hval]
            have hdiv : νH c * (w u / W c) / w u = νH c / W c := by field_simp [(hw u).ne', (hW_pos c).ne']
            rw [hdiv]; ring
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← Finset.sum_div]
          change (W c / W c) * (νH c * Real.log (νH c / W c)) = _
          rw [div_self (hW_pos c).ne', one_mul]
    -- Helper: lift inner Shannon law `νF` on `fiber a` to `ν_in` on `D` preserving exact entropy!
    have hlift_F : ∀ νF : Fin (fiber a).card → ℝ, (∀ j, 0 ≤ νF j) → (∑ j, νF j = 1) →
        (∀ j, 0 < νF j → j ∈ (fiberDigraph D proj a).kInBall k i) →
        let νin : Fin n → ℝ := fun u => if h : u ∈ fiber a then νF ((fiber a).equivFin ⟨u, h⟩) else 0
        (∀ u, 0 ≤ νin u) ∧ (∑ u, νin u = 1) ∧ (∀ u, 0 < νin u → u ∈ D.kInBall k v) ∧
        (∀ u, 0 < νin u → u ∈ fiber a) ∧
        weightedShannonEntropy w νin = weightedShannonEntropy (wF a) νF := by
      intro νF hνF_nn hνF_sum hνF_supp νin
      refine ⟨fun u => by dsimp [νin]; split_ifs; exact hνF_nn _; exact le_rfl, ?_, ?_, ?_, ?_⟩
      · have hsum : ∑ u : Fin n, νin u = ∑ u ∈ fiber a, νin u := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hnot => by dsimp [νin]; simp [hnot]
        rw [hsum, ← Finset.sum_coe_sort (fiber a) νin, ← Equiv.sum_comp (fiber a).equivFin.symm]
        have hpt : ∀ j : Fin (fiber a).card, νin ((fiber a).equivFin.symm j).1 = νF j := fun j => by
          dsimp only [νin]; simp only [((fiber a).equivFin.symm j).2, ↓reduceDIte]
          have hsub : (⟨((fiber a).equivFin.symm j).1, ((fiber a).equivFin.symm j).2⟩ : fiber a) =
              (fiber a).equivFin.symm j := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        simp_rw [hpt]; exact hνF_sum
      · intro u hu
        have huF : u ∈ fiber a := by by_contra hnot; dsimp [νin] at hu; simp [hnot] at hu
        dsimp only [νin] at hu; simp only [huF, ↓reduceDIte] at hu
        exact hball_in a i (Finset.mem_image.mpr ⟨(fiber a).equivFin ⟨u, huF⟩, hνF_supp _ hu, by simp⟩)
      · intro u hu; by_contra hnot; dsimp [νin] at hu; simp [hnot] at hu
      · unfold weightedShannonEntropy; congr 1
        have hsum : ∑ u : Fin n, (if νin u = 0 then 0 else νin u * Real.log (νin u / w u)) =
            ∑ u ∈ fiber a, (if νin u = 0 then 0 else νin u * Real.log (νin u / w u)) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hnot => by
            have h0 : νin u = 0 := by dsimp [νin]; simp [hnot]
            simp [h0]
        rw [hsum, ← Finset.sum_coe_sort (fiber a), ← Equiv.sum_comp (fiber a).equivFin.symm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hνeq : νin ((fiber a).equivFin.symm j).1 = νF j := by
          dsimp only [νin]; simp only [((fiber a).equivFin.symm j).2, ↓reduceDIte]
          have hsub : (⟨((fiber a).equivFin.symm j).1, ((fiber a).equivFin.symm j).2⟩ : fiber a) =
              (fiber a).equivFin.symm j := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        simp [hνeq, wF]
    rcases hHa with hHa0 | ⟨νH, hνH_nn, hνH_sum, hνH_supp, hνH_ent⟩
    · rcases hFi with hFi0 | ⟨νF, hνF_nn, hνF_sum, hνF_supp, hνF_ent⟩
      · exact ⟨v, Or.inl (by linarith)⟩
      · obtain ⟨h1, h2, h3, _, h5⟩ := hlift_F νF hνF_nn hνF_sum hνF_supp
        exact ⟨v, Or.inr ⟨_, h1, h2, h3, by rw [h5, hdeg_v, hHa0, add_zero]; exact hνF_ent⟩⟩
    · rcases hFi with hFi0 | ⟨νF, hνF_nn, hνF_sum, hνF_supp, hνF_ent⟩
      · obtain ⟨h1, h2, h3, _, h5⟩ := hlift_H νH hνH_nn hνH_sum hνH_supp
        exact ⟨v, Or.inr ⟨_, h1, h2, h3, by rw [h5, hdeg_v, hFi0, zero_add]; exact hνH_ent⟩⟩
      · obtain ⟨hi1, hi2, hi3, hi4, hi5⟩ := hlift_F νF hνF_nn hνF_sum hνF_supp
        obtain ⟨ho1, ho2, ho3, ho4, ho5⟩ := hlift_H νH hνH_nn hνH_sum hνH_supp
        let νin : Fin n → ℝ := fun u => if h : u ∈ fiber a then νF ((fiber a).equivFin ⟨u, h⟩) else 0
        let νout : Fin n → ℝ := fun u => νH (proj u) * (w u / W (proj u))
        have hdisj : ∀ u : Fin n, νin u = 0 ∨ νout u = 0 := fun u => by
          by_cases h1 : νin u = 0
          · exact Or.inl h1
          · right; by_contra h2
            exact ho4 u (lt_of_le_of_ne (ho1 u) (Ne.symm h2)) (hi4 u (lt_of_le_of_ne (hi1 u) (Ne.symm h1)))
        let A := Real.exp (weightedShannonEntropy w νin)
        let B := Real.exp (weightedShannonEntropy w νout)
        have hA_pos : 0 < A := Real.exp_pos _
        have hB_pos : 0 < B := Real.exp_pos _
        have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
        let ν := fun u => (A / (A + B)) * νin u + (B / (A + B)) * νout u
        have hadd := (disjoint_support_entropy_additivity w νin νout hw hi1 hi2 ho1 ho2 hdisj).1
        refine ⟨v, Or.inr ⟨ν, fun u => add_nonneg (mul_nonneg (div_pos hA_pos hAB_pos).le (hi1 u))
          (mul_nonneg (div_pos hB_pos hAB_pos).le (ho1 u)), ?_, ?_, ?_⟩⟩
        · dsimp only [ν]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          change (A / (A + B)) * (∑ u : Fin n, νin u) + (B / (A + B)) * (∑ u : Fin n, νout u) = 1
          rw [hi2, ho2, mul_one, mul_one, ← add_div, div_self hAB_pos.ne']
        · intro u hu
          by_cases h1 : 0 < νin u
          · exact hi3 u h1
          · have hi0 : νin u = 0 := le_antisymm (not_lt.mp h1) (hi1 u)
            dsimp [ν] at hu; rw [hi0, mul_zero, zero_add] at hu
            have ho_pos : 0 < νout u := by
              by_contra hle; have h0 : νout u = 0 := le_antisymm (not_lt.mp hle) (ho1 u)
              rw [h0, mul_zero] at hu; linarith
            exact ho3 u ho_pos
        · rw [hadd, hi5, ho5, hdeg_v]; linarith
  · -- Part (2): Weighted `PB(k)` closure!
    rintro ⟨⟨a, hHa⟩, hFa⟩
    obtain ⟨i, hFi⟩ := hFa a
    set v := ((fiber a).equivFin.symm i).1
    have hvF : v ∈ fiber a := ((fiber a).equivFin.symm i).2
    have hdeg_v := hout_add a i
    dsimp only at hdeg_v
    let Bin := ((fiberDigraph D proj a).kInBall k i).image (fun j => ((fiber a).equivFin.symm j).1)
    let Bout := (H.kInBall k a).biUnion fiber
    have hdisj : Disjoint Bin Bout := Finset.disjoint_left.mpr fun u hu1 hu2 => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨c, hcB, huc⟩ := Finset.mem_biUnion.mp hu2
      have hpa : proj ((fiber a).equivFin.symm j).1 = a := (Finset.mem_filter.mp ((fiber a).equivFin.symm j).2).2
      have hpc : proj ((fiber a).equivFin.symm j).1 = c := (Finset.mem_filter.mp huc).2
      have hca : c = a := hpc.symm.trans hpa
      exact ha_not_in_ball a (hca ▸ hcB)
    have hsub_B : Bin ∪ Bout ⊆ D.kInBall k v := Finset.union_subset (hball_in a i) (hball_out a v hvF)
    have hsum_in : ∑ u ∈ Bin, w u = ∑ j ∈ (fiberDigraph D proj a).kInBall k i, wF a j :=
      Finset.sum_image fun j₁ _ j₂ _ heq => (fiber a).equivFin.symm.injective (Subtype.ext heq)
    have hsum_out : ∑ u ∈ Bout, w u = ∑ c ∈ H.kInBall k a, W c :=
      Finset.sum_biUnion fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun u h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    refine ⟨v, ?_⟩
    calc (k : ℝ) * wOutDeg D w v
        = (k : ℝ) * wOutDeg (fiberDigraph D proj a) (wF a) i + (k : ℝ) * wOutDeg H W a := by
            rw [hdeg_v]; ring
      _ ≤ (∑ j ∈ (fiberDigraph D proj a).kInBall k i, wF a j) + (∑ c ∈ H.kInBall k a, W c) :=
            add_le_add hFi hHa
      _ = ∑ u ∈ Bin ∪ Bout, w u := by rw [Finset.sum_union hdisj, hsum_in, hsum_out]
      _ ≤ ∑ u ∈ D.kInBall k v, w u := Finset.sum_le_sum_of_subset_of_nonneg hsub_B fun u _ _ => (hw u).le

/-- **Theorem 5D(3) (`V71` — All Weighted `TT-Free`-Outer DAG-Substitutions Obey Shannon `(2.1)` & `LiteralCH3`):**
    If `D = H[G_0, ..., G_{m-1}]` (`IsHeteroSubstitution D H proj`) where `H` is `KShortcutFree H k`
    and `QFree(k)` (`k ≥ 1`, `m > 0`) and EVERY inner fiber `G_a` is acyclic (allowing complete
    transitive tournaments `TT_{r_a}` inside every block!), then for EVERY positive weight `w > 0`:
    1. `HasWeightedShannon21 D k w` AND `HasWeightedPBK D k w` hold!
    2. When `k = 2` and `¬H.hasDirectedCycleLe 3`, `∃ v, 3 * D.outDeg v + 1 ≤ n`! -/
theorem ttFree_outer_dag_substitution_shannon21_and_literalCH3 {n m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k)
    (D : OrientedDigraph n) (H : OrientedDigraph m) (proj : Fin n → Fin m)
    (hsub : IsHeteroSubstitution D H proj) (hHfree : ¬H.hasDirectedCycleLe k)
    (hHsf : KShortcutFree H k)
    (hacyc : ∀ (a : Fin m) (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
      (∀ i, proj (p i) = a) → p (Fin.last t) = p 0 →
      ¬∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true)
    (w : Fin n → ℝ) (hw : ∀ u : Fin n, 0 < w u) :
    HasWeightedShannon21 D k w ∧ HasWeightedPBK D k w ∧
    (k = 2 → ¬H.hasDirectedCycleLe 3 → ∃ v : Fin n, 3 * D.outDeg v + 1 ≤ n) := by
  let fiber (a : Fin m) : Finset (Fin n) := Finset.univ.filter fun u => proj u = a
  let W (a : Fin m) : ℝ := ∑ u ∈ fiber a, w u
  let wF (a : Fin m) : Fin (fiber a).card → ℝ := fun i => w ((fiber a).equivFin.symm i).1
  have hW_pos : ∀ a : Fin m, 0 < W a := fun a => by
    obtain ⟨u, hu⟩ := hsub.1 a
    exact Finset.sum_pos (fun x _ => hw x) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  have hH_sh : HasWeightedShannon21 H k W := by
    obtain ⟨a, h0 | ⟨ν, h1, h2, h3, h4, _⟩⟩ :=
      irregular_weighted_shannon_kShortcutFree hm hk H hHfree hHsf W hW_pos
    · exact ⟨a, Or.inl h0⟩
    · exact ⟨a, Or.inr ⟨ν, h1, h2, h3, h4⟩⟩
  have hF_sh : ∀ a : Fin m, HasWeightedShannon21 (fiberDigraph D proj a) k (wF a) := fun a => by
    obtain ⟨u0, hu0⟩ := hsub.1 a
    have hne : (fiber a).Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩⟩
    obtain ⟨u, huF, hu_sink⟩ := m47_acyclic_exists_sink D (fiber a) hne (fun t ht p hp hcl hadj =>
      hacyc a t ht p (fun r => (Finset.mem_filter.mp (hp r)).2) hcl hadj)
    refine ⟨(fiber a).equivFin ⟨u, huF⟩, Or.inl ?_⟩
    dsimp only [wOutDeg]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hadj : D.adj u ((fiber a).equivFin.symm j).1 = true := by
      have h1 := (Finset.mem_filter.mp hj).2
      dsimp only [fiberDigraph] at h1
      change D.adj ((fiber a).equivFin.symm ((fiber a).equivFin ⟨u, huF⟩)).1 ((fiber a).equivFin.symm j).1 = true at h1
      rwa [Equiv.symm_apply_apply] at h1
    rw [hu_sink _ ((fiber a).equivFin.symm j).2] at hadj; cases hadj
  have hD_sh : HasWeightedShannon21 D k w :=
    (heterogeneous_substitution_shannon21_and_pbK_closure hk D H proj hsub hHfree w hw).1 ⟨hH_sh, hF_sh⟩
  have hD_pb : HasWeightedPBK D k w := weightedShannon21_implies_weightedPBK D w hw hD_sh
  refine ⟨hD_sh, hD_pb, fun hk2 hH3 => ?_⟩
  subst hk2
  -- Verify `¬D.hasDirectedCycleLe 3` (since `H` is `QFree(3)` and every fiber is acyclic)!
  have hD3 : ¬D.hasDirectedCycleLe 3 := by
    rintro ⟨t, ht1, ht3, u0, hw0⟩
    have hfun : ∀ (s : ℕ) (a b : Fin n), D.hasWalk s a b →
        ∃ p : Fin (s + 1) → Fin n, p 0 = a ∧ p (Fin.last s) = b ∧
          ∀ i : Fin s, D.adj (p i.castSucc) (p i.succ) = true := by
      intro s; induction s with
      | zero => intro a b h; change a = b at h; subst h; exact ⟨fun _ => a, rfl, rfl, fun i => i.elim0⟩
      | succ s ihs =>
          intro a b ⟨z, haz, hzb⟩
          obtain ⟨p, hp0, hpl, hpa⟩ := ihs z b hzb
          refine ⟨Fin.cons a p, rfl, by rw [← Fin.succ_last, Fin.cons_succ, hpl], fun i => ?_⟩
          cases i using Fin.cases with
          | zero => simpa [hp0] using haz
          | succ j => exact hpa j
    obtain ⟨p, hp0, hpl, hpa⟩ := hfun t u0 u0 hw0
    by_cases hsame : ∀ i : Fin (t + 1), proj (p i) = proj u0
    · exact hacyc (proj u0) t ht1 p hsame (by rw [hpl, hp0]) hpa
    · -- At least two distinct fibers appear among `{proj(p 0), ..., proj(p t)}`; contracting consecutive
      -- equal fibers gives a closed walk in `H` of length `2 ≤ L ≤ t ≤ 3`, contradicting `¬H.hasDirectedCycleLe 3`!
      interval_cases t
      · have h0 := hpa 0; rw [show (0 : Fin 1).castSucc = 0 from rfl, show (0 : Fin 1).succ = Fin.last 1 from rfl,
          hp0, hpl, D.irrefl] at h0; cases h0
      · have h0 := hpa 0; have h1 := hpa 1
        have hp2 : p (Fin.last 2) = p 0 := hpl.trans hp0.symm
        rw [show (1 : Fin 2).succ = Fin.last 2 from rfl, hp2] at h1
        change D.adj (p 0) (p 1) = true at h0
        change D.adj (p 1) (p 0) = true at h1
        rw [D.antisymm _ _ h0] at h1; cases h1
      · have h0 := hpa 0; have h1 := hpa 1; have h2 := hpa 2
        have hp3 : p (Fin.last 3) = p 0 := hpl.trans hp0.symm
        rw [show (2 : Fin 3).succ = Fin.last 3 from rfl, hp3] at h2
        change D.adj (p 0) (p 1) = true at h0
        change D.adj (p 1) (p 2) = true at h1
        change D.adj (p 2) (p 0) = true at h2
        set a0 := proj (p 0); set a1 := proj (p 1); set a2 := proj (p 2)
        have hnotall : ¬(a0 = a1 ∧ a1 = a2) := fun ⟨e1, e2⟩ => hsame fun i => by
          fin_cases i
          · exact congrArg proj hp0
          · exact e1.symm.trans (congrArg proj hp0)
          · exact e2.symm.trans (e1.symm.trans (congrArg proj hp0))
          · exact (congrArg proj hpl)
        by_cases e01 : a0 = a1
        · have e12 : a1 ≠ a2 := fun h => hnotall ⟨e01, h⟩
          have e20 : a2 ≠ a0 := fun h => e12 (e01.symm.trans h.symm)
          have hH1 : H.adj a1 a2 = true := by rw [← hsub.2 (p 1) (p 2) e12]; exact h1
          have hH2 : H.adj a2 a0 = true := by rw [← hsub.2 (p 2) (p 0) e20]; exact h2
          rw [← e01] at hH1; exact hHfree ⟨2, by omega, by omega, a0, ⟨a2, hH1, ⟨a0, hH2, rfl⟩⟩⟩
        · by_cases e12 : a1 = a2
          · have e20 : a2 ≠ a0 := fun h => e01 (h.symm.trans e12.symm)
            have hH0 : H.adj a0 a1 = true := by rw [← hsub.2 (p 0) (p 1) e01]; exact h0
            have hH2 : H.adj a2 a0 = true := by rw [← hsub.2 (p 2) (p 0) e20]; exact h2
            rw [← e12] at hH2; exact hHfree ⟨2, by omega, by omega, a0, ⟨a1, hH0, ⟨a0, hH2, rfl⟩⟩⟩
          · by_cases e20 : a2 = a0
            · have hH0 : H.adj a0 a1 = true := by rw [← hsub.2 (p 0) (p 1) e01]; exact h0
              have hH1 : H.adj a1 a2 = true := by rw [← hsub.2 (p 1) (p 2) e12]; exact h1
              rw [e20] at hH1; exact hHfree ⟨2, by omega, by omega, a0, ⟨a1, hH0, ⟨a0, hH1, rfl⟩⟩⟩
            · have hH0 : H.adj a0 a1 = true := by rw [← hsub.2 (p 0) (p 1) e01]; exact h0
              have hH1 : H.adj a1 a2 = true := by rw [← hsub.2 (p 1) (p 2) e12]; exact h1
              have hH2 : H.adj a2 a0 = true := by rw [← hsub.2 (p 2) (p 0) e20]; exact h2
              exact hH3 ⟨3, by omega, by omega, a0, ⟨a1, hH0, ⟨a2, hH1, ⟨a0, hH2, rfl⟩⟩⟩⟩
  -- Apply unweighted `HasWeightedPBK D 2 (fun _ => 1)` via the exact same construction!
  have h1_pb : HasWeightedPBK D 2 (fun _ => (1 : ℝ)) := by
    let W1 (a : Fin m) : ℝ := ∑ _u ∈ fiber a, (1 : ℝ)
    have hW1_pos : ∀ a : Fin m, 0 < W1 a := fun a => by
      obtain ⟨u, hu⟩ := hsub.1 a
      exact Finset.sum_pos (fun _ _ => zero_lt_one) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    have hH1_sh : HasWeightedShannon21 H 2 W1 := by
      obtain ⟨a, h0 | ⟨ν, h1, h2, h3, h4, _⟩⟩ :=
        irregular_weighted_shannon_kShortcutFree hm (by omega : 1 ≤ 2) H hHfree hHsf W1 hW1_pos
      · exact ⟨a, Or.inl h0⟩
      · exact ⟨a, Or.inr ⟨ν, h1, h2, h3, h4⟩⟩
    have hF1_sh : ∀ a : Fin m, HasWeightedShannon21 (fiberDigraph D proj a) 2 (fun _ => (1 : ℝ)) := fun a => by
      obtain ⟨u0, hu0⟩ := hsub.1 a
      have hne : (fiber a).Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩⟩
      obtain ⟨u, huF, hu_sink⟩ := m47_acyclic_exists_sink D (fiber a) hne (fun t ht p hp hcl hadj =>
        hacyc a t ht p (fun r => (Finset.mem_filter.mp (hp r)).2) hcl hadj)
      refine ⟨(fiber a).equivFin ⟨u, huF⟩, Or.inl ?_⟩
      dsimp only [wOutDeg]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hadj : D.adj u ((fiber a).equivFin.symm j).1 = true := by
        have h1 := (Finset.mem_filter.mp hj).2
        dsimp only [fiberDigraph] at h1
        change D.adj ((fiber a).equivFin.symm ((fiber a).equivFin ⟨u, huF⟩)).1 ((fiber a).equivFin.symm j).1 = true at h1
        rwa [Equiv.symm_apply_apply] at h1
      rw [hu_sink _ ((fiber a).equivFin.symm j).2] at hadj; cases hadj
    exact weightedShannon21_implies_weightedPBK D (fun _ => 1) (fun _ => zero_lt_one)
      ((heterogeneous_substitution_shannon21_and_pbK_closure (by omega) D H proj hsub hHfree
        (fun _ => 1) (fun _ => zero_lt_one)).1 ⟨hH1_sh, hF1_sh⟩)
  obtain ⟨v, hv⟩ := h1_pb
  have hpb_nat : 2 * D.outDeg v ≤ (D.kInBall 2 v).card := by
    dsimp only [wOutDeg] at hv
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hv
    exact_mod_cast hv
  exact ⟨v, qfree3_pb2_implies_literalCH3.1 D hD3 v hpb_nat⟩

/-! ==========================================================================
    §5.29D.3. Frontier II Live Gate 7 — Prime Non-`TT-Free` `QFree(3)` `PB(2)`
              Reduction to Unrestricted `LiteralCH3`
    ========================================================================== -/

/-- A subset `M ⊆ Fin n` is a proper nontrivial module of `D` if `2 ≤ |M| < n` and every
    vertex outside `M` has uniform out- and in-adjacency to all vertices of `M`. -/
def IsProperNontrivialModule {n : ℕ} (D : OrientedDigraph n) (M : Finset (Fin n)) : Prop :=
  2 ≤ M.card ∧ M.card < n ∧
  ∀ x : Fin n, x ∉ M → ∀ u ∈ M, ∀ v ∈ M, D.adj x u = D.adj x v ∧ D.adj u x = D.adj v x

/-- A finite oriented digraph is **prime** (modularly indecomposable) if it admits no
    proper nontrivial module `M` (`2 ≤ |M| < n`). -/
def IsPrimeOrientedDigraph {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ M : Finset (Fin n), ¬IsProperNontrivialModule D M

/-- **Frontier II Live Gate 7 Predicate (`PrimeNonTTFreeQFree3PB2Holds`):**
    Every finite nonempty **prime**, **non-`TT-free`**, `QFree(3)` digraph `D` with arbitrary
    positive vertex weights `w > 0` satisfies weighted `PB(2)` (`∃ v, 2 d_w^+(v) ≤ |B_2^-(v)|_w`).
    *(Both `TT-free` `QFree(3)` and modularly decomposable `QFree(3)` are already 100% closed!)* -/
def PrimeNonTTFreeQFree3PB2Holds : Prop :=
  ∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n),
    ¬D.hasDirectedCycleLe 3 → IsPrimeOrientedDigraph D → ¬IsTTFree D →
    ∀ (w : Fin n → ℝ), (∀ u : Fin n, 0 < w u) → HasWeightedPBK D 2 w

/-- **Frontier II Live Gate 7 Bridge (`PrimeNonTTFreeQFree3PB2Holds → LiteralCH3`):**
    If every prime non-`TT-free` weighted `QFree(3)` digraph satisfies weighted `PB(2)`,
    then EVERY weighted `QFree(3)` digraph satisfies weighted `PB(2)` and **unrestricted
    `LiteralCH3` holds**! -/
theorem primeNonTTFree_qfree3_pb2_implies_literalCH3
    (hPrime : PrimeNonTTFreeQFree3PB2Holds) : LiteralCH3 := by
  have hall : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∀ (w : Fin n → ℝ), (∀ u : Fin n, 0 < w u) → HasWeightedPBK D 2 w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro hn D hfree w hw
        by_cases hTT : IsTTFree D
        · -- `TT-free` = `KShortcutFree D 2`, closed by Module 41's `irregular_weighted_shannon_kShortcutFree`!
          have hsf : KShortcutFree D 2 := by
            intro v s t hs1 hst ht2
            have hs : s = 1 := by omega
            have ht : t = 2 := by omega
            subst hs; subst ht
            refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
            have h1 := (Finset.mem_filter.mp hu1).2
            have h2 := (Finset.mem_filter.mp hu2).2
            obtain ⟨z1, huz1, hz1⟩ := h1; change z1 = v at hz1; rw [hz1] at huz1
            obtain ⟨y, huy, z2, hyz2, hz2⟩ := h2; change z2 = v at hz2; rw [hz2] at hyz2
            have hno := hTT u y v huy hyz2
            rw [hno] at huz1; cases huz1
          have hfree2 : ¬D.hasDirectedCycleLe 2 := fun ⟨t, ht1, ht2, u, hw⟩ =>
            hfree ⟨t, ht1, by omega, u, hw⟩
          obtain ⟨v, h0 | ⟨ν, h1, h2, h3, h4, _⟩⟩ :=
            irregular_weighted_shannon_kShortcutFree hn (by omega : 1 ≤ 2) D hfree2 hsf w hw
          · exact ⟨v, by dsimp only [wOutDeg]; rw [h0, mul_zero]; exact Finset.sum_nonneg fun u _ => (hw u).le⟩
          · exact weightedShannon21_implies_weightedPBK D w hw ⟨v, Or.inr ⟨ν, h1, h2, h3, h4⟩⟩
        · by_cases hP : IsPrimeOrientedDigraph D
          · exact hPrime n hn D hfree hP hTT w hw
          · -- `D` has a proper nontrivial module `M` (`2 ≤ |M| < n`): contract `M` to a single vertex!
            unfold IsPrimeOrientedDigraph at hP; push Not at hP
            obtain ⟨M, hM2, hMn, hMod⟩ := hP
            obtain ⟨u0, hu0⟩ : M.Nonempty := Finset.card_pos.mp (by omega)
            let Rest := Finset.univ \ M
            let Reps := insert u0 Rest
            have hu0_not_Rest : u0 ∉ Rest := fun h => (Finset.mem_sdiff.mp h).2 hu0
            have hReps_card : Reps.card = n - M.card + 1 := by
              rw [Finset.card_insert_of_notMem hu0_not_Rest, Finset.card_sdiff_of_subset (Finset.subset_univ M),
                Finset.card_univ, Fintype.card_fin]
            have hm_pos : 0 < Reps.card := by omega
            have hm_lt : Reps.card < n := by omega
            let eR : Fin Reps.card ≃ Reps := Reps.equivFin.symm
            -- Quotient `H` is literally the induced subdigraph on `Reps`!
            let H : OrientedDigraph Reps.card :=
              { adj := fun a b => D.adj (eR a).1 (eR b).1
                irrefl := fun a => D.irrefl _
                antisymm := fun a b h => D.antisymm _ _ h }
            let proj : Fin n → Fin Reps.card := fun u =>
              if h : u ∈ M then eR.symm ⟨u0, Finset.mem_insert_self u0 Rest⟩
              else eR.symm ⟨u, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)⟩
            have hsub : IsHeteroSubstitution D H proj := by
              refine ⟨fun a => ?_, fun u v hne => ?_⟩
              · refine ⟨(eR a).1, ?_⟩
                dsimp only [proj]
                by_cases hM : (eR a).1 ∈ M
                · simp only [hM, ↓reduceDIte]
                  have heq : (eR a).1 = u0 := by
                    rcases Finset.mem_insert.mp (eR a).2 with h1 | h2
                    · exact h1
                    · exact absurd hM (Finset.mem_sdiff.mp h2).2
                  have hsub : (⟨u0, Finset.mem_insert_self u0 Rest⟩ : Reps) = eR a := Subtype.ext heq.symm
                  rw [hsub, Equiv.symm_apply_apply]
                · simp only [hM, ↓reduceDIte]
                  exact eR.symm_apply_eq.mpr (Subtype.ext rfl)
              · dsimp only [H, proj]
                by_cases huM : u ∈ M <;> by_cases hvM : v ∈ M
                · exfalso; apply hne; dsimp [proj]; simp [huM, hvM]
                · simp only [huM, hvM, ↓reduceDIte, Equiv.apply_symm_apply]
                  exact (hMod v hvM u huM u0 hu0).2
                · simp only [huM, hvM, ↓reduceDIte, Equiv.apply_symm_apply]
                  exact (hMod u huM v hvM u0 hu0).1
                · simp only [huM, hvM, ↓reduceDIte, Equiv.apply_symm_apply]
            -- Both `H` and every fiber `fiberDigraph D proj a` are `QFree(3)` and strictly smaller than `n`!
            have hHfree3 : ¬H.hasDirectedCycleLe 3 := by
              rintro ⟨t, ht1, ht3, a0, hwH⟩
              have hlift : ∀ (s : ℕ) (a b : Fin Reps.card), H.hasWalk s a b → D.hasWalk s (eR a).1 (eR b).1 := by
                intro s; induction s with
                | zero => intro a b h; change a = b at h; subst h; rfl
                | succ s ihs => intro a b ⟨c, hac, hcb⟩; exact ⟨(eR c).1, hac, ihs c b hcb⟩
              exact hfree ⟨t, ht1, ht3, (eR a0).1, hlift t a0 a0 hwH⟩
            have hHfree2 : ¬H.hasDirectedCycleLe 2 := fun ⟨t, ht1, ht2, a0, hwH⟩ =>
              hHfree3 ⟨t, ht1, by omega, a0, hwH⟩
            let fiber (a : Fin Reps.card) : Finset (Fin n) := Finset.univ.filter fun u => proj u = a
            let W (a : Fin Reps.card) : ℝ := ∑ u ∈ fiber a, w u
            let wF (a : Fin Reps.card) : Fin (fiber a).card → ℝ := fun j => w ((fiber a).equivFin.symm j).1
            have hW_pos : ∀ a : Fin Reps.card, 0 < W a := fun a => by
              obtain ⟨u, hu⟩ := hsub.1 a
              exact Finset.sum_pos (fun x _ => hw x) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
            have hH_pb : HasWeightedPBK H 2 W := ih Reps.card hm_lt hm_pos H hHfree3 W hW_pos
            have hF_pb : ∀ a : Fin Reps.card, HasWeightedPBK (fiberDigraph D proj a) 2 (wF a) := fun a => by
              have hF_pos : 0 < (fiber a).card := by
                obtain ⟨u, hu⟩ := hsub.1 a
                exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
              have hF_lt : (fiber a).card < n := by
                -- Since `Reps.card ≥ 2`, some `b ≠ a` has a vertex outside `fiber a`!
                have hReps2 : 2 ≤ Reps.card := by omega
                obtain ⟨b, hba⟩ : ∃ b : Fin Reps.card, b ≠ a := by
                  by_cases h0 : a.val = 0
                  · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
                  · exact ⟨⟨0, hm_pos⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
                obtain ⟨z, hz⟩ := hsub.1 b
                have hz_not : z ∉ fiber a := fun h => hba (hz.symm.trans (Finset.mem_filter.mp h).2)
                have hssub : fiber a ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.subset_univ _, fun heq => hz_not (heq ▸ Finset.mem_univ z)⟩
                simpa using Finset.card_lt_card hssub
              have hF_free3 : ¬(fiberDigraph D proj a).hasDirectedCycleLe 3 := by
                rintro ⟨t, ht1, ht3, j0, hwF⟩
                have hlift : ∀ (s : ℕ) (i j : Fin (fiber a).card),
                    (fiberDigraph D proj a).hasWalk s i j →
                    D.hasWalk s ((fiber a).equivFin.symm i).1 ((fiber a).equivFin.symm j).1 := by
                  intro s; induction s with
                  | zero => intro i j h; change i = j at h; subst h; rfl
                  | succ s ihs => intro i j ⟨z, hiz, hzj⟩; exact ⟨((fiber a).equivFin.symm z).1, hiz, ihs z j hzj⟩
                exact hfree ⟨t, ht1, ht3, ((fiber a).equivFin.symm j0).1, hlift t j0 j0 hwF⟩
              exact ih (fiber a).card hF_lt hF_pos (fiberDigraph D proj a) hF_free3 (wF a) (fun j => hw _)
            exact (heterogeneous_substitution_shannon21_and_pbK_closure (by omega : 1 ≤ 2)
              D H proj hsub hHfree2 w hw).2 ⟨hH_pb, hF_pb⟩
  refine qfree3_pb2_implies_literalCH3.2 fun n hn D hfree => ?_
  obtain ⟨v, hv⟩ := hall n hn D hfree (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
  refine ⟨v, ?_⟩
  dsimp only [wOutDeg] at hv
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hv
  exact_mod_cast hv

end DATG.Capstone
