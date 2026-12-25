/-
  LeanCH/DATG/StrongConnThresholdAndFourRegAllQ.lean
  Stage `§5.29` Modular Leaf Module #3 (Module 46) — All-`d` Bidirectional Minimal-Atom
  Strong-Connectivity Threshold (`V70` Thms 2A–2D), Unconditional All-`n`, All-`k`
  Strongly Connected `δ⁺, δ⁻ ≥ 3` Integral Packing / `PB(k)` / `CH(q)` (`V70` Thm 3A),
  UNCONDITIONAL ALL-`n`, ALL-`q` DOUBLY 4-REGULAR `CH(q)` (`∀ q ≥ 2`!) & General-`d`
  Narrow-Window Reduction (`V70` Thms 3B–3C), Exact Jacobi–Resolvent Determinantal
  Characterization of `κ⁻(v)` over Arbitrary Fields incl. `𝔽_2` (`V70` Thm 1), AND
  Bilateral Half-Girth Operator `Ω_q(D)` Proved Theorems (`V68` Thms 1–5, headlined
  by the CROWN JEWEL unconditional all-`n` closure of Unrestricted Non-Eulerian
  `(SYM-CH4)` & `CH(4)` for `δ⁺(D) = 5`!):

  - **Part 1 — Bidirectional Minimal-Atom Strong-Connectivity Threshold (`V70` Thms 2A–2D):**
    `IsStronglyConnectedK`, `minFwdAtom`, `minRevAtom`,
    `hamidoune_bidirectional_complementarity`, `marked_arc_submodularity_dichotomy`,
    `punctured_atom_sharp_floor`, `strongConn_ge_d_sub_two_exists_revHamidouneConn_ge_d`.
  - **Part 2 — Strongly Connected `δ⁺, δ⁻ ≥ 3` All-`k` Packing & UNCONDITIONAL ALL-`q`
      Doubly 4-Regular `CH(q)` (`V70` Thms 3A–3C):**
    `stronglyConnected_minDeg3_allK_integral_packing_pbK_and_chQ`,
    `fourRegular_allQ_CH_unconditional`, `dRegular_strongConn_window_reduction`.
  - **Part 3 — Exact Jacobi–Resolvent Determinantal Characterization of `κ⁻(v)` over
      Arbitrary Fields incl. `𝔽_2` (`V70` Thm 1):**
    `genericJacobiArcMat`, `generic_submatrix_det_ne_zero_iff_matching`,
    `jacobi_complementary_minor_det_ne_zero_iff`,
    `jacobi_resolvent_kappa_minus_characterization`.
  - **Part 4 — Bilateral Half-Girth Operator `Ω_q(D)` Proved Theorems & Crown Jewel
      Unrestricted Non-Eulerian `δ⁺ = 5` `CH(4)` (`V68` Thms 1–5):**
    `bhgMat`, `bhg_support_disjoint_and_rev_invariance`,
    `bhg_even_cauchy_schwarz_bridge`, `bhg_reduce_to_sc_outRegular`,
    `bhg_qfree4_self_bootstrapping_floor`, `bhg_unconditional_multi_class_closures`,
    `sc_fiveOutRegular_qfree4_hubBoosted_rayleigh`,
    `unrestricted_nonEulerian_CH4_delta_eq_5`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.MengerCycleFlowerAndRegularPB

open scoped BigOperators Matrix Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    Part 1 — All-`d` Bidirectional Minimal-Atom Strong-Connectivity Threshold
             (`V70` Thms 2A–2D)
    ========================================================================== -/

/-- `k`-strong connectivity (`κ_strong(D) ≥ k`):
    for EVERY vertex cut `S` of size `< k` and EVERY nonempty subset `U ⊆ V \ S` with
    nonempty complement `W := V \ (U ∪ S)`, at least one arc leaves `U` into `W`. -/
def IsStronglyConnectedK {n : ℕ} (D : OrientedDigraph n) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card < k →
    ∀ U : Finset (Fin n), U.Nonempty → Disjoint U S → (Finset.univ \ (U ∪ S)).Nonempty →
      ∃ u ∈ U, ∃ w ∈ Finset.univ \ (U ∪ S), D.adj u w = true

private lemma cumBall_mp {n r : ℕ} {D : OrientedDigraph n} {u v : Fin n}
    (h : D.cumBall r u v = true) : ∃ m : ℕ, 1 ≤ m ∧ m ≤ r ∧ D.hasWalk m u v :=
  (D.cumBall_eq_true_iff r u v).mp h

private lemma cumBall_mpr {n r : ℕ} {D : OrientedDigraph n} {u v : Fin n}
    (h : ∃ m : ℕ, 1 ≤ m ∧ m ≤ r ∧ D.hasWalk m u v) : D.cumBall r u v = true :=
  (D.cumBall_eq_true_iff r u v).mpr h

private lemma isStronglyConnectedK_rev {n k : ℕ} {D : OrientedDigraph n}
    (h : IsStronglyConnectedK D k) : IsStronglyConnectedK D.rev k := by
  intro S hS U hU hdisj hW
  let W := Finset.univ \ (U ∪ S)
  have hW_disj : Disjoint W S := Finset.disjoint_left.mpr fun x hxW hxS =>
    (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_right _ hxS)
  have hcomp : Finset.univ \ (W ∪ S) = U := by
    ext x; simp only [W, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]
    have hdisj_x : ¬(x ∈ U ∧ x ∈ S) := fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hdisj h1 h2
    tauto
  obtain ⟨w, hwW, u, huU, hwu⟩ := h S hS W hW hW_disj (hcomp.symm ▸ hU)
  exact ⟨u, hcomp ▸ huU, w, hwW, hwu⟩

private lemma isStronglyConnectedK_one_of_walk {n : ℕ} {D : OrientedDigraph n}
    (hsc : ∀ u v : Fin n, ∃ k, D.hasWalk k u v) : IsStronglyConnectedK D 1 := by
  intro S hS U hU _ hW
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hS0
  obtain ⟨u0, hu0⟩ := hU
  obtain ⟨w0, hw0⟩ := hW
  obtain ⟨k, hwalk⟩ := hsc u0 w0
  have hcross : ∀ (t : ℕ) (a b : Fin n), D.hasWalk t a b → a ∈ U → b ∉ U →
      ∃ u ∈ U, ∃ w ∉ U, D.adj u w = true := fun t => by
    induction t with
    | zero => intro a b h ha hb; change a = b at h; subst h; exact absurd ha hb
    | succ t ih =>
        intro a b ⟨z, haz, hzb⟩ ha hb
        by_cases hz : z ∈ U
        · exact ih z b hzb hz hb
        · exact ⟨a, ha, z, hz, haz⟩
  have hw0_notU : w0 ∉ U := fun h => (Finset.mem_sdiff.mp hw0).2 (Finset.mem_union_left _ h)
  obtain ⟨u, hu, w, hw, huw⟩ := hcross k u0 w0 hwalk hu0 hw0_notU
  exact ⟨u, hu, w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using hw⟩, huw⟩

private lemma rev_outBdry {n : ℕ} (D : OrientedDigraph n) (R : Finset (Fin n)) :
    outBdry D.rev R = revBdry D R := rfl

private lemma rev_fwdHamidouneConn {n : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    fwdHamidouneConn D.rev v = revHamidouneConn D v := rfl

private lemma rev_revHamidouneConn {n : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    revHamidouneConn D.rev v = fwdHamidouneConn D v := rfl

private lemma fwdHamidouneConn_le' {n : ℕ} (D : OrientedDigraph n) (v : Fin n)
    (X : Finset (Fin n)) (hv : v ∈ X) (hdisj : Disjoint X (D.inNbrs v)) :
    fwdHamidouneConn D v ≤ (outBdry D X).card := by
  classical
  unfold fwdHamidouneConn
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hdisj⟩))

private lemma revHamidouneConn_le' {n : ℕ} (D : OrientedDigraph n) (v : Fin n)
    (R : Finset (Fin n)) (hv : v ∈ R) (hdisj : Disjoint R (D.outNbrs v)) :
    revHamidouneConn D v ≤ (revBdry D R).card := by
  classical
  unfold revHamidouneConn
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hdisj⟩))

private lemma mem_outBdry_iff {n : ℕ} {D : OrientedDigraph n} {A : Finset (Fin n)} {w : Fin n} :
    w ∈ outBdry D A ↔ (∃ a ∈ A, D.adj a w = true) ∧ w ∉ A := by
  simp only [outBdry, Finset.mem_sdiff, Finset.mem_biUnion, OrientedDigraph.outNbrs,
    Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_revBdry_iff {n : ℕ} {D : OrientedDigraph n} {A : Finset (Fin n)} {w : Fin n} :
    w ∈ revBdry D A ↔ (∃ a ∈ A, D.adj w a = true) ∧ w ∉ A := by
  simp only [revBdry, Finset.mem_sdiff, Finset.mem_biUnion, OrientedDigraph.inNbrs,
    Finset.mem_filter, Finset.mem_univ, true_and]

private lemma outBdry_submodular_pointwise {n : ℕ} (D : OrientedDigraph n) (X Y : Finset (Fin n)) (w : Fin n) :
    (if w ∈ outBdry D (X ∪ Y) then (1 : ℕ) else 0) + (if w ∈ outBdry D (X ∩ Y) then 1 else 0) ≤
    (if w ∈ outBdry D X then 1 else 0) + (if w ∈ outBdry D Y then 1 else 0) := by
  by_cases hwX : w ∈ X <;> by_cases hwY : w ∈ Y
  · have h1 : w ∉ outBdry D (X ∪ Y) := fun h => (mem_outBdry_iff.mp h).2 (Finset.mem_union_left _ hwX)
    have h2 : w ∉ outBdry D (X ∩ Y) := fun h => (mem_outBdry_iff.mp h).2 (Finset.mem_inter.mpr ⟨hwX, hwY⟩)
    simp [h1, h2]
  · have h1 : w ∉ outBdry D (X ∪ Y) := fun h => (mem_outBdry_iff.mp h).2 (Finset.mem_union_left _ hwX)
    by_cases h2 : w ∈ outBdry D (X ∩ Y)
    · obtain ⟨⟨a, ha, haw⟩, _⟩ := mem_outBdry_iff.mp h2
      have hY : w ∈ outBdry D Y := mem_outBdry_iff.mpr ⟨⟨a, (Finset.mem_inter.mp ha).2, haw⟩, hwY⟩
      simp [h1, h2, hY]
    · simp [h1, h2]
  · have h1 : w ∉ outBdry D (X ∪ Y) := fun h => (mem_outBdry_iff.mp h).2 (Finset.mem_union_right _ hwY)
    by_cases h2 : w ∈ outBdry D (X ∩ Y)
    · obtain ⟨⟨a, ha, haw⟩, _⟩ := mem_outBdry_iff.mp h2
      have hX : w ∈ outBdry D X := mem_outBdry_iff.mpr ⟨⟨a, (Finset.mem_inter.mp ha).1, haw⟩, hwX⟩
      simp [h1, h2, hX]
    · simp [h1, h2]
  · by_cases h2 : w ∈ outBdry D (X ∩ Y)
    · obtain ⟨⟨a, ha, haw⟩, _⟩ := mem_outBdry_iff.mp h2
      have hX : w ∈ outBdry D X := mem_outBdry_iff.mpr ⟨⟨a, (Finset.mem_inter.mp ha).1, haw⟩, hwX⟩
      have hY : w ∈ outBdry D Y := mem_outBdry_iff.mpr ⟨⟨a, (Finset.mem_inter.mp ha).2, haw⟩, hwY⟩
      simp [h2, hX, hY]; split_ifs <;> omega
    · by_cases h1 : w ∈ outBdry D (X ∪ Y)
      · obtain ⟨⟨a, ha, haw⟩, _⟩ := mem_outBdry_iff.mp h1
        rcases Finset.mem_union.mp ha with haX | haY
        · have hX : w ∈ outBdry D X := mem_outBdry_iff.mpr ⟨⟨a, haX, haw⟩, hwX⟩
          simp [h1, h2, hX]
        · have hY : w ∈ outBdry D Y := mem_outBdry_iff.mpr ⟨⟨a, haY, haw⟩, hwY⟩
          simp [h1, h2, hY]
      · simp [h1, h2]

private lemma outBdry_submodular {n : ℕ} (D : OrientedDigraph n) (X Y : Finset (Fin n)) :
    (outBdry D (X ∪ Y)).card + (outBdry D (X ∩ Y)).card ≤
      (outBdry D X).card + (outBdry D Y).card := by
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => outBdry_submodular_pointwise D X Y w
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
  have hfilt : ∀ A : Finset (Fin n), (Finset.univ.filter fun w => w ∈ A).card = A.card := fun A => by
    congr 1; ext w; simp
  simpa only [hfilt] using hsum

private lemma outBdry_submodular_strict {n : ℕ} (D : OrientedDigraph n) (X Y : Finset (Fin n))
    (x : Fin n) (hxX : x ∈ X) (hxBdryY : x ∈ outBdry D Y) (hxNotInter : x ∉ outBdry D (X ∩ Y)) :
    (outBdry D (X ∪ Y)).card + (outBdry D (X ∩ Y)).card + 1 ≤
      (outBdry D X).card + (outBdry D Y).card := by
  have h1 : x ∉ outBdry D (X ∪ Y) := fun h => (mem_outBdry_iff.mp h).2 (Finset.mem_union_left _ hxX)
  have hstrict :
      (if x ∈ outBdry D (X ∪ Y) then (1 : ℕ) else 0) + (if x ∈ outBdry D (X ∩ Y) then 1 else 0) + 1 ≤
      (if x ∈ outBdry D X then 1 else 0) + (if x ∈ outBdry D Y then 1 else 0) := by
    simp [h1, hxNotInter, hxBdryY]
  have hrest := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ.erase x) => outBdry_submodular_pointwise D X Y w
  have hL := Finset.add_sum_erase Finset.univ
    (fun w : Fin n => (if w ∈ outBdry D (X ∪ Y) then (1 : ℕ) else 0) + (if w ∈ outBdry D (X ∩ Y) then 1 else 0))
    (Finset.mem_univ x)
  have hR := Finset.add_sum_erase Finset.univ
    (fun w : Fin n => (if w ∈ outBdry D X then (1 : ℕ) else 0) + (if w ∈ outBdry D Y then 1 else 0))
    (Finset.mem_univ x)
  have hsum : (∑ w : Fin n, ((if w ∈ outBdry D (X ∪ Y) then (1 : ℕ) else 0) + (if w ∈ outBdry D (X ∩ Y) then 1 else 0))) + 1 ≤
      ∑ w : Fin n, ((if w ∈ outBdry D X then (1 : ℕ) else 0) + (if w ∈ outBdry D Y then 1 else 0)) := by omega
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
  have hfilt : ∀ A : Finset (Fin n), (Finset.univ.filter fun w => w ∈ A).card = A.card := fun A => by
    congr 1; ext w; simp
  simpa only [hfilt] using hsum

/-- Unique inclusion-minimal forward `v`-atom `K_v`: minimizes `(outBdry D K).card = κ⁺(v)`
    and has smallest cardinality among all forward `v`-minimizers. -/
noncomputable def minFwdAtom {n : ℕ} (D : OrientedDigraph n) (v : Fin n) : Finset (Fin n) := by
  classical
  let Opt : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun X => v ∈ X ∧ Disjoint X (D.inNbrs v) ∧ (outBdry D X).card = fwdHamidouneConn D v
  have hne : Opt.Nonempty := by
    dsimp only [Opt]; unfold fwdHamidouneConn
    let Adm : Finset (Finset (Fin n)) := Finset.univ.filter fun R => v ∈ R ∧ Disjoint R (D.inNbrs v)
    have hAdm : Adm.Nonempty := ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_singleton_self v, Finset.disjoint_singleton_left.mpr fun hm => by
        have := (Finset.mem_filter.mp hm).2; rw [D.irrefl] at this; cases this⟩⟩
    obtain ⟨X, hX, hXeq⟩ := Finset.mem_image.mp (Finset.min'_mem (Adm.image (fun R => (outBdry D R).card)) (hAdm.image _))
    exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hX).2.1, (Finset.mem_filter.mp hX).2.2, hXeq⟩⟩
  exact (Finset.exists_min_image Opt Finset.card hne).choose

private lemma minFwdAtom_spec {n : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    v ∈ minFwdAtom D v ∧
    Disjoint (minFwdAtom D v) (D.inNbrs v) ∧
    (outBdry D (minFwdAtom D v)).card = fwdHamidouneConn D v ∧
    (∀ X : Finset (Fin n), v ∈ X → Disjoint X (D.inNbrs v) →
      (outBdry D X).card = fwdHamidouneConn D v → minFwdAtom D v ⊆ X) := by
  classical
  let Opt : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun X => v ∈ X ∧ Disjoint X (D.inNbrs v) ∧ (outBdry D X).card = fwdHamidouneConn D v
  have hne : Opt.Nonempty := by
    dsimp only [Opt]; unfold fwdHamidouneConn
    let Adm : Finset (Finset (Fin n)) := Finset.univ.filter fun R => v ∈ R ∧ Disjoint R (D.inNbrs v)
    have hAdm : Adm.Nonempty := ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_singleton_self v, Finset.disjoint_singleton_left.mpr fun hm => by
        have := (Finset.mem_filter.mp hm).2; rw [D.irrefl] at this; cases this⟩⟩
    obtain ⟨X, hX, hXeq⟩ := Finset.mem_image.mp (Finset.min'_mem (Adm.image (fun R => (outBdry D R).card)) (hAdm.image _))
    exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hX).2.1, (Finset.mem_filter.mp hX).2.2, hXeq⟩⟩
  have hspec := (Finset.exists_min_image Opt Finset.card hne).choose_spec
  have hmem : minFwdAtom D v ∈ Opt := hspec.1
  have hmin : ∀ X ∈ Opt, (minFwdAtom D v).card ≤ X.card := hspec.2
  obtain ⟨_, hv, hdisj, hcard⟩ := Finset.mem_filter.mp hmem
  refine ⟨hv, hdisj, hcard, fun X hXv hXd hXc => ?_⟩
  have hsub := outBdry_submodular D (minFwdAtom D v) X
  have hun_ge : fwdHamidouneConn D v ≤ (outBdry D (minFwdAtom D v ∪ X)).card :=
    fwdHamidouneConn_le' D v _ (Finset.mem_union_left _ hv) (Finset.disjoint_union_left.mpr ⟨hdisj, hXd⟩)
  have hint_ge : fwdHamidouneConn D v ≤ (outBdry D (minFwdAtom D v ∩ X)).card :=
    fwdHamidouneConn_le' D v _ (Finset.mem_inter.mpr ⟨hv, hXv⟩)
      (Finset.disjoint_of_subset_left Finset.inter_subset_left hdisj)
  have hint_eq : (outBdry D (minFwdAtom D v ∩ X)).card = fwdHamidouneConn D v := by omega
  have hint_mem : minFwdAtom D v ∩ X ∈ Opt := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_inter.mpr ⟨hv, hXv⟩, Finset.disjoint_of_subset_left Finset.inter_subset_left hdisj, hint_eq⟩
  have hcard_le := hmin _ hint_mem
  have heq : minFwdAtom D v ∩ X = minFwdAtom D v := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard_le
  exact heq ▸ Finset.inter_subset_right

/-- Unique inclusion-minimal reverse `v`-atom `R_v := minFwdAtom D.rev v`. -/
noncomputable def minRevAtom {n : ℕ} (D : OrientedDigraph n) (v : Fin n) : Finset (Fin n) :=
  minFwdAtom D.rev v

private lemma minRevAtom_spec {n : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    v ∈ minRevAtom D v ∧
    Disjoint (minRevAtom D v) (D.outNbrs v) ∧
    (revBdry D (minRevAtom D v)).card = revHamidouneConn D v ∧
    (∀ R : Finset (Fin n), v ∈ R → Disjoint R (D.outNbrs v) →
      (revBdry D R).card = revHamidouneConn D v → minRevAtom D v ⊆ R) :=
  minFwdAtom_spec D.rev v

/-- **4-Line Menger-Free Bidirectional Complementarity (`V70` Thm 2A):**
    For EVERY finite loopless digraph `D` and EVERY vertex `v : Fin n`:
    1. `fwdHamidouneConn D v = revHamidouneConn D v`;
    2. `R_v^+ := insert v (univ \ (K_v ∪ outBdry D K_v))` is an optimal reverse `v`-set
       with `(revBdry D R_v^+).card = revHamidouneConn D v`;
    3. `R_v ⊆ R_v^+`, hence `K_v ∩ R_v = {v}`, `Disjoint R_v (outBdry D K_v)`,
       `Disjoint K_v (revBdry D R_v)`, and `K_v.card + R_v.card ≤ n - revHamidouneConn D v + 1`! -/
theorem hamidoune_bidirectional_complementarity {n : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    let K := minFwdAtom D v
    let R := minRevAtom D v
    let Rplus := insert v (Finset.univ \ (K ∪ outBdry D K))
    fwdHamidouneConn D v = revHamidouneConn D v ∧
    (v ∈ Rplus ∧ Disjoint Rplus (D.outNbrs v) ∧ (revBdry D Rplus).card = revHamidouneConn D v) ∧
    (R ⊆ Rplus ∧ K ∩ R = {v} ∧ Disjoint R (outBdry D K) ∧ Disjoint K (revBdry D R) ∧
      K.card + R.card ≤ n - revHamidouneConn D v + 1) := by
  intro K R Rplus
  have hstep : ∀ (G : OrientedDigraph n) (u : Fin n) (X : Finset (Fin n)),
      u ∈ X → Disjoint X (G.inNbrs u) →
      let Y := insert u (Finset.univ \ (X ∪ outBdry G X))
      u ∈ Y ∧ Disjoint Y (G.outNbrs u) ∧ revBdry G Y ⊆ outBdry G X := by
    intro G u X huX hXdisj Y
    have hYO : Disjoint Y (G.outNbrs u) := Finset.disjoint_left.mpr fun w hwY hwO => by
      have huw : G.adj u w = true := (Finset.mem_filter.mp hwO).2
      rcases Finset.mem_insert.mp hwY with rfl | hwS
      · rw [G.irrefl] at huw; cases huw
      · have hnot := (Finset.mem_sdiff.mp hwS).2
        by_cases hwX : w ∈ X
        · exact hnot (Finset.mem_union_left _ hwX)
        · exact hnot (Finset.mem_union_right _ (mem_outBdry_iff.mpr ⟨⟨u, huX, huw⟩, hwX⟩))
    have hsub : revBdry G Y ⊆ outBdry G X := by
      intro x hx
      obtain ⟨⟨w, hwY, hxw⟩, hxNotY⟩ := mem_revBdry_iff.mp hx
      have hx_in_union : x ∈ X ∪ outBdry G X := by
        by_contra hnot
        exact hxNotY (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩))
      rcases Finset.mem_union.mp hx_in_union with hxX | hxB
      · exfalso
        rcases Finset.mem_insert.mp hwY with rfl | hwS
        · exact Finset.disjoint_left.mp hXdisj hxX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩)
        · have hnot := (Finset.mem_sdiff.mp hwS).2
          by_cases hwX : w ∈ X
          · exact hnot (Finset.mem_union_left _ hwX)
          · exact hnot (Finset.mem_union_right _ (mem_outBdry_iff.mpr ⟨⟨x, hxX, hxw⟩, hwX⟩))
      · exact hxB
    exact ⟨Finset.mem_insert_self _ _, hYO, hsub⟩
  have hle1 : revHamidouneConn D v ≤ fwdHamidouneConn D v := by
    obtain ⟨hv, hdisj, hcard, _⟩ := minFwdAtom_spec D v
    obtain ⟨h1, h2, h3⟩ := hstep D v K hv hdisj
    exact (revHamidouneConn_le' D v _ h1 h2).trans ((Finset.card_le_card h3).trans (le_of_eq hcard))
  have hle2 : fwdHamidouneConn D v ≤ revHamidouneConn D v := by
    obtain ⟨hv, hdisj, hcard, _⟩ := minRevAtom_spec D v
    obtain ⟨h1, h2, h3⟩ := hstep D.rev v R hv hdisj
    have := (revHamidouneConn_le' D.rev v _ h1 h2).trans ((Finset.card_le_card h3).trans (le_of_eq hcard))
    exact this
  have heq : fwdHamidouneConn D v = revHamidouneConn D v := le_antisymm hle2 hle1
  obtain ⟨hvK, hdisjK, hcardK, _⟩ := minFwdAtom_spec D v
  obtain ⟨hvR, hdisjR, hcardR, hminR⟩ := minRevAtom_spec D v
  obtain ⟨hRp_v, hRp_disj, hRp_sub⟩ := hstep D v K hvK hdisjK
  have hRp_card : (revBdry D Rplus).card = revHamidouneConn D v :=
    le_antisymm ((Finset.card_le_card hRp_sub).trans (le_of_eq (hcardK.trans heq)))
      (revHamidouneConn_le' D v Rplus hRp_v hRp_disj)
  have hR_sub : R ⊆ Rplus := hminR Rplus hRp_v hRp_disj hRp_card
  have hKR : K ∩ R = {v} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxK, hxR⟩
      rcases Finset.mem_insert.mp (hR_sub hxR) with rfl | hxS
      · rfl
      · exact absurd (Finset.mem_union_left _ hxK) (Finset.mem_sdiff.mp hxS).2
    · rintro rfl; exact ⟨hvK, hvR⟩
  have hR_disjB : Disjoint R (outBdry D K) := Finset.disjoint_left.mpr fun x hxR hxB => by
    rcases Finset.mem_insert.mp (hR_sub hxR) with rfl | hxS
    · exact (mem_outBdry_iff.mp hxB).2 hvK
    · exact (Finset.mem_sdiff.mp hxS).2 (Finset.mem_union_right _ hxB)
  have hK_disjB : Disjoint K (revBdry D R) := by
    have hK_sub : K ⊆ insert v (Finset.univ \ (R ∪ revBdry D R)) := by
      obtain ⟨h1, h2, h3⟩ := hstep D.rev v R hvR hdisjR
      have hc : (outBdry D (insert v (Finset.univ \ (R ∪ revBdry D R)))).card = fwdHamidouneConn D v :=
        le_antisymm ((Finset.card_le_card h3).trans (le_of_eq (hcardR.trans heq.symm)))
          (fwdHamidouneConn_le' D v _ h1 h2)
      exact (minFwdAtom_spec D v).2.2.2 _ h1 h2 hc
    exact Finset.disjoint_left.mpr fun x hxK hxB => by
      rcases Finset.mem_insert.mp (hK_sub hxK) with rfl | hxS
      · exact (mem_revBdry_iff.mp hxB).2 hvR
      · exact (Finset.mem_sdiff.mp hxS).2 (Finset.mem_union_right _ hxB)
  have hcard_sum : K.card + R.card ≤ n - revHamidouneConn D v + 1 := by
    have hdisjKB : Disjoint K (outBdry D K) := Finset.disjoint_left.mpr fun x hxK hxB => (mem_outBdry_iff.mp hxB).2 hxK
    have hvNotS : v ∉ Finset.univ \ (K ∪ outBdry D K) := fun h =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hvK)
    have hRp_sz : Rplus.card = n - (K.card + (outBdry D K).card) + 1 := by
      dsimp only [Rplus]
      rw [Finset.card_insert_of_notMem hvNotS, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisjKB]
    have hle_n : K.card + (outBdry D K).card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisjKB]
      exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    have hRle := Finset.card_le_card hR_sub
    have hKc : (outBdry D K).card = revHamidouneConn D v := hcardK.trans heq
    omega
  exact ⟨heq, ⟨hRp_v, hRp_disj, hRp_card⟩, ⟨hR_sub, hKR, hR_disjB, hK_disjB, hcard_sum⟩⟩

/-- **Universal All-Arc Submodularity Dichotomy `M = M_↓ ⊔ M_∂` (`V70` Thm 2B):**
    For EVERY finite oriented digraph `D` and EVERY marked arc `x → y` with `y ∈ D.outNbrs x ∩ minFwdAtom D x`:
    1. EITHER `minFwdAtom D y ⊂ minFwdAtom D x` (`M_↓`, strictly descending!)
       OR (`x ∈ outBdry D (minFwdAtom D y)` AND `(outBdry D (minFwdAtom D x ∪ minFwdAtom D y)).card + 2 ≤ (outBdry D (minFwdAtom D x)).card`) (`M_∂`)!
    2. Summing over all vertices gives `∑ v, ((D.outNbrs v).card - fwdHamidouneConn D v) ≤ |M_↓|`! -/
theorem marked_arc_submodularity_dichotomy {n : ℕ} (D : OrientedDigraph n) :
    (∀ x y : Fin n, y ∈ D.outNbrs x → y ∈ minFwdAtom D x →
      (minFwdAtom D y ⊂ minFwdAtom D x) ∨
      (x ∈ outBdry D (minFwdAtom D y) ∧
        (outBdry D (minFwdAtom D x ∪ minFwdAtom D y)).card + 2 ≤ (outBdry D (minFwdAtom D x)).card)) ∧
    (∑ v : Fin n, ((D.outNbrs v).card - fwdHamidouneConn D v) ≤
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
        p.2 ∈ D.outNbrs p.1 ∧ p.2 ∈ minFwdAtom D p.1 ∧ minFwdAtom D p.2 ⊂ minFwdAtom D p.1).card) := by
  have hdich : ∀ x y : Fin n, y ∈ D.outNbrs x → y ∈ minFwdAtom D x →
      (minFwdAtom D y ⊂ minFwdAtom D x) ∨
      (x ∈ outBdry D (minFwdAtom D y) ∧
        (outBdry D (minFwdAtom D x ∪ minFwdAtom D y)).card + 2 ≤ (outBdry D (minFwdAtom D x)).card) := by
    intro x y hxy hyKx
    obtain ⟨hxKx, hKxDisj, hKxCard, hKxMin⟩ := minFwdAtom_spec D x
    obtain ⟨hyKy, hKyDisj, hKyCard, hKyMin⟩ := minFwdAtom_spec D y
    have hxNotKy : x ∉ minFwdAtom D y := fun hx =>
      Finset.disjoint_left.mp hKyDisj hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2⟩)
    by_cases hxBdry : x ∈ outBdry D (minFwdAtom D y)
    · right
      refine ⟨hxBdry, ?_⟩
      obtain ⟨⟨w, hwKy, hwx⟩, _⟩ := mem_outBdry_iff.mp hxBdry
      have hwNotKx : w ∉ minFwdAtom D x := fun hw =>
        Finset.disjoint_left.mp hKxDisj hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩)
      have hint_sub : minFwdAtom D x ∩ minFwdAtom D y ⊂ minFwdAtom D y :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq =>
          hwNotKx (Finset.mem_inter.mp (heq.symm ▸ hwKy)).1⟩
      have hint_gt : fwdHamidouneConn D y < (outBdry D (minFwdAtom D x ∩ minFwdAtom D y)).card := by
        have hge := fwdHamidouneConn_le' D y _ (Finset.mem_inter.mpr ⟨hyKx, hyKy⟩)
          (Finset.disjoint_of_subset_left Finset.inter_subset_right hKyDisj)
        by_contra hle
        have heq : (outBdry D (minFwdAtom D x ∩ minFwdAtom D y)).card = fwdHamidouneConn D y := by omega
        have hsup := hKyMin _ (Finset.mem_inter.mpr ⟨hyKx, hyKy⟩)
          (Finset.disjoint_of_subset_left Finset.inter_subset_right hKyDisj) heq
        exact (Finset.ssubset_iff_subset_ne.mp hint_sub).2 (Finset.Subset.antisymm Finset.inter_subset_right hsup)
      have hxNotInter : x ∉ outBdry D (minFwdAtom D x ∩ minFwdAtom D y) := fun hxI => by
        obtain ⟨⟨a, ha, hax⟩, _⟩ := mem_outBdry_iff.mp hxI
        exact Finset.disjoint_left.mp hKxDisj (Finset.mem_inter.mp ha).1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩)
      have hsub := outBdry_submodular_strict D (minFwdAtom D x) (minFwdAtom D y) x hxKx hxBdry hxNotInter
      omega
    · left
      have hKyDisjX : Disjoint (minFwdAtom D y) (D.inNbrs x) := Finset.disjoint_left.mpr fun w hwKy hwIx =>
        hxBdry (mem_outBdry_iff.mpr ⟨⟨w, hwKy, (Finset.mem_filter.mp hwIx).2⟩, hxNotKy⟩)
      have hsub := outBdry_submodular D (minFwdAtom D x) (minFwdAtom D y)
      have hun_ge : fwdHamidouneConn D x ≤ (outBdry D (minFwdAtom D x ∪ minFwdAtom D y)).card :=
        fwdHamidouneConn_le' D x _ (Finset.mem_union_left _ hxKx) (Finset.disjoint_union_left.mpr ⟨hKxDisj, hKyDisjX⟩)
      have hint_ge : fwdHamidouneConn D y ≤ (outBdry D (minFwdAtom D x ∩ minFwdAtom D y)).card :=
        fwdHamidouneConn_le' D y _ (Finset.mem_inter.mpr ⟨hyKx, hyKy⟩)
          (Finset.disjoint_of_subset_left Finset.inter_subset_right hKyDisj)
      have hint_eq : (outBdry D (minFwdAtom D x ∩ minFwdAtom D y)).card = fwdHamidouneConn D y := by omega
      have hsub_y : minFwdAtom D y ⊆ minFwdAtom D x ∩ minFwdAtom D y :=
        hKyMin _ (Finset.mem_inter.mpr ⟨hyKx, hyKy⟩)
          (Finset.disjoint_of_subset_left Finset.inter_subset_right hKyDisj) hint_eq
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub_y.trans Finset.inter_subset_left,
        fun heq => hxNotKy (heq ▸ hxKx)⟩
  refine ⟨hdich, ?_⟩
  -- For every vertex `y`, `(I_{M_∂}(y)) ⊔ (O_D(y) \ K_y) ⊆ outBdry D (K_y)`!
  let M : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2 ∈ D.outNbrs p.1 ∧ p.2 ∈ minFwdAtom D p.1
  let Mdown : Finset (Fin n × Fin n) := M.filter fun p => minFwdAtom D p.2 ⊂ minFwdAtom D p.1
  let Mb : Finset (Fin n × Fin n) := M.filter fun p => ¬(minFwdAtom D p.2 ⊂ minFwdAtom D p.1)
  have hMb_in : ∀ y : Fin n,
      (Mb.filter fun p => p.2 = y).card + (D.outNbrs y \ minFwdAtom D y).card ≤ fwdHamidouneConn D y := by
    intro y
    obtain ⟨hyKy, _, hKyCard, _⟩ := minFwdAtom_spec D y
    let A1 : Finset (Fin n) := (Mb.filter fun p => p.2 = y).image Prod.fst
    let A2 : Finset (Fin n) := D.outNbrs y \ minFwdAtom D y
    have hA1_card : A1.card = (Mb.filter fun p => p.2 = y).card :=
      Finset.card_image_of_injOn fun p1 h1 p2 h2 hfst =>
        Prod.ext hfst ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    have hA1_sub : A1 ⊆ outBdry D (minFwdAtom D y) := by
      intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hpMb, rfl⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpM, hnotD⟩ := Finset.mem_filter.mp hpMb
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hpM
      rcases hdich p.1 p.2 h1 h2 with hsub | ⟨hbx, _⟩
      · exact absurd hsub hnotD
      · exact hbx
    have hA2_sub : A2 ⊆ outBdry D (minFwdAtom D y) := fun z hz =>
      mem_outBdry_iff.mpr ⟨⟨y, hyKy, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2⟩, (Finset.mem_sdiff.mp hz).2⟩
    have hdisj : Disjoint A1 A2 := Finset.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨hpMb, rfl⟩ := Finset.mem_filter.mp hp
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpMb).1).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz2).1).2
      rw [D.antisymm _ _ (Finset.mem_filter.mp h1).2] at h2; cases h2
    have hun := Finset.card_le_card (Finset.union_subset hA1_sub hA2_sub)
    rw [Finset.card_union_of_disjoint hdisj, hA1_card, hKyCard] at hun; exact hun
  have hM_out : ∀ v : Fin n, (M.filter fun p => p.1 = v).card + (D.outNbrs v \ minFwdAtom D v).card = (D.outNbrs v).card := by
    intro v
    have h1 : (M.filter fun p => p.1 = v).card = (D.outNbrs v ∩ minFwdAtom D v).card :=
      Finset.card_bij (fun p _ => p.2)
        (fun p hp => by
          obtain ⟨hpM, rfl⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_inter.mpr (Finset.mem_filter.mp hpM).2)
        (fun p1 h1 p2 h2 hsnd => Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hsnd)
        (fun w hw => ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mp hw⟩, rfl⟩, rfl⟩)
    rw [h1, Finset.card_inter_add_card_sdiff]
  have hsum_M : ∑ v : Fin n, (M.filter fun p => p.1 = v).card = M.card := by
    have h := Finset.sum_fiberwise_of_maps_to (s := M) (t := (Finset.univ : Finset (Fin n)))
      (g := Prod.fst) (f := fun _ => (1 : ℕ)) (fun _ _ => Finset.mem_univ _)
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h
  have hsum_Mb : ∑ v : Fin n, (Mb.filter fun p => p.2 = v).card = Mb.card := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Mb) (t := (Finset.univ : Finset (Fin n)))
      (g := Prod.snd) (f := fun _ => (1 : ℕ)) (fun _ _ => Finset.mem_univ _)
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h
  have hsplit_M : Mdown.card + Mb.card = M.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hpt : ∀ v : Fin n, ((D.outNbrs v).card - fwdHamidouneConn D v) + (Mb.filter fun p => p.2 = v).card ≤
      (M.filter fun p => p.1 = v).card := fun v => by
    have hle_deg : fwdHamidouneConn D v ≤ (D.outNbrs v).card := by
      have h1 := fwdHamidouneConn_le' D v {v} (Finset.mem_singleton_self v)
        (Finset.disjoint_singleton_left.mpr fun hm => by
          have := (Finset.mem_filter.mp hm).2; rw [D.irrefl] at this; cases this)
      have hb : outBdry D {v} = D.outNbrs v := by
        ext w; simp only [mem_outBdry_iff, Finset.mem_singleton, exists_eq_left, OrientedDigraph.outNbrs,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, fun hw => by rw [hw, D.irrefl] at h; cases h⟩⟩
      rwa [hb] at h1
    have h1 := hMb_in v; have h2 := hM_out v; omega
  have htot := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
  rw [Finset.sum_add_distrib, hsum_Mb, hsum_M] at htot
  have hMdown_eq : Mdown = Finset.univ.filter fun p : Fin n × Fin n =>
      p.2 ∈ D.outNbrs p.1 ∧ p.2 ∈ minFwdAtom D p.1 ∧ minFwdAtom D p.2 ⊂ minFwdAtom D p.1 := by
    ext p; simp only [Mdown, M, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [← hMdown_eq]; omega

/-- **Sharp Punctured-Atom Floor (`V70` Thm 2C):**
    If `∀ u, d ≤ (D.inNbrs u).card` and `b := revHamidouneConn D v < d`, then
    `2 * (d - b) + 2 ≤ (minRevAtom D v).card` (sharp at `G_54`: `|R_v| = 4`!),
    and on `QFree(q)` (`q ≥ 2`), `q + 2 ≤ (minRevAtom D v).card`! -/
theorem punctured_atom_sharp_floor {n d : ℕ} (D : OrientedDigraph n)
    (hminIn : ∀ u : Fin n, d ≤ (D.inNbrs u).card) (v : Fin n)
    (hblt : revHamidouneConn D v < d) :
    2 * (d - revHamidouneConn D v) + 2 ≤ (minRevAtom D v).card ∧
    (∀ q : ℕ, 2 ≤ q → ¬D.hasDirectedCycleLe q → q + 2 ≤ (minRevAtom D v).card) := by
  set R := minRevAtom D v
  set b := revHamidouneConn D v
  obtain ⟨hvR, hRdisj, hRbCard, _⟩ := minRevAtom_spec D v
  have hvR' : v ∈ R := hvR
  have hRbCard' : (revBdry D R).card = b := hRbCard
  let R' := R.erase v
  have hR'_deg : ∀ u ∈ R', d - b ≤ (D.inNbrs u ∩ R').card := fun u hu => by
    have huR : u ∈ R := Finset.mem_of_mem_erase hu
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    have hsub : D.inNbrs u ⊆ (D.inNbrs u ∩ R') ∪ revBdry D R := by
      intro w hw
      by_cases hwR : w ∈ R
      · have hwv : w ≠ v := fun h => by
          subst h; exact Finset.disjoint_left.mp hRdisj huR
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_erase.mpr ⟨hwv, hwR⟩⟩)
      · exact Finset.mem_union_right _ (mem_revBdry_iff.mpr ⟨⟨u, huR, (Finset.mem_filter.mp hw).2⟩, hwR⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hd := hminIn u
    omega
  have hR'_card : R'.card + 1 = R.card := by
    rw [Finset.card_erase_of_mem hvR']; have := Finset.one_le_card.mpr ⟨v, hvR'⟩; omega
  have hR'_ne : R'.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hR1 : R = {v} := by ext x; simp only [Finset.mem_singleton]; exact ⟨fun hx => by
      by_contra hne; have : x ∈ R' := Finset.mem_erase.mpr ⟨hne, hx⟩; rw [hemp] at this; exact Finset.notMem_empty _ this,
      fun hx => hx ▸ hvR'⟩
    have hbdry : revBdry D R = D.inNbrs v := by
      rw [hR1]; ext x; simp only [mem_revBdry_iff, Finset.mem_singleton, exists_eq_left,
        OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, fun heq => by rw [heq, D.irrefl] at h; cases h⟩⟩
    have := hminIn v; rw [hbdry] at hRbCard'; omega
  -- Sum of internal in-degrees in `R'` is `≤ |R'| * (|R'| - 1) / 2` (oriented digraph!)
  have hsum_le : 2 * ∑ u ∈ R', (D.inNbrs u ∩ R').card ≤ R'.card * (R'.card - 1) := by
    have hcard : ∀ u ∈ R', (D.inNbrs u ∩ R').card = ∑ w ∈ R', if D.adj w u = true then 1 else 0 := fun u _ => by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext w; simp [OrientedDigraph.inNbrs, and_comm]
    rw [Finset.sum_congr rfl hcard, two_mul]
    have hsym : ∑ u ∈ R', ∑ w ∈ R', (if D.adj w u = true then 1 else 0) =
        ∑ u ∈ R', ∑ w ∈ R', (if D.adj u w = true then 1 else 0) := Finset.sum_comm
    conv_lhs => arg 2; rw [hsym]
    rw [← Finset.sum_add_distrib]
    calc ∑ u ∈ R', ((∑ w ∈ R', if D.adj w u = true then 1 else 0) + ∑ w ∈ R', if D.adj u w = true then 1 else 0)
        ≤ ∑ u ∈ R', ∑ w ∈ R', if u ≠ w then 1 else 0 := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun w _ => ?_
            by_cases huw : u = w
            · subst huw; simp [D.irrefl]
            · by_cases h1 : D.adj w u = true
              · simp [huw, h1, D.antisymm w u h1]
              · simp [huw, h1]; split_ifs <;> omega
      _ = R'.card * (R'.card - 1) := by
            have h1 : ∀ u ∈ R', ∑ w ∈ R', (if u ≠ w then 1 else 0) = R'.card - 1 := fun u hu => by
              rw [Finset.sum_boole, Nat.cast_id]
              have heq : R'.filter (fun w => u ≠ w) = R'.erase u := by ext w; simp [and_comm, ne_comm]
              rw [heq, Finset.card_erase_of_mem hu]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  have hsum_ge : R'.card * (d - b) ≤ ∑ u ∈ R', (D.inNbrs u ∩ R').card := by
    calc R'.card * (d - b) = ∑ _u ∈ R', (d - b) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ R', (D.inNbrs u ∩ R').card := Finset.sum_le_sum hR'_deg
  have hR'_pos : 0 < R'.card := Finset.card_pos.mpr hR'_ne
  have h1 : 2 * (d - b) ≤ R'.card - 1 := by
    have : R'.card * (2 * (d - b)) ≤ R'.card * (R'.card - 1) := by linarith
    exact Nat.le_of_mul_le_mul_left this hR'_pos
  refine ⟨by omega, fun q hq hfree => ?_⟩
  -- Every `u ∈ R'` has an in-neighbor in `R'`, so walking backward in `R'` finds a cycle of length `≤ |R'|`!
  obtain ⟨u0, hu0⟩ := hR'_ne
  have hstep : ∀ u ∈ R', ∃ w ∈ R', D.adj w u = true := fun u hu => by
    have hpos : 0 < (D.inNbrs u ∩ R').card := by have := hR'_deg u hu; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_inter.mp hw).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2⟩
  let seq : ℕ → { u : Fin n // u ∈ R' } := Nat.rec ⟨u0, hu0⟩ fun _ x => ⟨(hstep x.1 x.2).choose, (hstep x.1 x.2).choose_spec.1⟩
  have hseq_adj : ∀ k, D.adj (seq (k + 1)).1 (seq k).1 = true := fun k => (hstep (seq k).1 (seq k).2).choose_spec.2
  have hwalk : ∀ a t, D.hasWalk t (seq (a + t)).1 (seq a).1 := fun a t => by
    induction t with
    | zero => rfl
    | succ t ih => exact ⟨(seq (a + t)).1, hseq_adj (a + t), ih⟩
  by_contra hlt
  have hnotinj : ¬Function.Injective (fun i : Fin (R'.card + 1) => seq i.val) := fun hinj => by
    have := Fintype.card_le_of_injective _ hinj; simp at this
  obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hnotinj
  have hex : ∃ a c : Fin (R'.card + 1), a.val < c.val ∧ (seq a.val).1 = (seq c.val).1 := by
    rcases lt_or_gt_of_ne (fun h => hij_ne (Fin.ext h)) with h | h
    · exact ⟨i, j, h, congrArg Subtype.val hij_eq⟩
    · exact ⟨j, i, h, (congrArg Subtype.val hij_eq).symm⟩
  obtain ⟨a, c, hac, heq⟩ := hex
  have hw := hwalk a.val (c.val - a.val)
  rw [show a.val + (c.val - a.val) = c.val by omega, ← heq] at hw
  exact hfree ⟨c.val - a.val, by omega, by omega, (seq a.val).1, hw⟩

/-- **FLAGSHIP ALL-`d` SHARP STRONG-CONNECTIVITY THRESHOLD (`V70` Thm 2D — 15 Lines!):**
    For EVERY `d ≥ 2`, EVERY finite nonempty `(d - 2)`-strongly-connected `QFree(2)` digraph `D`
    with `δ⁺(D) ≥ d` and `δ⁻(D) ≥ d` contains a vertex `v : Fin n` with
    `d ≤ revHamidouneConn D v` (and `d ≤ fwdHamidouneConn D v`)! -/
theorem strongConn_ge_d_sub_two_exists_revHamidouneConn_ge_d {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (D : OrientedDigraph n) (hsc : IsStronglyConnectedK D (d - 2))
    (hminOut : ∀ v : Fin n, d ≤ (D.outNbrs v).card)
    (hminIn : ∀ v : Fin n, d ≤ (D.inNbrs v).card) :
    ∃ v : Fin n, d ≤ revHamidouneConn D v := by
  by_cases hd2 : d = 2
  · subst hd2
    obtain ⟨v, hv⟩ := minOutDeg_ge2_exists_kappa_ge2 hn D hminOut
    exact ⟨v, by rw [← (hamidoune_bidirectional_complementarity D v).1]; exact hv⟩
  have hd3 : 3 ≤ d := by omega
  by_contra hall; push Not at hall
  -- Helper proving contradiction when some `x*` achieves the global bidirectional atom minimum `|K_{x*}| ≤ min(|K_v|, |R_v|)`!
  have hcore : ∀ (H : OrientedDigraph n), IsStronglyConnectedK H (d - 2) →
      (∀ v, d ≤ (H.outNbrs v).card) → (∀ v, d ≤ (H.inNbrs v).card) →
      (∀ v, fwdHamidouneConn H v < d) →
      (∃ xstar : Fin n, ∀ v : Fin n, (minFwdAtom H xstar).card ≤ (minFwdAtom H v).card ∧
        (minFwdAtom H xstar).card ≤ (minRevAtom H v).card) → False := by
    intro H hHsc hHout hHin hHlt ⟨xstar, hxstar_min⟩
    set Kx := minFwdAtom H xstar
    obtain ⟨hxKx, hKxDisj, hKxCard, _⟩ := minFwdAtom_spec H xstar
    have hm_ge2 : ∀ v : Fin n, 2 ≤ (minFwdAtom H v).card ∧ 2 ≤ (minRevAtom H v).card := fun v => by
      constructor
      · obtain ⟨hv, _, hc, _⟩ := minFwdAtom_spec H v
        have h1 : 1 ≤ (minFwdAtom H v).card := Finset.one_le_card.mpr ⟨v, hv⟩
        by_contra hlt2
        have hcard1 : (minFwdAtom H v).card = 1 := by omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
        have hva : v = a := Finset.mem_singleton.mp (ha ▸ hv)
        have hsing : minFwdAtom H v = {v} := ha.trans (congrArg singleton hva.symm)
        have hb : outBdry H {v} = H.outNbrs v := by
          ext w; simp only [mem_outBdry_iff, Finset.mem_singleton, exists_eq_left, OrientedDigraph.outNbrs,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.1, fun h => ⟨h, fun hw => by rw [hw, H.irrefl] at h; cases h⟩⟩
        rw [hsing, hb] at hc; have := hHout v; have := hHlt v; omega
      · obtain ⟨hv, _, hc, _⟩ := minRevAtom_spec H v
        have h1 : 1 ≤ (minRevAtom H v).card := Finset.one_le_card.mpr ⟨v, hv⟩
        by_contra hlt2
        have hcard1 : (minRevAtom H v).card = 1 := by omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
        have hva : v = a := Finset.mem_singleton.mp (ha ▸ hv)
        have hsing : minRevAtom H v = {v} := ha.trans (congrArg singleton hva.symm)
        have hb : revBdry H {v} = H.inNbrs v := by
          ext w; simp only [mem_revBdry_iff, Finset.mem_singleton, exists_eq_left, OrientedDigraph.inNbrs,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.1, fun h => ⟨h, fun hw => by rw [hw, H.irrefl] at h; cases h⟩⟩
        rw [hsing, hb] at hc
        have heq := (hamidoune_bidirectional_complementarity H v).1
        have := hHin v; have := hHlt v; omega
    -- Since `(outBdry H Kx).card < d ≤ (H.outNbrs xstar).card`, there is a marked arc `xstar → y` (`y ∈ Kx`)!
    have hex_y : ∃ y ∈ H.outNbrs xstar, y ∈ Kx := by
      by_contra hnone; push Not at hnone
      have hsub : H.outNbrs xstar ⊆ outBdry H Kx := fun y hy =>
        mem_outBdry_iff.mpr ⟨⟨xstar, hxKx, (Finset.mem_filter.mp hy).2⟩, hnone y hy⟩
      have := Finset.card_le_card hsub
      have hKxC : (outBdry H Kx).card = fwdHamidouneConn H xstar := hKxCard
      have := hHout xstar; have := hHlt xstar; omega
    obtain ⟨y, hyOut, hyKx⟩ := hex_y
    set Ky := minFwdAtom H y
    rcases (marked_arc_submodularity_dichotomy H).1 xstar y hyOut hyKx with hsub | ⟨hxCy, hdrop⟩
    · have hlt := Finset.card_lt_card hsub
      have hmin_y : (minFwdAtom H xstar).card ≤ (minFwdAtom H y).card := (hxstar_min y).1
      omega
    · set U := Kx ∪ Ky
      set DU := outBdry H U
      have hDU_lt : DU.card < d - 2 := by have := hHlt xstar; omega
      have hU_ne : U.Nonempty := ⟨xstar, Finset.mem_union_left _ hxKx⟩
      have hU_disj : Disjoint U DU := Finset.disjoint_left.mpr fun w hwU hwD => (mem_outBdry_iff.mp hwD).2 hwU
      by_cases hW : (Finset.univ \ (U ∪ DU)).Nonempty
      · obtain ⟨u, huU, w, hwW, huw⟩ := hHsc DU hDU_lt U hU_ne hU_disj hW
        have hwNot : w ∉ U ∪ DU := (Finset.mem_sdiff.mp hwW).2
        have hwDU : w ∈ DU := mem_outBdry_iff.mpr ⟨⟨u, huU, huw⟩, fun h => hwNot (Finset.mem_union_left _ h)⟩
        exact hwNot (Finset.mem_union_right _ hwDU)
      · -- Case 2: `V = U ⊔ DU`, so `|R_y^+| ≤ |Kx| + |DU| - |Cy|`, forcing `|Cy| ≤ |DU| < d - 2`!
        have hVeq : U ∪ DU = Finset.univ := by
          ext w; simp only [Finset.mem_univ, iff_true]
          by_contra hnot; exact hW ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩
        set Cy := outBdry H Ky
        set Ryplus := insert y (Finset.univ \ (Ky ∪ Cy))
        obtain ⟨hyKy, _, hKyCard, _⟩ := minFwdAtom_spec H y
        obtain ⟨_, _, ⟨hRy_sub, _, _, _, _⟩⟩ := hamidoune_bidirectional_complementarity H y
        have hdisj_KyCy : Disjoint Ky Cy := Finset.disjoint_left.mpr fun w h1 h2 => (mem_outBdry_iff.mp h2).2 h1
        have hyNotS : y ∉ Finset.univ \ (Ky ∪ Cy) := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hyKy)
        have hRyplus_card : Ryplus.card = n - (Ky.card + Cy.card) + 1 := by
          dsimp only [Ryplus]
          rw [Finset.card_insert_of_notMem hyNotS, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj_KyCy]
        have hn_eq : U.card + DU.card = n := by
          rw [← Finset.card_union_of_disjoint hU_disj, hVeq, Finset.card_univ, Fintype.card_fin]
        have hU_card : U.card + (Kx ∩ Ky).card = Kx.card + Ky.card := Finset.card_union_add_card_inter Kx Ky
        have hInter_ge1 : 1 ≤ (Kx ∩ Ky).card := Finset.one_le_card.mpr ⟨y, Finset.mem_inter.mpr ⟨hyKx, hyKy⟩⟩
        have hRle : Kx.card ≤ Ryplus.card := (hxstar_min y).2.trans (Finset.card_le_card hRy_sub)
        have hKyCy_le : Ky.card + Cy.card ≤ n := by
          rw [← Finset.card_union_of_disjoint hdisj_KyCy]
          exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
        have hCy_lt : Cy.card < d - 2 := by omega
        have hW2_ne : (Finset.univ \ (Ky ∪ Cy)).Nonempty := by
          have hge2 : 2 ≤ Ryplus.card := (hm_ge2 y).2.trans (Finset.card_le_card hRy_sub)
          exact Finset.card_pos.mp (by
            have : Ryplus.card = (Finset.univ \ (Ky ∪ Cy)).card + 1 := by
              dsimp only [Ryplus]; rw [Finset.card_insert_of_notMem hyNotS]
            omega)
        obtain ⟨u, huKy, w, hwW2, huw⟩ := hHsc Cy hCy_lt Ky ⟨y, hyKy⟩ hdisj_KyCy hW2_ne
        have hwNot : w ∉ Ky ∪ Cy := (Finset.mem_sdiff.mp hwW2).2
        have hwCy : w ∈ Cy := mem_outBdry_iff.mpr ⟨⟨u, huKy, huw⟩, fun h => hwNot (Finset.mem_union_left _ h)⟩
        exact hwNot (Finset.mem_union_right _ hwCy)
  -- Pick global minimizer of `min(|K_v|, |R_v|)` over `v : Fin n` and apply `hcore` to `D` or `D.rev`!
  have hneV : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨v0, _, hv0_min⟩ := Finset.exists_min_image Finset.univ
    (fun v : Fin n => min (minFwdAtom D v).card (minRevAtom D v).card) hneV
  have hfwd_lt : ∀ v : Fin n, fwdHamidouneConn D v < d := fun v => by
    rw [(hamidoune_bidirectional_complementarity D v).1]; exact hall v
  rcases le_total (minFwdAtom D v0).card (minRevAtom D v0).card with hle | hge
  · exact hcore D hsc hminOut hminIn hfwd_lt ⟨v0, fun v => by
      have hm := hv0_min v (Finset.mem_univ v); rw [min_eq_left hle] at hm
      exact ⟨le_trans hm (min_le_left _ _), le_trans hm (min_le_right _ _)⟩⟩
  · exact hcore D.rev (isStronglyConnectedK_rev hsc) hminIn hminOut
      (fun v => hall v) ⟨v0, fun v => by
      have hm := hv0_min v (Finset.mem_univ v); rw [min_eq_right hge] at hm
      exact ⟨le_trans hm (min_le_right _ _), le_trans hm (min_le_left _ _)⟩⟩

/-! ==========================================================================
    Part 2 — Strongly Connected `δ⁺, δ⁻ ≥ 3` All-`k` Packing & UNCONDITIONAL
             ALL-`n`, ALL-`q` DOUBLY 4-REGULAR `CH(q)` (`V70` Thms 3A–3C)
    ========================================================================== -/

/-- **10-Line All-`n`, All-`k` Strongly Connected `δ⁺, δ⁻ ≥ 3` Integral Packing, `PB(k)`, & `CH(q)` (`V70` Thm 3A):**
    Every finite nonempty strongly connected `QFree(k)` digraph `D` (`k ≥ 1`) with `δ⁺, δ⁻ ≥ 3`
    (in particular EVERY doubly `3`-regular `QFree(k)` digraph!) satisfies:
    1. `∃ v, 3 ≤ revHamidouneConn D v`;
    2. Exact integral 3-path packing `∃ P ⊆ backWalkVertexSets D k v` pairwise disjoint with `3 ≤ P.card`;
    3. Fractional transversal `3 ≤ τ*` and `3 * k ≤ (D.kInBall k v).card`;
    4. All-`q` `CH(q)`: for `q ≥ 2`, `¬D.hasDirectedCycleLe q → 3 * q + 1 ≤ n`! -/
theorem stronglyConnected_minDeg3_allK_integral_packing_pbK_and_chQ {n k : ℕ}
    (hn : 0 < n) (hk : 1 ≤ k) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k)
    (hsc : IsStronglyConnectedK D 1)
    (hminOut : ∀ v : Fin n, 3 ≤ (D.outNbrs v).card)
    (hminIn : ∀ v : Fin n, 3 ≤ (D.inNbrs v).card) :
    (∃ v : Fin n, 3 ≤ revHamidouneConn D v ∧
      (∃ P : Finset (Finset (Fin n)), P ⊆ backWalkVertexSets D k v ∧
        (∀ E₁ ∈ P, ∀ E₂ ∈ P, E₁ ≠ E₂ → Disjoint E₁ E₂) ∧ 3 ≤ P.card) ∧
      (∀ w : Fin n → ℝ, IsFracTransversal (backWalkVertexSets D k v) w →
        (3 : ℝ) ≤ ∑ u ∈ D.kInBall k v, w u) ∧
      3 * k ≤ (D.kInBall k v).card) ∧
    (2 ≤ k → 3 * k + 1 ≤ n) := by
  obtain ⟨v, hv⟩ := strongConn_ge_d_sub_two_exists_revHamidouneConn_ge_d hn (by omega : 2 ≤ 3) D hsc hminOut hminIn
  obtain ⟨P, hPsub, hPdisj, hPge, hPtau, hPball⟩ := konigOre_cycleFlower_disjoint_kPaths hk D hfree v
  have hP3 : 3 ≤ P.card := le_trans hv hPge
  refine ⟨⟨v, hv, ⟨P, hPsub, hPdisj, hP3⟩, fun w hw => ?_, by nlinarith⟩, fun hk2 => ?_⟩
  · have h3R : (3 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP3
    exact h3R.trans (hPtau w hw)
  · -- On `QFree(k)` (`k ≥ 2`), apply `konigOre_cycleFlower_disjoint_kPaths` at `k - 1 ≥ 1`!
    have hfree_pred : ¬D.hasDirectedCycleLe (k - 1) := fun ⟨t, ht1, ht2, u, hw⟩ =>
      hfree ⟨t, ht1, by omega, u, hw⟩
    obtain ⟨P', _, _, hP'ge, _, hP'ball⟩ := konigOre_cycleFlower_disjoint_kPaths (by omega : 1 ≤ k - 1) D hfree_pred v
    have hball_ge : 3 * (k - 1) ≤ (D.kInBall (k - 1) v).card := by
      have : 3 ≤ P'.card := le_trans hv hP'ge; nlinarith
    -- `{v}`, `D.outNbrs v`, and `D.kInBall (k - 1) v` are pairwise disjoint!
    have hv_notO : v ∉ D.outNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
    have hv_notB : v ∉ D.kInBall (k - 1) v := fun h => by
      obtain ⟨t, ht1, ht2, hw⟩ := cumBall_mp (Finset.mem_filter.mp h).2
      exact hfree ⟨t, ht1, by omega, v, hw⟩
    have hdisj : Disjoint (D.outNbrs v) (D.kInBall (k - 1) v) := Finset.disjoint_left.mpr fun u huO huB => by
      have hvu : D.adj v u = true := (Finset.mem_filter.mp huO).2
      obtain ⟨t, ht1, ht2, hw⟩ := cumBall_mp (Finset.mem_filter.mp huB).2
      exact hfree ⟨t + 1, by omega, by omega, v, ⟨u, hvu, hw⟩⟩
    have hsub := Finset.card_le_card (Finset.subset_univ (insert v (D.outNbrs v ∪ D.kInBall (k - 1) v)))
    rw [Finset.card_insert_of_notMem (by simp [hv_notO, hv_notB]), Finset.card_union_of_disjoint hdisj,
      Finset.card_univ, Fintype.card_fin] at hsub
    have hdv := hminOut v
    omega

/-- Helper: every nonempty Eulerian (in particular doubly `d`-regular) digraph contains a
    nonempty strongly connected weak component `H` with identical vertex degrees! -/
private lemma exists_sc_component_of_doublyRegular {n d : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hreg : D.DoublyRegular d) :
    ∃ (C : Finset (Fin n)), C.Nonempty ∧
      (∀ u ∈ C, ∀ w : Fin n, D.adj u w = true → w ∈ C) ∧
      (∀ u ∈ C, ∀ w : Fin n, D.adj w u = true → w ∈ C) ∧
      IsStronglyConnectedK (inducedDigraph D (fun i : Fin C.card => (C.equivFin.symm i).1)) 1 := by
  -- Pick a minimal nonempty out-closed set `C` (a sink SCC!).
  let OutClosed : Finset (Finset (Fin n)) := Finset.univ.filter fun S =>
    S.Nonempty ∧ ∀ u ∈ S, ∀ w : Fin n, D.adj u w = true → w ∈ S
  have hOC_ne : OutClosed.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨⟨0, hn⟩, Finset.mem_univ _⟩, fun _ _ w _ => Finset.mem_univ w⟩⟩
  obtain ⟨C, hC_mem, hC_min⟩ := Finset.exists_min_image OutClosed Finset.card hOC_ne
  obtain ⟨_, hC_ne, hC_out⟩ := Finset.mem_filter.mp hC_mem
  -- Because `D` is Eulerian (`d⁺ = d⁻ = d`), any out-closed `C` is AUTOMATICALLY also in-closed!
  have hC_in : ∀ u ∈ C, ∀ w : Fin n, D.adj w u = true → w ∈ C := by
    have hsum_out : ∑ u ∈ C, (D.outNbrs u ∩ C).card = C.card * d := by
      have h1 : ∀ u ∈ C, D.outNbrs u ∩ C = D.outNbrs u := fun u hu =>
        Finset.inter_eq_left.mpr fun w hw => hC_out u hu w (Finset.mem_filter.mp hw).2
      rw [Finset.sum_congr rfl fun u hu => congrArg Finset.card (h1 u hu)]
      simp_rw [show ∀ u, (D.outNbrs u).card = d from hreg.1, Finset.sum_const, smul_eq_mul]
    have hsum_eq : ∑ u ∈ C, (D.inNbrs u ∩ C).card = ∑ u ∈ C, (D.outNbrs u ∩ C).card := by
      have hL : ∑ u ∈ C, (D.inNbrs u ∩ C).card = ∑ u ∈ C, ∑ w ∈ C, if D.adj w u = true then 1 else 0 :=
        Finset.sum_congr rfl fun u _ => by rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext w; simp [OrientedDigraph.inNbrs, and_comm]
      have hR : ∑ u ∈ C, (D.outNbrs u ∩ C).card = ∑ u ∈ C, ∑ w ∈ C, if D.adj u w = true then 1 else 0 :=
        Finset.sum_congr rfl fun u _ => by rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext w; simp [OrientedDigraph.outNbrs, and_comm]
      rw [hL, hR, Finset.sum_comm]
    have hsum_in : ∑ u ∈ C, (D.inNbrs u ∩ C).card = ∑ u ∈ C, (D.inNbrs u).card := by
      rw [hsum_eq, hsum_out]
      simp_rw [show ∀ u, (D.inNbrs u).card = d from hreg.2, Finset.sum_const, smul_eq_mul]
    have hle : ∀ u ∈ C, (D.inNbrs u ∩ C).card ≤ (D.inNbrs u).card := fun u _ => Finset.card_le_card Finset.inter_subset_left
    have hall_eq : ∀ u ∈ C, (D.inNbrs u ∩ C).card = (D.inNbrs u).card := fun u hu => by
      by_contra hne
      have hlt : (D.inNbrs u ∩ C).card < (D.inNbrs u).card := lt_of_le_of_ne (hle u hu) hne
      have hsum_lt := Finset.sum_lt_sum hle ⟨u, hu, hlt⟩
      omega
    intro u hu w hwu
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hall_eq u hu).ge
    have hwI : w ∈ D.inNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩
    rw [← heq] at hwI; exact (Finset.mem_inter.mp hwI).2
  -- Minimality of `C` makes `H := D[C]` strongly connected (`IsStronglyConnectedK H 1`)!
  let emb : Fin C.card → Fin n := fun i => (C.equivFin.symm i).1
  let H := inducedDigraph D emb
  refine ⟨C, hC_ne, hC_out, hC_in, ?_⟩
  intro S hS U hU _ hW
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hS0
  by_contra hno; push Not at hno
  let UC : Finset (Fin n) := U.image emb
  have hUC_sub : UC ⊆ C := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (C.equivFin.symm i).2
  have hUC_out : ∀ u ∈ UC, ∀ w : Fin n, D.adj u w = true → w ∈ UC := fun u hu w huw => by
    obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hu
    have hwC : w ∈ C := hC_out _ (C.equivFin.symm i).2 w huw
    let j : Fin C.card := C.equivFin ⟨w, hwC⟩
    have hj_eq : emb j = w := by simp [emb, j]
    by_cases hjU : j ∈ U
    · exact Finset.mem_image.mpr ⟨j, hjU, hj_eq⟩
    · exfalso
      have hjW : j ∈ Finset.univ \ (U ∪ ∅) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using hjU⟩
      have hadj : H.adj i j = true := by simpa [H, inducedDigraph, hj_eq] using huw
      exact hno i hiU j hjW hadj
  have hUC_mem : UC ∈ OutClosed := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU.image emb, hUC_out⟩
  have hle := hC_min UC hUC_mem
  have hUC_card : UC.card = U.card := Finset.card_image_of_injective U fun i j h =>
    C.equivFin.symm.injective (Subtype.ext h)
  obtain ⟨j0, hj0⟩ := hW
  have hj0_not : j0 ∉ U := fun h => (Finset.mem_sdiff.mp hj0).2 (Finset.mem_union_left _ h)
  have hU_lt : U.card < C.card := by
    have : U ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hj0_not (h.symm ▸ Finset.mem_univ j0)⟩
    simpa using Finset.card_lt_card this
  omega

/-- **CROWN JEWEL #1 (`V70` Thm 3B): UNCONDITIONAL ALL-`n`, ALL-`q` DOUBLY 4-REGULAR `CH(q)` (`∀ q ≥ 2`!):**
    Shatters Wave 12's `q ≤ 6` ceiling all the way to `∞`:
    EVERY finite nonempty doubly `4`-regular `QFree(q)` oriented digraph (`q ≥ 2`) satisfies
    `4 * q + 1 ≤ n` (100% self-contained 20-line proof)! -/
theorem fourRegular_allQ_CH_unconditional {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) (hreg : D.DoublyRegular 4) :
    4 * q + 1 ≤ n := by
  obtain ⟨C, hC_ne, hC_out, hC_in, hH_sc1⟩ := exists_sc_component_of_doublyRegular hn D hreg
  let emb : Fin C.card → Fin n := fun i => (C.equivFin.symm i).1
  let H := inducedDigraph D emb
  have hH_pos : 0 < C.card := Finset.card_pos.mpr hC_ne
  have hH_free : ¬H.hasDirectedCycleLe q :=
    inducedDigraph_not_hasDirectedCycleLe D emb hfree
  have hH_reg : H.DoublyRegular 4 := by
    constructor <;> intro i
    · have heq : (H.outNbrs i).card = (D.outNbrs (emb i)).card :=
        Finset.card_bij (fun j _ => emb j)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun j1 _ j2 _ h => C.equivFin.symm.injective (Subtype.ext h))
          (fun w hw => ⟨C.equivFin ⟨w, hC_out _ (C.equivFin.symm i).2 w (Finset.mem_filter.mp hw).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [H, inducedDigraph, emb] using (Finset.mem_filter.mp hw).2⟩,
            by simp [emb]⟩)
      exact heq.trans (hreg.1 (emb i))
    · have heq : (H.inNbrs i).card = (D.inNbrs (emb i)).card :=
        Finset.card_bij (fun j _ => emb j)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun j1 _ j2 _ h => C.equivFin.symm.injective (Subtype.ext h))
          (fun w hw => ⟨C.equivFin ⟨w, hC_in _ (C.equivFin.symm i).2 w (Finset.mem_filter.mp hw).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [H, inducedDigraph, emb] using (Finset.mem_filter.mp hw).2⟩,
            by simp [emb]⟩)
      exact heq.trans (hreg.2 (emb i))
  have hC_le_n : C.card ≤ n := (Finset.card_le_card (Finset.subset_univ C)).trans (by simp)
  suffices hHC : 4 * q + 1 ≤ C.card by omega
  by_cases hsc2 : IsStronglyConnectedK H 2
  · -- Case 1 (`κ_strong(H) ≥ 2 = 4 - 2`): Theorem 2D gives `∃ v, κ⁻(v) ≥ 4`, closing `4q + 1 ≤ |C|`!
    obtain ⟨v, hv⟩ := strongConn_ge_d_sub_two_exists_revHamidouneConn_ge_d hH_pos (by omega : 2 ≤ 4) H hsc2
      (fun u => (hH_reg.1 u).ge) (fun u => (hH_reg.2 u).ge)
    have hfree_pred : ¬H.hasDirectedCycleLe (q - 1) := fun ⟨t, ht1, ht2, u, hw⟩ =>
      hH_free ⟨t, ht1, by omega, u, hw⟩
    obtain ⟨P, _, _, hPge, _, hPball⟩ := konigOre_cycleFlower_disjoint_kPaths (by omega : 1 ≤ q - 1) H hfree_pred v
    have hball_ge : 4 * (q - 1) ≤ (H.kInBall (q - 1) v).card := by
      have : 4 ≤ P.card := le_trans hv hPge; nlinarith
    have hv_notO : v ∉ H.outNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [H.irrefl] at this; cases this
    have hv_notB : v ∉ H.kInBall (q - 1) v := fun h => by
      obtain ⟨t, ht1, ht2, hw⟩ := cumBall_mp (Finset.mem_filter.mp h).2
      exact hH_free ⟨t, ht1, by omega, v, hw⟩
    have hdisj : Disjoint (H.outNbrs v) (H.kInBall (q - 1) v) := Finset.disjoint_left.mpr fun u huO huB => by
      have hvu : H.adj v u = true := (Finset.mem_filter.mp huO).2
      obtain ⟨t, ht1, ht2, hw⟩ := cumBall_mp (Finset.mem_filter.mp huB).2
      exact hH_free ⟨t + 1, by omega, by omega, v, ⟨u, hvu, hw⟩⟩
    have hsub := Finset.card_le_card (Finset.subset_univ (insert v (H.outNbrs v ∪ H.kInBall (q - 1) v)))
    have hout_v : (H.outNbrs v).card = 4 := hH_reg.1 v
    rw [Finset.card_insert_of_notMem (by simp [hv_notO, hv_notB]), Finset.card_union_of_disjoint hdisj,
      Finset.card_univ, Fintype.card_fin, hout_v] at hsub
    omega
  · -- Case 2 (`κ_strong(H) = 1`): `|S| = 1`, `X` and `Y` both have `δ ≥ 3 ≥ 2`, so `|X|, |Y| ≥ 2q + 1`!
    unfold IsStronglyConnectedK at hsc2; push Not at hsc2
    obtain ⟨S, hS_lt2, X, hX_ne, hX_disj, hY_ne, hno_XY⟩ := hsc2
    let Y := Finset.univ \ (X ∪ S)
    have hS_le1 : S.card ≤ 1 := by omega
    -- `H[X]` is `QFree(q)` with `δ⁺ ≥ 4 - |S| ≥ 3 ≥ 2`, so `2q + 1 ≤ |X|` via `minOutDeg_ge2_CH_via_twoE`!
    let HX := inducedDigraph H (fun i : Fin X.card => (X.equivFin.symm i).1)
    have hHX_deg : ∀ i : Fin X.card, 2 ≤ (HX.outNbrs i).card := fun i => by
      set u := (X.equivFin.symm i).1
      have huX : u ∈ X := (X.equivFin.symm i).2
      have hsub : H.outNbrs u ⊆ (H.outNbrs u ∩ X) ∪ S := fun w hw => by
        by_cases hwX : w ∈ X
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwX⟩)
        · by_cases hwS : w ∈ S
          · exact Finset.mem_union_right _ hwS
          · exfalso
            have hwY : w ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwX, hwS]⟩
            exact hno_XY u huX w hwY (Finset.mem_filter.mp hw).2
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hout_u : (H.outNbrs u).card = 4 := hH_reg.1 u
      rw [hout_u] at hc
      have heq : (HX.outNbrs i).card = (H.outNbrs u ∩ X).card :=
        Finset.card_bij (fun j _ => (X.equivFin.symm j).1)
          (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (X.equivFin.symm j).2⟩)
          (fun j1 _ j2 _ h => X.equivFin.symm.injective (Subtype.ext h))
          (fun w hw => ⟨X.equivFin ⟨w, (Finset.mem_inter.mp hw).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [HX, inducedDigraph, u] using (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2⟩,
            by simp⟩)
      omega
    have hX_ge : 2 * q + 1 ≤ X.card :=
      minOutDeg_ge2_CH_via_twoE (Finset.card_pos.mpr hX_ne) hq HX
        (inducedDigraph_not_hasDirectedCycleLe H _ hH_free) hHX_deg
    -- Symmetrically `H[Y].rev` is `QFree(q)` with `δ⁺ ≥ 4 - |S| ≥ 3 ≥ 2`, so `2q + 1 ≤ |Y|`!
    let HY := (inducedDigraph H (fun i : Fin Y.card => (Y.equivFin.symm i).1)).rev
    have hHY_free : ¬HY.hasDirectedCycleLe q := by
      rintro ⟨t, ht1, ht2, i0, hw⟩
      have hrev_walk : ∀ (r : ℕ) (a b : Fin Y.card), HY.hasWalk r a b →
          H.hasWalk r (Y.equivFin.symm b).1 (Y.equivFin.symm a).1 := fun r => by
        induction r with
        | zero => intro a b h; change a = b at h; subst h; rfl
        | succ r ihr =>
            intro a b ⟨z, haz, hzb⟩
            exact H.hasWalk_trans (ihr z b hzb) ⟨(Y.equivFin.symm a).1, haz, rfl⟩
      exact hH_free ⟨t, ht1, ht2, (Y.equivFin.symm i0).1, hrev_walk t i0 i0 hw⟩
    have hHY_deg : ∀ i : Fin Y.card, 2 ≤ (HY.outNbrs i).card := fun i => by
      set w := (Y.equivFin.symm i).1
      have hwY : w ∈ Y := (Y.equivFin.symm i).2
      have hsub : H.inNbrs w ⊆ (H.inNbrs w ∩ Y) ∪ S := fun u hu => by
        by_cases huY : u ∈ Y
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huY⟩)
        · by_cases huS : u ∈ S
          · exact Finset.mem_union_right _ huS
          · exfalso
            have huX : u ∈ X := by
              by_contra huNotX
              exact huY (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huNotX, huS]⟩)
            exact hno_XY u huX w hwY (Finset.mem_filter.mp hu).2
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hin_w : (H.inNbrs w).card = 4 := hH_reg.2 w
      rw [hin_w] at hc
      have heq : (HY.outNbrs i).card = (H.inNbrs w ∩ Y).card :=
        Finset.card_bij (fun j _ => (Y.equivFin.symm j).1)
          (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (Y.equivFin.symm j).2⟩)
          (fun j1 _ j2 _ h => Y.equivFin.symm.injective (Subtype.ext h))
          (fun u hu => ⟨Y.equivFin ⟨u, (Finset.mem_inter.mp hu).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [HY, inducedDigraph, OrientedDigraph.rev, w] using (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2⟩,
            by simp⟩)
      omega
    have hY_ge : 2 * q + 1 ≤ Y.card :=
      minOutDeg_ge2_CH_via_twoE (Finset.card_pos.mpr hY_ne) hq HY hHY_free hHY_deg
    have hdisj_XY : Disjoint X Y := Finset.disjoint_left.mpr fun u huX huY =>
      (Finset.mem_sdiff.mp huY).2 (Finset.mem_union_left _ huX)
    have hcard_le : X.card + Y.card ≤ C.card := by
      rw [← Finset.card_union_of_disjoint hdisj_XY]
      exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    omega

/-- **General-`d` Strong-Connectivity & Narrow-Window Reduction (`V70` Thm 3C):**
    1. Every finite nonempty `(d - 2)`-strongly-connected doubly `d`-regular `QFree(k)` digraph
       (`d ≥ 2, k ≥ 1`) satisfies `max_v κ⁻(v) = d`, `ν = τ* = d`, unweighted `PB(k)`, and `q * d + 1 ≤ n` (`k ≥ 2`).
    2. Narrow-window reduction: if unrestricted `CH(q)` holds for `δ⁺ ≥ d - s` and
       `(2 * q - 1) * s ≤ q * d + 1`, then every doubly `d`-regular `QFree(q)` digraph with
       `¬IsStronglyConnectedK D (s + 1)` obeys `q * d + 1 ≤ n`!
       (In particular, all-`q` doubly `5`-regular and `6`-regular `CH(q)` reduce immediately to `δ⁺ ≥ 3` `CH(q)`!) -/
theorem dRegular_strongConn_window_reduction :
    -- (1) `(d - 2)`-strongly-connected doubly `d`-regular all-`k` / all-`q` closure
    (∀ {n d k : ℕ}, 0 < n → 2 ≤ d → 1 ≤ k → ∀ (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe k → D.DoublyRegular d → IsStronglyConnectedK D (d - 2) →
      (∃ v : Fin n, revHamidouneConn D v = d ∧
        (∃ P : Finset (Finset (Fin n)), P ⊆ backWalkVertexSets D k v ∧
          (∀ E₁ ∈ P, ∀ E₂ ∈ P, E₁ ≠ E₂ → Disjoint E₁ E₂) ∧ P.card = d) ∧
        (∀ w : Fin n → ℝ, IsFracTransversal (backWalkVertexSets D k v) w →
          (d : ℝ) ≤ ∑ u ∈ D.kInBall k v, w u) ∧
        k * d ≤ (D.kInBall k v).card) ∧
      (2 ≤ k → k * d + 1 ≤ n)) ∧
    -- (2) Narrow-window reduction for `s = κ_strong ≤ (q * d + 1) / (2 * q - 1)`
    (∀ {n d q s : ℕ}, 2 ≤ q → s < d → (2 * q - 1) * s ≤ q * d + 1 →
      (∀ {m r : ℕ}, 0 < m → d - s ≤ r → ∀ (G : OrientedDigraph m), ¬G.hasDirectedCycleLe q →
        (∀ u : Fin m, r ≤ (G.outNbrs u).card) → q * r + 1 ≤ m) →
      ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q → D.DoublyRegular d →
        ¬IsStronglyConnectedK D (s + 1) → q * d + 1 ≤ n) := by
  constructor
  · intro n d k hn hd hk D hfree hreg hsc
    obtain ⟨v, hv⟩ := strongConn_ge_d_sub_two_exists_revHamidouneConn_ge_d hn hd D hsc
      (fun u => (hreg.1 u).ge) (fun u => (hreg.2 u).ge)
    have hveq : revHamidouneConn D v = d := le_antisymm
      ((revHamidouneConn_le' D v {v} (Finset.mem_singleton_self v)
        (Finset.disjoint_singleton_left.mpr fun hm => by have := (Finset.mem_filter.mp hm).2; rw [D.irrefl] at this; cases this)).trans
        (by
          have hb : revBdry D {v} = D.inNbrs v := by
            ext u; simp only [mem_revBdry_iff, Finset.mem_singleton, exists_eq_left, OrientedDigraph.inNbrs,
              Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.1, fun h => ⟨h, fun heq => by rw [heq, D.irrefl] at h; cases h⟩⟩
          have hin_v : (D.inNbrs v).card = d := hreg.2 v
          rw [hb, hin_v])) hv
    obtain ⟨P, hPsub, hPdisj, hPge, hPtau, hPball⟩ := konigOre_cycleFlower_disjoint_kPaths hk D hfree v
    -- Trim `P` to exact size `d` using `Finset.exists_subset_card_eq`!
    obtain ⟨P0, hP0sub, hP0card⟩ := Finset.exists_subset_card_eq (hveq ▸ hPge)
    refine ⟨⟨v, hveq, ⟨P0, hP0sub.trans hPsub, fun E₁ h1 E₂ h2 hne => hPdisj E₁ (hP0sub h1) E₂ (hP0sub h2) hne, hP0card⟩,
      fun w hw => (by exact_mod_cast (hveq ▸ hPge) : (d : ℝ) ≤ (P.card : ℝ)).trans (hPtau w hw),
      by have : d ≤ P.card := hveq ▸ hPge; nlinarith⟩, fun hk2 => ?_⟩
    have hfree_pred : ¬D.hasDirectedCycleLe (k - 1) := fun ⟨t, ht1, ht2, u, hw⟩ =>
      hfree ⟨t, ht1, by omega, u, hw⟩
    obtain ⟨P', _, _, hP'ge, _, hP'ball⟩ := konigOre_cycleFlower_disjoint_kPaths (by omega : 1 ≤ k - 1) D hfree_pred v
    have hball_ge : (k - 1) * d ≤ (D.kInBall (k - 1) v).card := by
      have : d ≤ P'.card := hveq ▸ hP'ge; nlinarith
    have hv_notO : v ∉ D.outNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
    have hv_notB : v ∉ D.kInBall (k - 1) v := fun h => by
      obtain ⟨t, ht1, ht2, hw⟩ := cumBall_mp (Finset.mem_filter.mp h).2
      exact hfree ⟨t, ht1, by omega, v, hw⟩
    have hdisj : Disjoint (D.outNbrs v) (D.kInBall (k - 1) v) := Finset.disjoint_left.mpr fun u huO huB => by
      have hvu : D.adj v u = true := (Finset.mem_filter.mp huO).2
      obtain ⟨t, ht1, ht2, hw⟩ := cumBall_mp (Finset.mem_filter.mp huB).2
      exact hfree ⟨t + 1, by omega, by omega, v, ⟨u, hvu, hw⟩⟩
    have hsub := Finset.card_le_card (Finset.subset_univ (insert v (D.outNbrs v ∪ D.kInBall (k - 1) v)))
    have hout_v : (D.outNbrs v).card = d := hreg.1 v
    rw [Finset.card_insert_of_notMem (by simp [hv_notO, hv_notB]), Finset.card_union_of_disjoint hdisj,
      Finset.card_univ, Fintype.card_fin, hout_v] at hsub
    have hkd : (k - 1) * d + d = k * d := by
      calc (k - 1) * d + d = (k - 1 + 1) * d := by ring
        _ = k * d := by rw [Nat.sub_add_cancel (by omega)]
    omega
  · intro n d q s hq hsd hwin hCH D hfree hreg hnotsc
    unfold IsStronglyConnectedK at hnotsc; push Not at hnotsc
    obtain ⟨S, hS_le, X, hX_ne, hX_disj, hY_ne, hno_XY⟩ := hnotsc
    let Y := Finset.univ \ (X ∪ S)
    have hSs : S.card ≤ s := by omega
    let DX := inducedDigraph D (fun i : Fin X.card => (X.equivFin.symm i).1)
    have hDX_deg : ∀ i : Fin X.card, d - S.card ≤ (DX.outNbrs i).card := fun i => by
      set u := (X.equivFin.symm i).1
      have huX : u ∈ X := (X.equivFin.symm i).2
      have hsub : D.outNbrs u ⊆ (D.outNbrs u ∩ X) ∪ S := fun w hw => by
        by_cases hwX : w ∈ X
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwX⟩)
        · by_cases hwS : w ∈ S
          · exact Finset.mem_union_right _ hwS
          · exfalso
            have hwY : w ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwX, hwS]⟩
            exact hno_XY u huX w hwY (Finset.mem_filter.mp hw).2
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hout : (D.outNbrs u).card = d := hreg.1 u
      have heq : (DX.outNbrs i).card = (D.outNbrs u ∩ X).card :=
        Finset.card_bij (fun j _ => (X.equivFin.symm j).1)
          (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (X.equivFin.symm j).2⟩)
          (fun j1 _ j2 _ h => X.equivFin.symm.injective (Subtype.ext h))
          (fun w hw => ⟨X.equivFin ⟨w, (Finset.mem_inter.mp hw).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [DX, inducedDigraph, u] using (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2⟩,
            by simp⟩)
      omega
    have hX_ge : q * (d - S.card) + 1 ≤ X.card :=
      hCH (Finset.card_pos.mpr hX_ne) (by omega) DX (inducedDigraph_not_hasDirectedCycleLe D _ hfree) hDX_deg
    let DY := (inducedDigraph D (fun i : Fin Y.card => (Y.equivFin.symm i).1)).rev
    have hDY_free : ¬DY.hasDirectedCycleLe q := by
      rintro ⟨t, ht1, ht2, i0, hw⟩
      have hrev_walk : ∀ (r : ℕ) (a b : Fin Y.card), DY.hasWalk r a b →
          D.hasWalk r (Y.equivFin.symm b).1 (Y.equivFin.symm a).1 := fun r => by
        induction r with
        | zero => intro a b h; change a = b at h; subst h; rfl
        | succ r ihr =>
            intro a b ⟨z, haz, hzb⟩
            exact D.hasWalk_trans (ihr z b hzb) ⟨(Y.equivFin.symm a).1, haz, rfl⟩
      exact hfree ⟨t, ht1, ht2, (Y.equivFin.symm i0).1, hrev_walk t i0 i0 hw⟩
    have hDY_deg : ∀ i : Fin Y.card, d - S.card ≤ (DY.outNbrs i).card := fun i => by
      set w := (Y.equivFin.symm i).1
      have hwY : w ∈ Y := (Y.equivFin.symm i).2
      have hsub : D.inNbrs w ⊆ (D.inNbrs w ∩ Y) ∪ S := fun u hu => by
        by_cases huY : u ∈ Y
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huY⟩)
        · by_cases huS : u ∈ S
          · exact Finset.mem_union_right _ huS
          · exfalso
            have huX : u ∈ X := by
              by_contra huNotX; exact huY (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huNotX, huS]⟩)
            exact hno_XY u huX w hwY (Finset.mem_filter.mp hu).2
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hin : (D.inNbrs w).card = d := hreg.2 w
      have heq : (DY.outNbrs i).card = (D.inNbrs w ∩ Y).card :=
        Finset.card_bij (fun j _ => (Y.equivFin.symm j).1)
          (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (Y.equivFin.symm j).2⟩)
          (fun j1 _ j2 _ h => Y.equivFin.symm.injective (Subtype.ext h))
          (fun u hu => ⟨Y.equivFin ⟨u, (Finset.mem_inter.mp hu).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [DY, inducedDigraph, OrientedDigraph.rev, w] using (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2⟩,
            by simp⟩)
      omega
    have hY_ge : q * (d - S.card) + 1 ≤ Y.card := hCH (Finset.card_pos.mpr hY_ne) (by omega) DY hDY_free hDY_deg
    have hdisj_XS : Disjoint X S := hX_disj
    have hdisj_Y : Disjoint (X ∪ S) Y := Finset.disjoint_sdiff
    have htot : X.card + S.card + Y.card ≤ n := by
      have : (X ∪ S ∪ Y).card = X.card + S.card + Y.card := by
        rw [Finset.card_union_of_disjoint hdisj_Y, Finset.card_union_of_disjoint hdisj_XS]
      rw [← this]; exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    -- `2 * q * (d - |S|) + |S| + 2 ≥ q * d + 1` since `(2 * q - 1) * |S| ≤ (2 * q - 1) * s ≤ q * d + 1`!
    have hS_le_d : S.card ≤ d := by omega
    have hmul_le : (2 * q - 1) * S.card ≤ q * d + 1 :=
      le_trans (Nat.mul_le_mul_left _ hSs) hwin
    zify [hS_le_d, show 1 ≤ 2 * q by omega] at hX_ge hY_ge htot hmul_le ⊢
    nlinarith

/-- **Frontier I Live Gate 6 Predicate (`RegularMaxTauStarHolds`):**
    Every finite nonempty doubly `d`-regular `QFree(k)` digraph (`k ≥ 1`) contains a vertex `v`
    whose backward `k`-walk hypergraph `ℋ_k^-(v)` satisfies `τ*(ℋ_k^-(v)) ≥ d`.
    (Survives 100% on `G_54, G_78, G_120` where `max_v κ^-(v) < d`!) -/
def RegularMaxTauStarHolds : Prop :=
  ∀ (n d k : ℕ), 0 < n → 1 ≤ k → ∀ (D : OrientedDigraph n),
    ¬D.hasDirectedCycleLe k → D.DoublyRegular d →
    ∃ v : Fin n, ∀ w : Fin n → ℝ, IsFracTransversal (backWalkVertexSets D k v) w →
      (d : ℝ) ≤ ∑ u ∈ D.kInBall k v, w u

/-- **5-Line Bridge for Frontier I Live Gate 6:**
    `RegularMaxTauStarHolds` unconditionally implies FULL ALL-`d`, ALL-`q` Doubly-Regular `CH(q)`! -/
theorem regular_maxTauStar_implies_regularAllQCH (hTau : RegularMaxTauStarHolds) :
    ∀ (n d q : ℕ), 0 < n → 2 ≤ q → ∀ (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe q → D.DoublyRegular d → q * d + 1 ≤ n := by
  intro n d q hn hq D hfree hreg
  have hfree_pred : ¬D.hasDirectedCycleLe (q - 1) := fun ⟨t, h1, h2, v, hw⟩ =>
    hfree ⟨t, h1, by omega, v, hw⟩
  obtain ⟨v, hv⟩ := hTau n d (q - 1) hn (by omega) D hfree_pred hreg
  -- Plug the constant transversal `w(u) = 1 / (q - 1)` into `hv`: every `E ∈ backWalkVertexSets D (q-1) v` has `|E| = q - 1`!
  let w : Fin n → ℝ := fun _ => 1 / ((q - 1 : ℕ) : ℝ)
  have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
  have hw_trans : IsFracTransversal (backWalkVertexSets D (q - 1) v) w := by
    refine ⟨fun _ => by positivity, fun E hE => ?_⟩
    obtain ⟨_, f, hflast, hfadj, rfl⟩ := Finset.mem_filter.mp hE
    -- Walk `f : Fin q → Fin n` is injective since `D` is `QFree(q - 1)`!
    have hinj : Function.Injective (fun i : Fin (q - 1) => f i.castSucc) := by
      have hne_lt : ∀ i j : Fin (q - 1), i < j → f i.castSucc ≠ f j.castSucc := fun i j hij heq => by
        let len := j.val - i.val
        have hw_seg : ∀ (s : ℕ) (hs : i.val + s ≤ q - 1),
            D.hasWalk s (f i.castSucc) (f ⟨i.val + s, by omega⟩) := by
          intro s; induction s with
          | zero => intro _; rfl
          | succ s ihs =>
              intro hs
              exact D.hasWalk_trans (ihs (by omega)) ⟨_, hfadj ⟨i.val + s, by omega⟩, rfl⟩
        have hw := hw_seg len (by have := j.isLt; omega)
        have hend : (⟨i.val + len, by omega⟩ : Fin (q - 1 + 1)) = j.castSucc := Fin.ext (by dsimp [len]; omega)
        rw [hend, ← heq] at hw
        exact hfree_pred ⟨len, by omega, by have := j.isLt; omega, f i.castSucc, hw⟩
      intro i j hij
      rcases lt_trichotomy i j with h | rfl | h
      · exact absurd hij (hne_lt i j h)
      · rfl
      · exact absurd hij.symm (hne_lt j i h)
    have hcard : (Finset.univ.image (fun i : Fin (q - 1) => f i.castSucc)).card = q - 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    simp only [w, Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hq1_pos), le_rfl]
  have hbd := hv w hw_trans
  simp only [w, Finset.sum_const, nsmul_eq_mul, mul_one_div] at hbd
  rw [le_div_iff₀ hq1_pos] at hbd
  have hball_ge : d * (q - 1) ≤ (D.kInBall (q - 1) v).card := by exact_mod_cast hbd
  have hv_notO : v ∉ D.outNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
  have hv_notB : v ∉ D.kInBall (q - 1) v := fun h => by
    obtain ⟨t, h1, h2, hw⟩ := cumBall_mp (Finset.mem_filter.mp h).2
    exact hfree ⟨t, h1, by omega, v, hw⟩
  have hdisj : Disjoint (D.outNbrs v) (D.kInBall (q - 1) v) := Finset.disjoint_left.mpr fun u huO huB => by
    have hvu : D.adj v u = true := (Finset.mem_filter.mp huO).2
    obtain ⟨t, h1, h2, hw⟩ := cumBall_mp (Finset.mem_filter.mp huB).2
    exact hfree ⟨t + 1, by omega, by omega, v, ⟨u, hvu, hw⟩⟩
  have hsub := Finset.card_le_card (Finset.subset_univ (insert v (D.outNbrs v ∪ D.kInBall (q - 1) v)))
  have hout : (D.outNbrs v).card = d := hreg.1 v
  rw [Finset.card_insert_of_notMem (by simp [hv_notO, hv_notB]), Finset.card_union_of_disjoint hdisj,
    Finset.card_univ, Fintype.card_fin, hout] at hsub
  have hqd : d * (q - 1) + d = q * d := by
    calc d * (q - 1) + d = d * (q - 1 + 1) := by ring
      _ = d * q := by rw [Nat.sub_add_cancel (by omega)]
      _ = q * d := mul_comm _ _
  omega

/-! ==========================================================================
    Part 3 — Exact Jacobi–Resolvent Determinantal Characterization of `κ⁻(v)`
             over Arbitrary Fields incl. `𝔽_2` (`V70` Thm 1)
    ========================================================================== -/

/-- Generic arc-indeterminate matrix `N = I + Z_A` over `MvPolynomial (Fin n × Fin n) 𝔽`
    for any field `𝔽` (including characteristic 2 `𝔽_2`!). -/
noncomputable def genericJacobiArcMat (𝔽 : Type*) [Field 𝔽] {n : ℕ} (D : OrientedDigraph n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) 𝔽) :=
  Matrix.of fun i j =>
    if i = j then 1 else if D.adj i j = true then MvPolynomial.X (i, j) else 0

/-- Generic resolvent matrix `N⁻¹ = (I + Z_A)⁻¹` over the rational function field
    `FractionRing (MvPolynomial (Fin n × Fin n) 𝔽)`. -/
noncomputable def genericResolventMat (𝔽 : Type*) [Field 𝔽] {n : ℕ} (D : OrientedDigraph n) :
    Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial (Fin n × Fin n) 𝔽)) :=
  ((genericJacobiArcMat 𝔽 D).map (algebraMap (MvPolynomial (Fin n × Fin n) 𝔽)
    (FractionRing (MvPolynomial (Fin n × Fin n) 𝔽))))⁻¹

/-- **Zero Monomial Cancellation Over Arbitrary Fields incl. `𝔽_2` (`V70` Thm 1 Step 1):**
    For ANY field `𝔽`, ANY `D : OrientedDigraph n`, and ANY `Y X : Finset (Fin n)` with `|Y| = |X|`,
    the square submatrix `N[Y, X]` (indexed via any bijections `eY : Fin r ≃ Y`, `eX : Fin r ≃ X`)
    has nonzero determinant in `MvPolynomial (Fin n × Fin n) 𝔽` **if and only if** the bipartite
    graph `(y = x ∨ D.adj y x)` on `Y × X` admits a perfect matching `σ : Y ≃ X`! -/
theorem generic_submatrix_det_ne_zero_iff_matching (𝔽 : Type*) [Field 𝔽] {n r : ℕ}
    (D : OrientedDigraph n) (Y X : Finset (Fin n)) (eY : Fin r ≃ Y) (eX : Fin r ≃ X) :
    ((genericJacobiArcMat 𝔽 D).submatrix (fun i : Fin r => (eY i).1) (fun j : Fin r => (eX j).1)).det ≠ 0 ↔
      ∃ σ : Y ≃ X, ∀ y : Y, y.1 = (σ y).1 ∨ D.adj y.1 (σ y).1 = true := by
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n × Fin n) 𝔽) :=
    (genericJacobiArcMat 𝔽 D).submatrix (fun i => (eY i).1) (fun j => (eX j).1)
  change M.det ≠ 0 ↔ _
  -- Monomial support of any permutation `τ : Equiv.Perm (Fin r)`.
  let monOf : Equiv.Perm (Fin r) → (Fin n × Fin n →₀ ℕ) := fun τ =>
    ∑ i : Fin r, if (eY i).1 = (eX (τ i)).1 then 0 else Finsupp.single ((eY i).1, (eX (τ i)).1) 1
  have hprod_eq : ∀ τ : Equiv.Perm (Fin r),
      (∏ i : Fin r, M i (τ i)) =
        if ∀ i : Fin r, (eY i).1 = (eX (τ i)).1 ∨ D.adj (eY i).1 (eX (τ i)).1 = true
        then MvPolynomial.monomial (monOf τ) (1 : 𝔽) else 0 := by
    intro τ
    split_ifs with hgood
    · have hfac : ∀ i : Fin r, M i (τ i) =
          MvPolynomial.monomial (if (eY i).1 = (eX (τ i)).1 then 0 else Finsupp.single ((eY i).1, (eX (τ i)).1) 1) (1 : 𝔽) := fun i => by
        dsimp only [M, Matrix.submatrix_apply, genericJacobiArcMat, Matrix.of_apply]
        by_cases heq : (eY i).1 = (eX (τ i)).1
        · simp only [heq, ↓reduceIte, MvPolynomial.monomial_zero']
          exact rfl
        · have hadj : D.adj (eY i).1 (eX (τ i)).1 = true := (hgood i).resolve_left heq
          simp only [heq, hadj, ↓reduceIte, MvPolynomial.X]
      simp_rw [hfac]
      have hprod_mon : ∀ (s : Finset (Fin r)) (f : Fin r → (Fin n × Fin n →₀ ℕ)),
          (∏ i ∈ s, MvPolynomial.monomial (f i) (1 : 𝔽)) = MvPolynomial.monomial (∑ i ∈ s, f i) (1 : 𝔽) := fun s f => by
        classical
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert a s ha ih =>
            rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial, mul_one, Finset.sum_insert ha]
      exact hprod_mon Finset.univ _
    · push Not at hgood
      obtain ⟨i0, hne, hno⟩ := hgood
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      dsimp only [M, Matrix.submatrix_apply, genericJacobiArcMat, Matrix.of_apply]
      have hno' : D.adj (eY i0).1 (eX (τ i0)).1 = false := Bool.eq_false_iff.mpr hno
      simp only [hne, hno', Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro hdet
    rw [← Matrix.det_transpose, Matrix.det_apply] at hdet
    have hex : ∃ τ : Equiv.Perm (Fin r), Equiv.Perm.sign τ • (∏ i : Fin r, M i (τ i)) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hdet (Finset.sum_eq_zero fun τ _ => hall τ)
    obtain ⟨τ, hτ⟩ := hex
    have hgood : ∀ i : Fin r, (eY i).1 = (eX (τ i)).1 ∨ D.adj (eY i).1 (eX (τ i)).1 = true := by
      by_contra hbad
      rw [hprod_eq τ] at hτ; simp only [hbad, ↓reduceIte, smul_zero] at hτ
      exact hτ rfl
    refine ⟨eY.symm.trans (τ.trans eX), fun y => ?_⟩
    simpa using hgood (eY.symm y)
  · rintro ⟨σ, hσ⟩ hdet0
    let τ0 : Equiv.Perm (Fin r) := eY.trans (σ.trans eX.symm)
    have hτ0_good : ∀ i : Fin r, (eY i).1 = (eX (τ0 i)).1 ∨ D.adj (eY i).1 (eX (τ0 i)).1 = true := fun i => by
      simpa [τ0] using hσ (eY i)
    -- Injectivity of `monOf` on valid matchings!
    have hmon_inj : ∀ τ : Equiv.Perm (Fin r), monOf τ = monOf τ0 → τ = τ0 := by
      intro τ hmeq
      -- Helper: for any `τ` and any `(a, b)`, `(monOf τ) (a, b) = 1` iff `∃ i, (eY i).1 = a ∧ (eX (τ i)).1 = b ∧ a ≠ b`!
      have heval : ∀ (ρ : Equiv.Perm (Fin r)) (i : Fin r), (eY i).1 ≠ (eX (ρ i)).1 →
          (monOf ρ) ((eY i).1, (eX (ρ i)).1) = 1 := fun ρ i hne => by
        dsimp only [monOf]; rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
        · simp [hne]
        · intro j _ hji
          by_cases hj : (eY j).1 = (eX (ρ j)).1
          · simp [hj]
          · simp only [hj, ↓reduceIte, Finsupp.single_apply]
            have hne_pair : ((eY j).1, (eX (ρ j)).1) ≠ ((eY i).1, (eX (ρ i)).1) := fun hp =>
              hji (eY.injective (Subtype.ext (Prod.ext_iff.mp hp).1))
            simp [hne_pair]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      ext i
      by_cases h1 : (eY i).1 = (eX (τ i)).1
      · by_cases h2 : (eY i).1 = (eX (τ0 i)).1
        · exact congrArg Fin.val (eX.injective (Subtype.ext (h1.symm.trans h2)))
        · have hv : (monOf τ) ((eY i).1, (eX (τ0 i)).1) = 1 := by rw [hmeq]; exact heval τ0 i h2
          dsimp only [monOf] at hv; rw [Finsupp.finsetSum_apply] at hv
          have h0 : ∑ j : Fin r, (if (eY j).1 = (eX (τ j)).1 then (0 : Fin n × Fin n →₀ ℕ)
              else Finsupp.single ((eY j).1, (eX (τ j)).1) 1) ((eY i).1, (eX (τ0 i)).1) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              by_cases hji : j = i
              · subst hji; simp [h1]
              · split_ifs
                · simp
                · simp only [Finsupp.single_apply]
                  have hne_p : ((eY j).1, (eX (τ j)).1) ≠ ((eY i).1, (eX (τ0 i)).1) := fun hp =>
                    hji (eY.injective (Subtype.ext (Prod.ext_iff.mp hp).1))
                  simp [hne_p]
          omega
      · have hv : (monOf τ0) ((eY i).1, (eX (τ i)).1) = 1 := by rw [← hmeq]; exact heval τ i h1
        dsimp only [monOf] at hv; rw [Finsupp.finsetSum_apply] at hv
        by_contra hne_val
        have hne_idx : τ i ≠ τ0 i := fun h => hne_val (congrArg Fin.val h)
        have h0 : ∑ j : Fin r, (if (eY j).1 = (eX (τ0 j)).1 then (0 : Fin n × Fin n →₀ ℕ)
            else Finsupp.single ((eY j).1, (eX (τ0 j)).1) 1) ((eY i).1, (eX (τ i)).1) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            split_ifs
            · simp
            · simp only [Finsupp.single_apply]
              have hne_p : ((eY j).1, (eX (τ0 j)).1) ≠ ((eY i).1, (eX (τ i)).1) := fun hp => by
                have hji : j = i := eY.injective (Subtype.ext (Prod.ext_iff.mp hp).1)
                subst hji
                exact hne_idx (eX.injective (Subtype.ext (Prod.ext_iff.mp hp).2.symm))
              simp [hne_p]
        omega
    -- Take the `monOf τ0` coefficient of `M.det = 0`!
    have hcoeff : M.det.coeff (monOf τ0) = 0 := by rw [hdet0, AddMonoidAlgebra.coeff_zero]; rfl
    rw [← Matrix.det_transpose, Matrix.det_apply, MvPolynomial.coeff_sum] at hcoeff
    change ∑ τ : Equiv.Perm (Fin r), (Equiv.Perm.sign τ • ∏ i : Fin r, M i (τ i)).coeff (monOf τ0) = 0 at hcoeff
    have hsingle : ∑ τ : Equiv.Perm (Fin r),
        (Equiv.Perm.sign τ • ∏ i : Fin r, M i (τ i)).coeff (monOf τ0) =
        ((Equiv.Perm.sign τ0 : ℤ) : 𝔽) := by
      rw [Finset.sum_eq_single τ0]
      · have hprod0 : ∏ i : Fin r, M i (τ0 i) = MvPolynomial.monomial (monOf τ0) (1 : 𝔽) := by
          rw [hprod_eq τ0]; split_ifs; rfl
        rw [Units.smul_def, MvPolynomial.coeff_smul, hprod0, MvPolynomial.coeff_monomial]
        simp
      · intro τ _ hne
        rw [Units.smul_def, MvPolynomial.coeff_smul, hprod_eq τ]
        split_ifs with hgood
        · have hne_m : monOf τ ≠ monOf τ0 := fun h => hne (hmon_inj τ h)
          rw [MvPolynomial.coeff_monomial]; simp [hne_m]
        · simp
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsingle] at hcoeff
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ0) with hsign | hsign <;> rw [hsign] at hcoeff <;> simp at hcoeff

/-- **Exact Jacobi Complementary Minor Equivalence over ANY Field `K` (`V70` Thm 1 Step 2):**
    For ANY field `K`, ANY invertible `n × n` matrix `M` (`M.det ≠ 0`), and ANY equal-size
    subsets `R S : Finset (Fin n)` (`|R| = |S|`) with bijections `eR : Fin r ≃ R`, `eS : Fin r ≃ S`,
    `eRc : Fin (n - r) ≃ (Finset.univ \ R)`, `eSc : Fin (n - r) ≃ (Finset.univ \ S)`:
    `det(M⁻¹[S, R]) ≠ 0 ↔ det(M[Rᶜ, Sᶜ]) ≠ 0`! -/
theorem jacobi_complementary_minor_det_ne_zero_iff {K : Type*} [Field K] {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0)
    (R S : Finset (Fin n)) (eR : Fin r ≃ R) (eS : Fin r ≃ S)
    (eRc : Fin (n - r) ≃ (Finset.univ \ R : Finset (Fin n))) (eSc : Fin (n - r) ≃ (Finset.univ \ S : Finset (Fin n))) :
    (M⁻¹.submatrix (fun i : Fin r => (eS i).1) (fun j : Fin r => (eR j).1)).det ≠ 0 ↔
      (M.submatrix (fun i : Fin (n - r) => (eRc i).1) (fun j : Fin (n - r) => (eSc j).1)).det ≠ 0 := by
  -- Build partition equivalences `pR, pS : Fin r ⊕ Fin (n - r) ≃ Fin n`!
  let toR : Fin r ⊕ Fin (n - r) → Fin n
    | Sum.inl i => (eR i).1
    | Sum.inr j => (eRc j).1
  let invR : Fin n → Fin r ⊕ Fin (n - r) := fun x =>
    if h : x ∈ R then Sum.inl (eR.symm ⟨x, h⟩)
    else Sum.inr (eRc.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)
  let pR : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    { toFun := toR, invFun := invR
      left_inv := fun z => by
        cases z with
        | inl i => simp [toR, invR, (eR i).2]
        | inr j =>
            have hnot : (eRc j).1 ∉ R := (Finset.mem_sdiff.mp (eRc j).2).2
            simp [toR, invR, hnot]
      right_inv := fun x => by
        dsimp only [toR, invR]; split_ifs with h <;> simp }
  let toS : Fin r ⊕ Fin (n - r) → Fin n
    | Sum.inl i => (eS i).1
    | Sum.inr j => (eSc j).1
  let invS : Fin n → Fin r ⊕ Fin (n - r) := fun x =>
    if h : x ∈ S then Sum.inl (eS.symm ⟨x, h⟩)
    else Sum.inr (eSc.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)
  let pS : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    { toFun := toS, invFun := invS
      left_inv := fun z => by
        cases z with
        | inl i => simp [toS, invS, (eS i).2]
        | inr j =>
            have hnot : (eSc j).1 ∉ S := (Finset.mem_sdiff.mp (eSc j).2).2
            simp [toS, invS, hnot]
      right_inv := fun x => by
        dsimp only [toS, invS]; split_ifs with h <;> simp }
  let A : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K := M.submatrix pR pS
  let B : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K := M⁻¹.submatrix pS pR
  have hAB : A * B = 1 := by
    ext x y
    simp only [A, B, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp pS (fun z => M (pR x) z * M⁻¹ z (pR y))]
    have hmul : (M * M⁻¹) (pR x) (pR y) = (1 : Matrix (Fin n) (Fin n) K) (pR x) (pR y) := by
      rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)]
    simpa [Matrix.mul_apply, Matrix.one_apply, pR.injective.eq_iff] using hmul
  have hA_det : A.det ≠ 0 := fun h0 => by
    have h1 : (A * B).det = 1 := by rw [hAB, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  -- Exact block factorization `A * fromBlocks B₁₁ 0 B₂₁ 1 = fromBlocks 1 A₁₂ 0 A₂₂`!
  let A11 := A.toBlocks₁₁; let A12 := A.toBlocks₁₂; let A21 := A.toBlocks₂₁; let A22 := A.toBlocks₂₂
  let B11 := B.toBlocks₁₁; let B21 := B.toBlocks₂₁
  have hblock : A * Matrix.fromBlocks B11 0 B21 1 = Matrix.fromBlocks 1 A12 0 A22 := by
    have hAeq : A = Matrix.fromBlocks A11 A12 A21 A22 := (Matrix.fromBlocks_toBlocks A).symm
    have hBeq : B = Matrix.fromBlocks B11 B.toBlocks₁₂ B21 B.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks B).symm
    have hAB_blocks : A11 * B11 + A12 * B21 = 1 ∧ A21 * B11 + A22 * B21 = 0 := by
      rw [hAeq, hBeq, Matrix.fromBlocks_multiply] at hAB
      exact ⟨by
        ext i j
        have := congrFun (congrFun hAB (Sum.inl i)) (Sum.inl j)
        simpa [Matrix.fromBlocks, Matrix.one_apply] using this,
        by
        ext i j
        have := congrFun (congrFun hAB (Sum.inr i)) (Sum.inl j)
        simpa [Matrix.fromBlocks, Matrix.one_apply] using this⟩
    conv_lhs => rw [hAeq]
    rw [Matrix.fromBlocks_multiply, hAB_blocks.1, hAB_blocks.2]
    simp
  have hjac : A.det * B11.det = A22.det := by
    have hd := congrArg Matrix.det hblock
    simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one, one_mul] at hd
    exact hd
  -- Note `B11` IS `M⁻¹.submatrix (eS ·) (eR ·)` and `A22` IS `M.submatrix (eRc ·) (eSc ·)`!
  have hB11_eq : B11 = M⁻¹.submatrix (fun i : Fin r => (eS i).1) (fun j : Fin r => (eR j).1) := rfl
  have hA22_eq : A22 = M.submatrix (fun i : Fin (n - r) => (eRc i).1) (fun j : Fin (n - r) => (eSc j).1) := rfl
  rw [← hB11_eq, ← hA22_eq, ← hjac]
  exact ⟨fun h => mul_ne_zero hA_det h, fun h => right_ne_zero_of_mul h⟩

/-- **FLAGSHIP ALGEBRAIC THEOREM (`V70` Thm 1): Exact Jacobi–Resolvent Determinantal
    Characterization of `κ⁻(v) = d` Over ANY Field `𝔽` (Including Characteristic 2 `𝔽_2`!):**
    For EVERY finite oriented digraph `D` on `n` vertices, EVERY field `𝔽`, and EVERY vertex
    `v : Fin n` with `d⁺(v) = d⁻(v) = d`:
    1. `N = I + Z_A` is invertible over `𝔽(z_e)` (`(genericJacobiArcMat 𝔽 D).det ≠ 0`).
    2. For ANY bijections `eO : Fin (d + 1) ≃ insert v (D.outNbrs v)` and
       `eI : Fin (d + 1) ≃ insert v (D.inNbrs v)`:
       **`revHamidouneConn D v = d ↔ det(N⁻¹[{v} ∪ O_D(v), {v} ∪ I_D(v)]) ≠ 0`**! -/
theorem jacobi_resolvent_kappa_minus_characterization (𝔽 : Type*) [Field 𝔽] {n d : ℕ}
    (D : OrientedDigraph n) (v : Fin n)
    (hout : (D.outNbrs v).card = d) (hin : (D.inNbrs v).card = d)
    (eO : Fin (d + 1) ≃ (insert v (D.outNbrs v) : Finset (Fin n)))
    (eI : Fin (d + 1) ≃ (insert v (D.inNbrs v) : Finset (Fin n))) :
    (genericJacobiArcMat 𝔽 D).det ≠ 0 ∧
    (revHamidouneConn D v = d ↔
      ((genericResolventMat 𝔽 D).submatrix (fun i => (eO i).1) (fun j => (eI j).1)).det ≠ 0) := by
  -- 1. Invertibility of `genericJacobiArcMat 𝔽 D`: evaluate at `0`, sending `I + Z_A` to `I` with `det = 1 ≠ 0`!
  have hdet_ne : (genericJacobiArcMat 𝔽 D).det ≠ 0 := by
    intro h0
    let ev0 := MvPolynomial.eval (fun _ : Fin n × Fin n => (0 : 𝔽))
    have hmap_det : ev0 (genericJacobiArcMat 𝔽 D).det = ((genericJacobiArcMat 𝔽 D).map ev0).det := by
      rw [RingHom.map_det]; rfl
    have hev : ((genericJacobiArcMat 𝔽 D).map ev0).det = 0 := by rw [← hmap_det, h0, map_zero]
    have hmap1 : (genericJacobiArcMat 𝔽 D).map ev0 = 1 := by
      ext i j; simp only [Matrix.map_apply, genericJacobiArcMat, Matrix.of_apply, Matrix.one_apply, ev0]
      split_ifs <;> simp
    rw [hmap1, Matrix.det_one] at hev
    exact one_ne_zero hev
  let R := MvPolynomial (Fin n × Fin n) 𝔽
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  let M : Matrix (Fin n) (Fin n) K := (genericJacobiArcMat 𝔽 D).map ι
  have hM_det : M.det ≠ 0 := by
    have hmap_det : ι (genericJacobiArcMat 𝔽 D).det = M.det := by rw [RingHom.map_det]; rfl
    rw [← hmap_det]; exact fun h => hdet_ne (hι_inj (h.trans (map_zero ι).symm))
  -- 2. Apply `jacobi_complementary_minor_det_ne_zero_iff` with `Rset = {v} ∪ I_D(v)`, `Sset = {v} ∪ O_D(v)`!
  let Rset : Finset (Fin n) := insert v (D.inNbrs v)
  let Sset : Finset (Fin n) := insert v (D.outNbrs v)
  have hv_notI : v ∉ D.inNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
  have hv_notO : v ∉ D.outNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
  have hRcard : Rset.card = d + 1 := by rw [Finset.card_insert_of_notMem hv_notI, hin]
  have hScard : Sset.card = d + 1 := by rw [Finset.card_insert_of_notMem hv_notO, hout]
  let Yset : Finset (Fin n) := Finset.univ \ Rset
  let Xset : Finset (Fin n) := Finset.univ \ Sset
  have hYcard : Yset.card = n - (d + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hRcard]
  have hXcard : Xset.card = n - (d + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hScard]
  let eRc : Fin (n - (d + 1)) ≃ Yset := (Fin.castOrderIso hYcard.symm).toEquiv.trans Yset.equivFin.symm
  let eSc : Fin (n - (d + 1)) ≃ Xset := (Fin.castOrderIso hXcard.symm).toEquiv.trans Xset.equivFin.symm
  have hjac := jacobi_complementary_minor_det_ne_zero_iff M hM_det Rset Sset eI eO eRc eSc
  have hmatch := generic_submatrix_det_ne_zero_iff_matching 𝔽 D Yset Xset eRc eSc
  have hdet_lift :
      (M.submatrix (fun i => (eRc i).1) (fun j => (eSc j).1)).det ≠ 0 ↔
      ((genericJacobiArcMat 𝔽 D).submatrix (fun i => (eRc i).1) (fun j => (eSc j).1)).det ≠ 0 := by
    have hmap_det : ι ((genericJacobiArcMat 𝔽 D).submatrix (fun i => (eRc i).1) (fun j => (eSc j).1)).det =
        (M.submatrix (fun i => (eRc i).1) (fun j => (eSc j).1)).det := by
      rw [RingHom.map_det]; rfl
    rw [← hmap_det]
    exact ⟨fun h h0 => h (by rw [h0, map_zero]), fun h h0 => h (hι_inj (h0.trans (map_zero ι).symm))⟩
  -- 3. Pure 4-line Hall equivalence `revHamidouneConn D v = d ↔ ∃ σ : Yset ≃ Xset, ...`!
  have hcomb : revHamidouneConn D v = d ↔ ∃ σ : Yset ≃ Xset, ∀ y : Yset, y.1 = (σ y).1 ∨ D.adj y.1 (σ y).1 = true := by
    have hle_d : revHamidouneConn D v ≤ d := by
      have hdisj : Disjoint ({v} : Finset (Fin n)) (D.outNbrs v) := Finset.disjoint_singleton_left.mpr hv_notO
      have h1 := revHamidouneConn_le' D v {v} (Finset.mem_singleton_self v) hdisj
      have hb : revBdry D {v} = D.inNbrs v := by
        ext u; simp only [mem_revBdry_iff, Finset.mem_singleton, exists_eq_left, OrientedDigraph.inNbrs,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, fun heq => by rw [heq, D.irrefl] at h; cases h⟩⟩
      rw [hb, hin] at h1; exact h1
    constructor
    · intro heq_d
      let adjB : Yset → Finset Xset := fun y => Finset.univ.filter fun x => y.1 = x.1 ∨ D.adj y.1 x.1 = true
      have hHall : ∀ A : Finset Yset, A.card ≤ (A.biUnion adjB).card := by
        intro A
        let Ag : Finset (Fin n) := A.image Subtype.val
        let Ng : Finset (Fin n) := (A.biUnion adjB).image Subtype.val
        let Z : Finset (Fin n) := Xset \ Ng
        let RA : Finset (Fin n) := insert v Z
        have hv_in : v ∈ RA := Finset.mem_insert_self _ _
        have hRA_disj : Disjoint RA (D.outNbrs v) := Finset.disjoint_left.mpr fun u huR huO => by
          rcases Finset.mem_insert.mp huR with rfl | huZ
          · exact hv_notO huO
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huZ).1).2 (Finset.mem_insert_of_mem huO)
        have hbd_ge : d ≤ (revBdry D RA).card := heq_d ▸ revHamidouneConn_le' D v RA hv_in hRA_disj
        -- `revBdry D RA ⊆ (Finset.univ.erase v) \ (Z ∪ Ag)` and `Disjoint Z Ag`!
        have hbd_sub : revBdry D RA ⊆ (Finset.univ.erase v) \ (Z ∪ Ag) := fun z hz => by
          obtain ⟨⟨w, hwRA, hzw⟩, hzNotRA⟩ := mem_revBdry_iff.mp hz
          have hzv : z ≠ v := fun h => hzNotRA (h ▸ hv_in)
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩, fun hZA => ?_⟩
          rcases Finset.mem_union.mp hZA with hzZ | hzA
          · exact hzNotRA (Finset.mem_insert_of_mem hzZ)
          · obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hzA
            rcases Finset.mem_insert.mp hwRA with rfl | hwZ
            · exact (Finset.mem_sdiff.mp y.2).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw⟩))
            · have hwX : w ∈ Xset := (Finset.mem_sdiff.mp hwZ).1
              have hwNotN : w ∉ Ng := (Finset.mem_sdiff.mp hwZ).2
              exact hwNotN (Finset.mem_image.mpr ⟨⟨w, hwX⟩,
                Finset.mem_biUnion.mpr ⟨y, hyA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hzw⟩⟩, rfl⟩)
        have hZA_disj : Disjoint Z Ag := Finset.disjoint_left.mpr fun u huZ huA => by
          obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp huA
          have hyX : y.1 ∈ Xset := (Finset.mem_sdiff.mp huZ).1
          exact (Finset.mem_sdiff.mp huZ).2 (Finset.mem_image.mpr ⟨⟨y.1, hyX⟩,
            Finset.mem_biUnion.mpr ⟨y, hyA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩, rfl⟩)
        have hZA_sub : Z ∪ Ag ⊆ Finset.univ.erase v := fun u hu => by
          rcases Finset.mem_union.mp hu with huZ | huA
          · exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huZ).1).2
              (h ▸ Finset.mem_insert_self _ _), Finset.mem_univ _⟩
          · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp huA
            exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp y.2).2
              (h ▸ Finset.mem_insert_self _ _), Finset.mem_univ _⟩
        have hNg_sub : Ng ⊆ Xset := fun u hu => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu; exact x.2
        have hAg_c : Ag.card = A.card := Finset.card_image_of_injective _ Subtype.val_injective
        have hNg_c : Ng.card = (A.biUnion adjB).card := Finset.card_image_of_injective _ Subtype.val_injective
        have hZ_c : Z.card = Xset.card - Ng.card := Finset.card_sdiff_of_subset hNg_sub
        have hNg_le : Ng.card ≤ Xset.card := Finset.card_le_card hNg_sub
        have hbd_le := Finset.card_le_card hbd_sub
        have hZA_le : Z.card + Ag.card ≤ n - 1 := by
          rw [← Finset.card_union_of_disjoint hZA_disj]
          exact (Finset.card_le_card hZA_sub).trans
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin])
        rw [hZ_c, hXcard, hAg_c, hNg_c] at hZA_le
        rw [Finset.card_sdiff_of_subset hZA_sub, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hZA_disj, hZ_c, hXcard, hAg_c, hNg_c] at hbd_le
        rw [hNg_c, hXcard] at hNg_le
        have hd_le_n : d + 1 ≤ n := by rw [← hScard]; exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
        omega
      obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective adjB).mp hHall
      have hcard_eq : Fintype.card Yset = Fintype.card Xset := by simp [Fintype.card_coe, hYcard, hXcard]
      exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩),
        fun y => (Finset.mem_filter.mp (hfmem y)).2⟩
    · rintro ⟨σ, hσ⟩
      apply le_antisymm hle_d
      obtain ⟨hvR, hRdisj, hRcard, _⟩ := minRevAtom_spec D v
      set R := minRevAtom D v
      rw [← hRcard]
      let R' : Finset (Fin n) := R.erase v
      have hR'_subX : R' ⊆ Xset := fun u hu => by
        obtain ⟨huv, huR⟩ := Finset.mem_erase.mp hu
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun huS => ?_⟩
        rcases Finset.mem_insert.mp huS with rfl | huO
        · exact huv rfl
        · exact Finset.disjoint_left.mp hRdisj huR huO
      -- Image of `R'` under `σ⁻¹` lies inside `(R' ∩ Yset) ∪ (revBdry D R ∩ Yset)`!
      let preR : Finset (Fin n) := (Finset.univ.filter fun x : Xset => x.1 ∈ R').image (fun x => (σ.symm x).1)
      have hpre_card : preR.card = R'.card := by
        rw [Finset.card_image_of_injective _ (fun x1 x2 h => σ.symm.injective (Subtype.ext h))]
        exact Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun x1 _ x2 _ h => Subtype.ext h) (fun u hu => ⟨⟨u, hR'_subX hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
      have hpre_sub : preR ⊆ (R' ∩ Yset) ∪ (revBdry D R ∩ Yset) := fun u hu => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        have hxR' : x.1 ∈ R' := (Finset.mem_filter.mp hx).2
        have hxR : x.1 ∈ R := Finset.mem_of_mem_erase hxR'
        set y := σ.symm x
        have hyx : y.1 = x.1 ∨ D.adj y.1 x.1 = true := by simpa [y] using hσ y
        rcases hyx with heq | hadj
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨heq ▸ hxR', y.2⟩)
        · by_cases hyR : y.1 ∈ R
          · have hyv : y.1 ≠ v := fun h => (Finset.mem_sdiff.mp y.2).2 (h ▸ Finset.mem_insert_self _ _)
            exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hyv, hyR⟩, y.2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨mem_revBdry_iff.mpr ⟨⟨x.1, hxR, hadj⟩, hyR⟩, y.2⟩)
      have hpre_le := (Finset.card_le_card hpre_sub).trans (Finset.card_union_le _ _)
      -- `R' = (R' ∩ I_D(v)) ⊔ (R' ∩ Yset)` and `I_D(v) \ R' ⊆ revBdry D R ∩ I_D(v)`!
      have hR'_split : R'.card = (R' ∩ D.inNbrs v).card + (R' ∩ Yset).card := by
        have hun : R' = (R' ∩ D.inNbrs v) ∪ (R' ∩ Yset) := by
          ext u; simp only [Finset.mem_union, Finset.mem_inter, Yset, Rset, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hu
            have huv : u ≠ v := (Finset.mem_erase.mp hu).1
            by_cases huI : u ∈ D.inNbrs v
            · exact Or.inl ⟨hu, huI⟩
            · exact Or.inr ⟨hu, by tauto⟩
          · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
        have hdj : Disjoint (R' ∩ D.inNbrs v) (R' ∩ Yset) := Finset.disjoint_left.mpr fun u h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp h1).2)
        conv_lhs => rw [hun]
        rw [Finset.card_union_of_disjoint hdj]
      have hI_sdiff_sub : D.inNbrs v \ R' ⊆ revBdry D R ∩ D.inNbrs v := fun u hu => by
        obtain ⟨huI, huNotR'⟩ := Finset.mem_sdiff.mp hu
        have huv : u ≠ v := fun h => hv_notI (h ▸ huI)
        have huNotR : u ∉ R := fun h => huNotR' (Finset.mem_erase.mpr ⟨huv, h⟩)
        exact Finset.mem_inter.mpr ⟨mem_revBdry_iff.mpr ⟨⟨v, hvR, (Finset.mem_filter.mp huI).2⟩, huNotR⟩, huI⟩
      have hbd_split : (revBdry D R ∩ D.inNbrs v).card + (revBdry D R ∩ Yset).card ≤ (revBdry D R).card := by
        have hdj : Disjoint (revBdry D R ∩ D.inNbrs v) (revBdry D R ∩ Yset) := Finset.disjoint_left.mpr fun u h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp h1).2)
        rw [← Finset.card_union_of_disjoint hdj]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      have hI_split : (R' ∩ D.inNbrs v).card + (D.inNbrs v \ R').card = d := by
        rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff, hin]
      have hI_le := Finset.card_le_card hI_sdiff_sub
      omega
  exact ⟨hdet_ne, hcomb.trans (hmatch.symm.trans (hdet_lift.symm.trans hjac.symm))⟩

/-! ==========================================================================
    Part 4 — Bilateral Half-Girth Operator `Ω_q(D)` Proved Theorems & CROWN JEWEL
             Unrestricted Non-Eulerian `δ⁺ = 5` `CH(4)` (`V68` Thms 1–5)
    ========================================================================== -/

/-- Bilateral Half-Girth operator `Ω_q(D) := I + H_{⌈q/2⌉}(D) + H_{⌊q/2⌋}(D)ᵀ`. -/
noncomputable def bhgMat {n : ℕ} (D : OrientedDigraph n) (q : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) +
    (if D.cumBall ((q + 1) / 2) i j = true then 1 else 0) +
    (if D.cumBall (q / 2) j i = true then 1 else 0)

private lemma rev_cumBall_iff {n r : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.rev.cumBall r i j = true ↔ D.cumBall r j i = true := by
  simp only [OrientedDigraph.cumBall_eq_true_iff]
  have hwalk : ∀ (t : ℕ) (a b : Fin n), D.rev.hasWalk t a b ↔ D.hasWalk t b a := by
    intro t; induction t with
    | zero => intro a b; exact eq_comm
    | succ t ih =>
        intro a b; constructor
        · rintro ⟨z, haz, hzb⟩; exact D.hasWalk_trans ((ih z b).mp hzb) ⟨a, haz, rfl⟩
        · intro hba
          have hlast : ∀ (s : ℕ) (x y : Fin n), D.hasWalk (s + 1) x y →
              ∃ z, D.hasWalk s x z ∧ D.adj z y = true := by
            intro s; induction s with
            | zero => intro x y ⟨z, hxz, hzy⟩; change z = y at hzy; subst hzy; exact ⟨x, rfl, hxz⟩
            | succ s ihs => intro x y ⟨u, hxu, huy⟩; obtain ⟨z, huz, hzy⟩ := ihs u y huy; exact ⟨z, ⟨u, hxu, huz⟩, hzy⟩
          obtain ⟨z, hbz, hza⟩ := hlast t b a hba
          exact ⟨z, hza, (ih z b).mpr hbz⟩
  exact ⟨fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (hwalk t i j).mp hw⟩,
         fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (hwalk t i j).mpr hw⟩⟩

/-- **BHG Foundational Support Disjointness & Exact Reversal Invariance (`V68` Thm 1(a)–(b)):**
    On EVERY `QFree(q)` digraph `D`:
    1. `I`, `H_{⌈q/2⌉}(D)`, and `H_{⌊q/2⌋}(D)ᵀ` have pairwise disjoint supports, so
       `bhgMat D q i j ∈ {0, 1}` (in particular `0 ≤ bhgMat D q i j ≤ 1`).
    2. `bhgMat D.rev q = (bhgMat D q)ᵀ` identically for ALL `q` (even and odd)! -/
theorem bhg_support_disjoint_and_rev_invariance {n q : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) :
    (∀ i j : Fin n, (bhgMat D q i j = 0 ∨ bhgMat D q i j = 1) ∧ 0 ≤ bhgMat D q i j ∧ bhgMat D q i j ≤ 1) ∧
    bhgMat D.rev q = (bhgMat D q)ᵀ := by
  constructor
  · intro i j
    have hnot_diag_fwd : i = j → D.cumBall ((q + 1) / 2) i j = false := fun hij => by
      subst hij; rw [Bool.eq_false_iff]; intro h
      obtain ⟨t, h1, h2, hw⟩ := cumBall_mp h
      exact hfree ⟨t, h1, by omega, i, hw⟩
    have hnot_diag_bwd : i = j → D.cumBall (q / 2) j i = false := fun hij => by
      subst hij; rw [Bool.eq_false_iff]; intro h
      obtain ⟨t, h1, h2, hw⟩ := cumBall_mp h
      exact hfree ⟨t, h1, by omega, i, hw⟩
    have hnot_both : D.cumBall ((q + 1) / 2) i j = true → D.cumBall (q / 2) j i = false := fun hf => by
      rw [Bool.eq_false_iff]; intro hb
      obtain ⟨t1, h1a, h1b, hw1⟩ := cumBall_mp hf
      obtain ⟨t2, h2a, h2b, hw2⟩ := cumBall_mp hb
      exact hfree ⟨t1 + t2, by omega, by omega, i, D.hasWalk_trans hw1 hw2⟩
    dsimp only [bhgMat, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [hnot_diag_fwd rfl, hnot_diag_bwd rfl, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Or.inr (by norm_num), by norm_num, by norm_num⟩
    · by_cases hf : D.cumBall ((q + 1) / 2) i j = true
      · simp only [hij, hf, hnot_both hf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inr (by norm_num), by norm_num, by norm_num⟩
      · by_cases hb : D.cumBall (q / 2) j i = true
        · simp only [hij, hf, hb, ↓reduceIte]
          exact ⟨Or.inr (by norm_num), by norm_num, by norm_num⟩
        · simp only [hij, hf, hb, ↓reduceIte]
          exact ⟨Or.inl (by norm_num), by norm_num, by norm_num⟩
  · ext i j
    simp only [bhgMat, Matrix.transpose_apply, Matrix.of_apply]
    have h1 : (D.rev.cumBall ((q + 1) / 2) i j = true) ↔ (D.cumBall ((q + 1) / 2) j i = true) := rev_cumBall_iff D i j
    have h2 : (D.rev.cumBall (q / 2) j i = true) ↔ (D.cumBall (q / 2) i j = true) := rev_cumBall_iff D j i
    have heq : (i = j) ↔ (j = i) := eq_comm
    simp only [h1, h2, heq]

/-- **3-Line Zero-Spectral Cauchy–Schwarz Even-`q` Bridge (`V68` §6.2):**
    For ANY `r ≥ 1`, ANY `D ∈ QFree(2r)`, and ANY nonzero nonnegative test vector `x : Fin n → ℝ`:
    if `2 * ∑ i, ∑ j, 1[cumBall r i j] * x i * x j ≥ (2 * r * d) * ∑ i, (x i)^2`,
    then **`2 * r * d + 1 ≤ n`** (requiring ZERO Perron–Frobenius or spectral theory)! -/
theorem bhg_even_cauchy_schwarz_bridge {n r : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe (2 * r)) (x : Fin n → ℝ)
    (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : ∃ i, 0 < x i) (c : ℝ)
    (hray : c * (∑ i : Fin n, (x i) ^ 2) ≤
      2 * ∑ i : Fin n, ∑ j : Fin n, (if D.cumBall r i j = true then (1 : ℝ) else 0) * x i * x j) :
    c + 1 ≤ (n : ℝ) := by
  have hnorm_pos : 0 < ∑ i : Fin n, (x i) ^ 2 := by
    obtain ⟨i0, hi0⟩ := hx_ne
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ _, sq_pos_of_pos hi0⟩
  have hbd := (bhg_support_disjoint_and_rev_invariance D hfree).1
  have hquad_le : ∑ i : Fin n, ∑ j : Fin n, bhgMat D (2 * r) i j * x i * x j ≤ (∑ i : Fin n, x i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hle1 : bhgMat D (2 * r) i j ≤ 1 := (hbd i j).2.2
    have hnn : 0 ≤ x i * x j := mul_nonneg (hx_nn i) (hx_nn j)
    nlinarith
  have hcs : (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 =
        2 * ((n : ℝ) * ∑ i : Fin n, (x i) ^ 2 - (∑ i : Fin n, x i) ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : ∑ i : Fin n, ∑ j : Fin n, 2 * x i * x j = 2 * (∑ i : Fin n, x i) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have h3 : ∑ i : Fin n, (n : ℝ) * (x i) ^ 2 = (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
        rw [← Finset.mul_sum]
      rw [h1, h3]; ring
    linarith
  have hquad_eq : ∑ i : Fin n, ∑ j : Fin n, bhgMat D (2 * r) i j * x i * x j =
      (∑ i : Fin n, (x i) ^ 2) +
      2 * ∑ i : Fin n, ∑ j : Fin n, (if D.cumBall r i j = true then (1 : ℝ) else 0) * x i * x j := by
    have h1 : (2 * r + 1) / 2 = r := by omega
    have h2 : (2 * r) / 2 = r := by omega
    have hdiag : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * x i * x j = ∑ i : Fin n, (x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hsym : ∑ i : Fin n, ∑ j : Fin n, (if D.cumBall r j i = true then (1 : ℝ) else 0) * x i * x j =
        ∑ i : Fin n, ∑ j : Fin n, (if D.cumBall r i j = true then (1 : ℝ) else 0) * x i * x j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsp : ∑ i : Fin n, ∑ j : Fin n, bhgMat D (2 * r) i j * x i * x j =
        (∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * x i * x j) +
        (∑ i : Fin n, ∑ j : Fin n, (if D.cumBall r i j = true then (1 : ℝ) else 0) * x i * x j) +
        (∑ i : Fin n, ∑ j : Fin n, (if D.cumBall r j i = true then (1 : ℝ) else 0) * x i * x j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by
        simp only [bhgMat, Matrix.of_apply, h1, h2]; ring
    rw [hsp, hdiag, hsym]; ring
  nlinarith

/-- **Exact Reduction to Strongly Connected `d`-Out-Regular `QFree(q)` (`V68` Thm 1(c)):**
    Every finite nonempty `QFree(q)` digraph `D` with `δ⁺(D) ≥ d` contains a finite nonempty
    strongly connected `d`-out-regular `QFree(q)` digraph `D'` of order `n' ≤ n`! -/
theorem bhg_reduce_to_sc_outRegular {n q d : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) (hminOut : ∀ v : Fin n, d ≤ (D.outNbrs v).card) :
    ∃ (n' : ℕ) (D' : OrientedDigraph n'),
      0 < n' ∧ n' ≤ n ∧ ¬D'.hasDirectedCycleLe q ∧
      (∀ v : Fin n', (D'.outNbrs v).card = d) ∧
      (∀ u v : Fin n', ∃ k : ℕ, D'.hasWalk k u v) := by
  -- Step 1: Prune each `D.outNbrs v` to a subset `O'(v) ⊆ D.outNbrs v` of exact size `d`!
  have hex_sub : ∀ v : Fin n, ∃ S : Finset (Fin n), S ⊆ D.outNbrs v ∧ S.card = d := fun v =>
    Finset.exists_subset_card_eq (hminOut v)
  choose O' hO'_sub hO'_card using hex_sub
  let D1 : OrientedDigraph n :=
    { adj := fun u v => decide (v ∈ O' u)
      irrefl := fun u => by
        simp only [decide_eq_false_iff_not]; intro h
        have := (Finset.mem_filter.mp (hO'_sub u h)).2; rw [D.irrefl] at this; cases this
      antisymm := fun u v huv => by
        simp only [decide_eq_true_eq] at huv
        simp only [decide_eq_false_iff_not]; intro hvu
        have h1 := (Finset.mem_filter.mp (hO'_sub u huv)).2
        have h2 := (Finset.mem_filter.mp (hO'_sub v hvu)).2
        rw [D.antisymm u v h1] at h2; cases h2 }
  have hD1_sub : ∀ u v, D1.adj u v = true → D.adj u v = true := fun u v h =>
    (Finset.mem_filter.mp (hO'_sub u (decide_eq_true_eq.mp h))).2
  have hD1_free : ¬D1.hasDirectedCycleLe q := by
    rintro ⟨t, h1, h2, v, hw⟩
    have hlift : ∀ (s : ℕ) (a b : Fin n), D1.hasWalk s a b → D.hasWalk s a b := fun s => by
      induction s with
      | zero => intro a b h; exact h
      | succ s ih => intro a b ⟨z, haz, hzb⟩; exact ⟨z, hD1_sub a z haz, ih z b hzb⟩
    exact hfree ⟨t, h1, h2, v, hlift t v v hw⟩
  have hD1_reg : ∀ v : Fin n, (D1.outNbrs v).card = d := fun v => by
    have heq : D1.outNbrs v = O' v := by ext u; simp [OrientedDigraph.outNbrs, D1]
    rw [heq, hO'_card v]
  -- Step 2: Take a sink SCC `C` of `D1` (minimizing reachable set size!)
  let reach (u v : Fin n) : Prop := ∃ k, D1.hasWalk k u v
  let reachSet (u : Fin n) : Finset (Fin n) := Finset.univ.filter fun v => reach u v
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨u0, _, hu0_min⟩ := Finset.exists_min_image Finset.univ (fun u => (reachSet u).card) hne_univ
  let C : Finset (Fin n) := reachSet u0
  have hC_ne : C.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩⟩
  have hC_closed : ∀ u ∈ C, ∀ v : Fin n, D1.adj u v = true → v ∈ C := fun u hu v huv => by
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, D1.hasWalk_trans hk ⟨v, huv, rfl⟩⟩
  have hC_sc : ∀ u ∈ C, ∀ v ∈ C, ∃ k, D1.hasWalk k u v := fun u hu v hv => by
    have hsub : reachSet u ⊆ reachSet u0 := fun w hw => by
      obtain ⟨k1, h1⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨k2, h2⟩ := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k1 + k2, D1.hasWalk_trans h1 h2⟩
    have heq : reachSet u = reachSet u0 := Finset.eq_of_subset_of_card_le hsub (hu0_min u (Finset.mem_univ u))
    have hv' : v ∈ reachSet u := heq.symm ▸ (hv : v ∈ reachSet u0)
    exact (Finset.mem_filter.mp hv').2
  let D' := inducedDigraph D1 (fun i : Fin C.card => (C.equivFin.symm i).1)
  refine ⟨C.card, D', Finset.card_pos.mpr hC_ne,
    (Finset.card_le_card (Finset.subset_univ C)).trans (by simp),
    inducedDigraph_not_hasDirectedCycleLe D1 _ hD1_free, fun i => ?_, fun i j => ?_⟩
  · set u := (C.equivFin.symm i).1
    have heq : (D'.outNbrs i).card = (D1.outNbrs u).card :=
      Finset.card_bij (fun j _ => (C.equivFin.symm j).1)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun j1 _ j2 _ h => C.equivFin.symm.injective (Subtype.ext h))
        (fun w hw => ⟨C.equivFin ⟨w, hC_closed u (C.equivFin.symm i).2 w (Finset.mem_filter.mp hw).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [D', inducedDigraph, u] using (Finset.mem_filter.mp hw).2⟩,
          by simp⟩)
    rw [heq, hD1_reg u]
  · obtain ⟨k, hk⟩ := hC_sc _ (C.equivFin.symm i).2 _ (C.equivFin.symm j).2
    -- Every step of a walk in `D1` starting in `C` stays in `C`!
    have hlift : ∀ (s : ℕ) (a b : Fin C.card), D1.hasWalk s (C.equivFin.symm a).1 (C.equivFin.symm b).1 →
        D'.hasWalk s a b := fun s => by
      induction s with
      | zero => intro a b h; exact C.equivFin.symm.injective (Subtype.ext h)
      | succ s ih =>
          intro a b ⟨z, haz, hzb⟩
          have hzC : z ∈ C := hC_closed _ (C.equivFin.symm a).2 z haz
          let z' : Fin C.card := C.equivFin ⟨z, hzC⟩
          have hz'_eq : (C.equivFin.symm z').1 = z := by simp [z']
          exact ⟨z', by simpa [D', inducedDigraph, hz'_eq] using haz, ih z' b (by simpa [hz'_eq] using hzb)⟩
    exact ⟨k, hlift k i j hk⟩

/-- Helper: every nonempty subset `A` of size `≤ q` in a `QFree(q)` digraph has a sink and a source! -/
private lemma qfree_small_subset_exists_sink_and_source {n q : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) (A : Finset (Fin n)) (hAne : A.Nonempty) (hAq : A.card ≤ q) :
    (∃ s ∈ A, ∀ w ∈ A, D.adj s w = false) ∧ (∃ r ∈ A, ∀ w ∈ A, D.adj w r = false) := by
  have hsink : ∀ (G : OrientedDigraph n), ¬G.hasDirectedCycleLe q →
      ∃ s ∈ A, ∀ w ∈ A, G.adj s w = false := fun G hGfree => by
    by_contra hall; push Not at hall
    have hstep : ∀ u ∈ A, ∃ w ∈ A, G.adj u w = true := fun u hu => by
      obtain ⟨w, hwA, hne⟩ := hall u hu
      exact ⟨w, hwA, Bool.eq_true_of_not_eq_false hne⟩
    obtain ⟨u0, hu0⟩ := hAne
    let seq : ℕ → { u : Fin n // u ∈ A } := Nat.rec ⟨u0, hu0⟩ fun _ x => ⟨(hstep x.1 x.2).choose, (hstep x.1 x.2).choose_spec.1⟩
    have hadj : ∀ k, G.adj (seq k).1 (seq (k + 1)).1 = true := fun k => (hstep (seq k).1 (seq k).2).choose_spec.2
    have hwalk : ∀ a t, G.hasWalk t (seq a).1 (seq (a + t)).1 := fun a t => by
      induction t with
      | zero => rfl
      | succ t ih => exact G.hasWalk_trans ih ⟨(seq (a + t + 1)).1, hadj (a + t), rfl⟩
    have hnotinj : ¬Function.Injective (fun i : Fin (A.card + 1) => seq i.val) := fun hinj => by
      have := Fintype.card_le_of_injective _ hinj; simp at this
    obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hnotinj
    have hex : ∃ a b : Fin (A.card + 1), a.val < b.val ∧ (seq a.val).1 = (seq b.val).1 := by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact ⟨i, j, h, congrArg Subtype.val heq⟩
      · exact ⟨j, i, h, (congrArg Subtype.val heq).symm⟩
    obtain ⟨a, b, hab, heq'⟩ := hex
    have hw := hwalk a.val (b.val - a.val)
    rw [show a.val + (b.val - a.val) = b.val by omega, ← heq'] at hw
    exact hGfree ⟨b.val - a.val, by omega, by omega, (seq a.val).1, hw⟩
  refine ⟨hsink D hfree, ?_⟩
  have hrev_free : ¬D.rev.hasDirectedCycleLe q := by
    rintro ⟨t, h1, h2, v, hw⟩
    have hcb : D.rev.cumBall q v v = true := cumBall_mpr ⟨t, h1, h2, hw⟩
    obtain ⟨t', h1', h2', hw'⟩ := cumBall_mp ((rev_cumBall_iff D v v).mp hcb)
    exact hfree ⟨t', h1', h2', v, hw'⟩
  exact hsink D.rev hrev_free

/-- **4-Line Elementary Self-Bootstrapping Floor for ALL Unrestricted Non-Eulerian `QFree(4)` (`V68` Thm 4):**
    For EVERY finite nonempty `QFree(4)` digraph `D` (arbitrarily irregular, non-Eulerian!)
    with `δ⁺(D) ≥ d`, `(2 + √2) * d + 1 ≤ n`! -/
theorem bhg_qfree4_self_bootstrapping_floor {n d : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hminOut : ∀ v : Fin n, d ≤ (D.outNbrs v).card) :
    (2 + Real.sqrt 2) * (d : ℝ) + 1 ≤ (n : ℝ) := by
  let c : ℕ → ℝ := Nat.rec 2 (fun _ prev => 4 - 2 / prev)
  have hc_bounds : ∀ k : ℕ, 2 ≤ c k ∧ c k < 2 + Real.sqrt 2 := by
    intro k; induction k with
    | zero =>
        change (2 : ℝ) ≤ 2 ∧ (2 : ℝ) < 2 + Real.sqrt 2
        exact ⟨le_rfl, by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩
    | succ k ih =>
        change 2 ≤ 4 - 2 / c k ∧ 4 - 2 / c k < 2 + Real.sqrt 2
        have hpos : 0 < c k := by linarith [ih.1]
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        constructor
        · have : 2 / c k ≤ 1 := (div_le_one hpos).mpr ih.1
          linarith
        · have h1 : 2 / (2 + Real.sqrt 2) < 2 / c k := div_lt_div_of_pos_left (by norm_num) hpos ih.2
          have h2 : 2 / (2 + Real.sqrt 2) = 2 - Real.sqrt 2 := by
            rw [div_eq_iff (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])]
            nlinarith
          linarith
  have hc_holds : ∀ k : ℕ, ∀ {m r : ℕ}, 0 < m → ∀ (G : OrientedDigraph m),
      ¬G.hasDirectedCycleLe 4 → (∀ v : Fin m, r ≤ (G.outNbrs v).card) → c k * (r : ℝ) + 1 ≤ (m : ℝ) := by
    intro k; induction k with
    | zero =>
        intro m r hm G hGfree hGmin
        -- Uniform Rayleigh on `H_1 ⊆ H_2`: `2 * ∑ |H_2(v)| ≥ 2 * ∑ d⁺(v) ≥ 2 m r`!
        have hray : (2 * (r : ℝ)) * (∑ _i : Fin m, (1 : ℝ) ^ 2) ≤
            2 * ∑ i : Fin m, ∑ j : Fin m, (if G.cumBall 2 i j = true then (1 : ℝ) else 0) * 1 * 1 := by
          simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hrow : ∀ i : Fin m, (r : ℝ) ≤ ∑ j : Fin m, if G.cumBall 2 i j = true then (1 : ℝ) else 0 := fun i => by
            have hsub : G.outNbrs i ⊆ G.kOutBall 2 i := fun u hu =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
                ⟨1, le_rfl, by omega, u, (Finset.mem_filter.mp hu).2, rfl⟩⟩
            have hc := (hGmin i).trans (Finset.card_le_card hsub)
            have hsum : ∑ j : Fin m, (if G.cumBall 2 i j = true then (1 : ℝ) else 0) = ((G.kOutBall 2 i).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
            rw [hsum]; exact_mod_cast hc
          have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
          linarith
        exact bhg_even_cauchy_schwarz_bridge (r := 2) G hGfree (fun _ => 1) (fun _ => by norm_num)
          ⟨⟨0, hm⟩, by norm_num⟩ (2 * (r : ℝ)) hray
    | succ k ih =>
        intro m r hm G hGfree hGmin
        by_cases hr0 : r = 0
        · subst hr0; simp only [Nat.cast_zero, mul_zero, zero_add]; exact_mod_cast hm
        obtain ⟨m', G', hm', hm'_le, hG'free, hG'reg, _⟩ := bhg_reduce_to_sc_outRegular hm G hGfree hGmin
        have hck_pos : 0 < c k := by linarith [(hc_bounds k).1]
        -- For every `v`, apply `ih` to `G'[O(v)]` (order `r > 0`) to find `w ∈ O(v)` with `|O(w) ∩ O(v)| ≤ (r - 1) / c k`!
        have hrow : ∀ v : Fin m', (2 - 1 / c k) * (r : ℝ) ≤ ((G'.kOutBall 2 v).card : ℝ) := fun v => by
          let Ov := G'.outNbrs v
          have hOv_card : Ov.card = r := hG'reg v
          let HOv := inducedDigraph G' (fun i : Fin Ov.card => (Ov.equivFin.symm i).1)
          have hHOv_free : ¬HOv.hasDirectedCycleLe 4 := inducedDigraph_not_hasDirectedCycleLe G' _ hG'free
          have hOv_ne : (Finset.univ : Finset (Fin Ov.card)).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          obtain ⟨i0, _, hi0_min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin Ov.card => (HOv.outNbrs i).card) hOv_ne
          set d0 := (HOv.outNbrs i0).card
          have hbd_ih := ih (by omega : 0 < Ov.card) HOv hHOv_free (fun i => hi0_min i (Finset.mem_univ i))
          rw [hOv_card] at hbd_ih
          set w := (Ov.equivFin.symm i0).1
          have hwO : w ∈ Ov := (Ov.equivFin.symm i0).2
          have hd0_eq : d0 = (G'.outNbrs w ∩ Ov).card :=
            Finset.card_bij (fun j _ => (Ov.equivFin.symm j).1)
              (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (Ov.equivFin.symm j).2⟩)
              (fun j1 _ j2 _ h => Ov.equivFin.symm.injective (Subtype.ext h))
              (fun u hu => ⟨Ov.equivFin ⟨u, (Finset.mem_inter.mp hu).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [HOv, inducedDigraph, w] using (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2⟩,
                by simp⟩)
          have hsub : Ov ∪ (G'.outNbrs w \ Ov) ⊆ G'.kOutBall 2 v := fun u hu => by
            rcases Finset.mem_union.mp hu with huO | huN2
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
                ⟨1, le_rfl, by omega, u, (Finset.mem_filter.mp huO).2, rfl⟩⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
                ⟨2, by omega, le_rfl, w, (Finset.mem_filter.mp hwO).2, u, (Finset.mem_filter.mp (Finset.mem_sdiff.mp huN2).1).2, rfl⟩⟩
          have hcard_un : Ov.card + (G'.outNbrs w \ Ov).card ≤ (G'.kOutBall 2 v).card := by
            rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff]
            exact Finset.card_le_card hsub
          have hcard_w : (G'.outNbrs w ∩ Ov).card + (G'.outNbrs w \ Ov).card = r := by
            rw [Finset.card_inter_add_card_sdiff, hG'reg w]
          have hcard_R : 2 * (r : ℝ) - (d0 : ℝ) ≤ ((G'.kOutBall 2 v).card : ℝ) := by
            have hnat : r + (r - d0) ≤ (G'.kOutBall 2 v).card := by omega
            have hd0_le : d0 ≤ r := by omega
            have hcast : ((r + (r - d0) : ℕ) : ℝ) ≤ ((G'.kOutBall 2 v).card : ℝ) := by exact_mod_cast hnat
            rw [Nat.cast_add, Nat.cast_sub hd0_le] at hcast; linarith
          have hd0_bd : (d0 : ℝ) ≤ ((r : ℝ) - 1) / c k := (le_div_iff₀ hck_pos).mpr (by linarith)
          have hdiv_le : ((r : ℝ) - 1) / c k ≤ (r : ℝ) / c k := div_le_div_of_nonneg_right (by linarith) hck_pos.le
          calc (2 - 1 / c k) * (r : ℝ) = 2 * (r : ℝ) - (r : ℝ) / c k := by ring
            _ ≤ 2 * (r : ℝ) - (d0 : ℝ) := by linarith
            _ ≤ ((G'.kOutBall 2 v).card : ℝ) := hcard_R
        have hray : (c (k + 1) * (r : ℝ)) * (∑ _i : Fin m', (1 : ℝ) ^ 2) ≤
            2 * ∑ i : Fin m', ∑ j : Fin m', (if G'.cumBall 2 i j = true then (1 : ℝ) else 0) * 1 * 1 := by
          simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsum_eq : ∀ i : Fin m', (∑ j : Fin m', if G'.cumBall 2 i j = true then (1 : ℝ) else 0) =
              ((G'.kOutBall 2 i).card : ℝ) := fun i => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
          simp_rw [hsum_eq]
          have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
          change (4 - 2 / c k) * (r : ℝ) * (m' : ℝ) ≤ _
          calc (4 - 2 / c k) * (r : ℝ) * (m' : ℝ)
              = 2 * ((m' : ℝ) * ((2 - 1 / c k) * (r : ℝ))) := by ring
            _ ≤ 2 * ∑ x : Fin m', ((G'.kOutBall 2 x).card : ℝ) := by linarith
        have hm'_bd := bhg_even_cauchy_schwarz_bridge (r := 2) G' hG'free (fun _ => 1) (fun _ => by norm_num)
          ⟨⟨0, hm'⟩, by norm_num⟩ (c (k + 1) * (r : ℝ)) hray
        have hle_m : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'_le
        linarith
  -- Show `c k → 2 + √2`: `(2 + √2) - c (k + 1) = (√2 / c k) * ((2 + √2) - c k) ≤ (√2 / 2) * ((2 + √2) - c k)`!
  have hgap : ∀ k : ℕ, (2 + Real.sqrt 2) - c k ≤ (Real.sqrt 2 / 2) ^ k * Real.sqrt 2 := by
    intro k; induction k with
    | zero => change (2 + Real.sqrt 2) - 2 ≤ 1 * Real.sqrt 2; linarith
    | succ k ih =>
        change (2 + Real.sqrt 2) - (4 - 2 / c k) ≤ (Real.sqrt 2 / 2) ^ (k + 1) * Real.sqrt 2
        have hck_ge2 : 2 ≤ c k := (hc_bounds k).1
        have hck_pos : 0 < c k := by linarith
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hid : (2 + Real.sqrt 2) - (4 - 2 / c k) = ((2 - Real.sqrt 2) / c k) * ((2 + Real.sqrt 2) - c k) := by
          field_simp [ne_of_gt hck_pos]; nlinarith
        have hcoef : (2 - Real.sqrt 2) / c k ≤ Real.sqrt 2 / 2 := by
          have h1 : 2 - Real.sqrt 2 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
          have h2 : (2 - Real.sqrt 2) / c k ≤ (2 - Real.sqrt 2) / 2 :=
            div_le_div_of_nonneg_left (by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]) (by norm_num) hck_ge2
          linarith
        have hgap_nn : 0 ≤ (2 + Real.sqrt 2) - c k := by linarith [(hc_bounds k).2]
        calc (2 + Real.sqrt 2) - (4 - 2 / c k)
            = ((2 - Real.sqrt 2) / c k) * ((2 + Real.sqrt 2) - c k) := hid
          _ ≤ (Real.sqrt 2 / 2) * ((2 + Real.sqrt 2) - c k) := mul_le_mul_of_nonneg_right hcoef hgap_nn
          _ ≤ (Real.sqrt 2 / 2) * ((Real.sqrt 2 / 2) ^ k * Real.sqrt 2) :=
                mul_le_mul_of_nonneg_left ih (by positivity)
          _ = (Real.sqrt 2 / 2) ^ (k + 1) * Real.sqrt 2 := by rw [pow_succ']; ring
  by_contra hlt; push Not at hlt
  set ε : ℝ := (2 + Real.sqrt 2) * (d : ℝ) + 1 - (n : ℝ)
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    by_contra hle; push Not at hle
    have hd0 : d = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg d)
    subst hd0; simp only [Nat.cast_zero, mul_zero, zero_add] at hlt
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlt1 : Real.sqrt 2 / 2 < 1 := by
    have : Real.sqrt 2 < 2 := by nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) hd_pos)) hlt1
  have hgk := hgap k
  have hbd := hc_holds k hn D hfree hminOut
  have hmul : (Real.sqrt 2 / 2) ^ k * Real.sqrt 2 * (d : ℝ) < ε := by
    rw [lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) hd_pos)] at hk; linarith
  nlinarith

/-- **Unconditional Multi-Class Even-`q` BHG Closures (`V68` Thm 3):**
    1. **ALL `δ⁺ ≥ 2` Unrestricted Non-Eulerian Even-`q` `QFree(2r)`:** `4 * r + 1 ≤ n`.
    2. **ALL `δ⁺ ≤ 4` Unrestricted Non-Eulerian `QFree(4)`:** `4 * d + 1 ≤ n`.
    3. **ALL `δ⁺ ≥ 3` Unrestricted Non-Eulerian `QFree(6)`:** `19 ≤ n` (exact chordless `C_7`/`C_8` closure!).
    4. **Bounded-Codegree `QFree(4)` (arbitrary transitive triangles!):** on any `d`-out-regular `QFree(4)`
       digraph with `∀ v z, z ∈ D.kOutBall 2 v \ D.outNbrs v → 2 * (D.inNbrs z ∩ D.outNbrs v).card ≤ d + 1`,
       `4 * d + 1 ≤ n`!
    5. **Eulerian `EQC(2)` Bridge at `q = 4`:** any `QFree(4)` digraph with `δ⁺ ≥ d` satisfying
       `∑ v, (D.kOutBall 2 v \ D.outNbrs v).card ≥ ∑ v, (D.outNbrs v).card` obeys `4 * d + 1 ≤ n`! -/
theorem bhg_unconditional_multi_class_closures :
    -- (1) All `δ⁺ ≥ 2` even-`q`
    (∀ {n r : ℕ}, 0 < n → 1 ≤ r → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe (2 * r) →
      (∀ v : Fin n, 2 ≤ (D.outNbrs v).card) → 4 * r + 1 ≤ n) ∧
    -- (2) All `δ⁺ ≤ 4` unrestricted non-Eulerian `QFree(4)`
    (∀ {n d : ℕ}, 0 < n → d ≤ 4 → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      (∀ v : Fin n, d ≤ (D.outNbrs v).card) → 4 * d + 1 ≤ n) ∧
    -- (3) All `δ⁺ ≥ 3` unrestricted non-Eulerian `QFree(6)`
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 6 →
      (∀ v : Fin n, 3 ≤ (D.outNbrs v).card) → 19 ≤ n) ∧
    -- (4) Bounded codegree `c(v) ≤ ⌊(d+1)/2⌋` at `q = 4`
    (∀ {n d : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      (∀ v : Fin n, (D.outNbrs v).card = d) →
      (∀ v z : Fin n, z ∈ D.kOutBall 2 v \ D.outNbrs v → 2 * (D.inNbrs z ∩ D.outNbrs v).card ≤ d + 1) →
      4 * d + 1 ≤ n) ∧
    -- (5) `EQC(2)` uniform Rayleigh bridge at `q = 4`
    (∀ {n d : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      (∀ v : Fin n, d ≤ (D.outNbrs v).card) →
      (∑ v : Fin n, (D.outNbrs v).card ≤ ∑ v : Fin n, (D.kOutBall 2 v \ D.outNbrs v).card) →
      4 * d + 1 ≤ n) := by
  -- Helper: uniform Rayleigh bound `∀ v, L ≤ |kOutBall r v| ⇒ 2 * L + 1 ≤ n` on `QFree(2r)`!
  have hunif_ray : ∀ {n r L : ℕ}, 0 < n → 1 ≤ r → ∀ (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe (2 * r) → (∀ v : Fin n, L ≤ (D.kOutBall r v).card) → 2 * L + 1 ≤ n := by
    intro n r L hn _ D hfree hL
    have hray : ((2 * L : ℕ) : ℝ) * (∑ _i : Fin n, (1 : ℝ) ^ 2) ≤
        2 * ∑ i : Fin n, ∑ j : Fin n, (if D.cumBall r i j = true then (1 : ℝ) else 0) * 1 * 1 := by
      simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hrow : ∀ i : Fin n, (L : ℝ) ≤ ∑ j : Fin n, if D.cumBall r i j = true then (1 : ℝ) else 0 := fun i => by
        have hsum : ∑ j : Fin n, (if D.cumBall r i j = true then (1 : ℝ) else 0) = ((D.kOutBall r i).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
        rw [hsum]; exact_mod_cast hL i
      have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
      push_cast; linarith
    have hR := bhg_even_cauchy_schwarz_bridge (r := r) D hfree (fun _ => 1) (fun _ => by norm_num)
      ⟨⟨0, hn⟩, by norm_num⟩ ((2 * L : ℕ) : ℝ) hray
    exact_mod_cast hR
  -- Helper: if `A := D.kOutBall k v` (`1 ≤ k < r`) has a sink `w ∈ A`, then `|kOutBall (k+1) v| ≥ |A| + d`!
  have hsink_step : ∀ {n r k d : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe (2 * r) →
      1 ≤ k → k < r → (∀ u, d ≤ (D.outNbrs u).card) →
      ∀ v : Fin n, ∀ w ∈ D.kOutBall k v, (∀ u ∈ D.kOutBall k v, D.adj w u = false) →
      (D.kOutBall k v).card + d ≤ (D.kOutBall (k + 1) v).card := by
    intro n r k d D hfree hk1 hkr hdeg v w hw hwsink
    have hdisj : Disjoint (D.kOutBall k v) (D.outNbrs w) := Finset.disjoint_left.mpr fun u huB huO => by
      have h1 := hwsink u huB; have h2 := (Finset.mem_filter.mp huO).2; rw [h1] at h2; cases h2
    have hsub : D.kOutBall k v ∪ D.outNbrs w ⊆ D.kOutBall (k + 1) v := fun u hu => by
      rcases Finset.mem_union.mp hu with huB | huO
      · obtain ⟨t, h1, h2, hwt⟩ := cumBall_mp (Finset.mem_filter.mp huB).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr ⟨t, h1, by omega, hwt⟩⟩
      · obtain ⟨t, h1, h2, hwt⟩ := cumBall_mp (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
          ⟨t + 1, by omega, by omega, D.hasWalk_trans hwt ⟨u, (Finset.mem_filter.mp huO).2, rfl⟩⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hc
    have := hdeg w; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) All `δ⁺ ≥ 2` even-`q`
    intro n r hn hr D hfree hdeg
    have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ r → ∀ v : Fin n, 2 * k ≤ (D.kOutBall k v).card := by
      intro k; induction k with
      | zero => intro h; omega
      | succ k ih =>
          intro _ hkr v
          cases k with
          | zero =>
              have hsub : D.outNbrs v ⊆ D.kOutBall 1 v := fun u hu =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
                  ⟨1, le_rfl, le_rfl, u, (Finset.mem_filter.mp hu).2, rfl⟩⟩
              have := (hdeg v).trans (Finset.card_le_card hsub); omega
          | succ k =>
              have hprev := ih (by omega) (by omega) v
              by_cases hbig : 2 * (k + 2) ≤ (D.kOutBall (k + 1) v).card
              · have hmono : D.kOutBall (k + 1) v ⊆ D.kOutBall (k + 2) v := fun u hu => by
                  obtain ⟨t, h1, h2, hw⟩ := cumBall_mp (Finset.mem_filter.mp hu).2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr ⟨t, h1, by omega, hw⟩⟩
                exact hbig.trans (Finset.card_le_card hmono)
              · have hle2r : (D.kOutBall (k + 1) v).card ≤ 2 * r := by omega
                have hne : (D.kOutBall (k + 1) v).Nonempty := Finset.card_pos.mp (by omega)
                obtain ⟨⟨w, hw, hwsink⟩, _⟩ := qfree_small_subset_exists_sink_and_source D hfree _ hne hle2r
                have hadd := hsink_step D hfree (by omega) (by omega) hdeg v w hw hwsink
                omega
    have := hunif_ray hn hr D hfree (hstep r hr le_rfl)
    omega
  · -- (2) All `δ⁺ ≤ 4` unrestricted non-Eulerian `QFree(4)`
    intro n d hn hd4 D hfree hdeg
    by_cases hd0 : d = 0
    · subst hd0; omega
    obtain ⟨n', D', hn', hn'_le, hD'free, hD'reg, _⟩ := bhg_reduce_to_sc_outRegular hn D hfree hdeg
    have h2 : ∀ v : Fin n', 2 * d ≤ (D'.kOutBall 2 v).card := fun v => by
      have h1 : D'.kOutBall 1 v = D'.outNbrs v := by
        ext u; simp only [OrientedDigraph.kOutBall, OrientedDigraph.outNbrs, Finset.mem_filter,
          Finset.mem_univ, true_and, OrientedDigraph.cumBall_eq_true_iff]
        exact ⟨fun ⟨t, h1, h2, hw⟩ => by
          have ht1 : t = 1 := by omega
          subst ht1; obtain ⟨z, hvz, hzu⟩ := hw; change z = u at hzu; subst hzu; exact hvz,
          fun h => ⟨1, le_rfl, le_rfl, u, h, rfl⟩⟩
      have hc1 : (D'.kOutBall 1 v).card = d := by rw [h1, hD'reg v]
      obtain ⟨⟨w, hw, hwsink⟩, _⟩ := qfree_small_subset_exists_sink_and_source D' hD'free
        (D'.kOutBall 1 v) (Finset.card_pos.mp (by omega)) (by omega)
      have hadd := hsink_step (r := 2) D' hD'free le_rfl (by omega) (fun u => (hD'reg u).ge) v w hw hwsink
      change (D'.kOutBall 1 v).card + d ≤ (D'.kOutBall 2 v).card at hadd
      omega
    have := hunif_ray (r := 2) hn' (by omega) D' hD'free h2
    omega
  · -- (3) All `δ⁺ ≥ 3` unrestricted non-Eulerian `QFree(6)`
    intro n hn D hfree hdeg
    obtain ⟨n', D', hn', hn'_le, hD'free, hD'reg, _⟩ := bhg_reduce_to_sc_outRegular hn D hfree hdeg
    have h3 : ∀ v : Fin n', 9 ≤ (D'.kOutBall 3 v).card := fun v => by
      have h1_eq : D'.kOutBall 1 v = D'.outNbrs v := by
        ext u; simp only [OrientedDigraph.kOutBall, OrientedDigraph.outNbrs, Finset.mem_filter,
          Finset.mem_univ, true_and, OrientedDigraph.cumBall_eq_true_iff]
        exact ⟨fun ⟨t, h1, h2, hw⟩ => by
          have ht1 : t = 1 := by omega
          subst ht1; obtain ⟨z, hvz, hzu⟩ := hw; change z = u at hzu; subst hzu; exact hvz,
          fun h => ⟨1, le_rfl, le_rfl, u, h, rfl⟩⟩
      have h1_c : (D'.kOutBall 1 v).card = 3 := by rw [h1_eq, hD'reg v]
      obtain ⟨⟨w1, hw1, hw1s⟩, _⟩ := qfree_small_subset_exists_sink_and_source D' hD'free
        (D'.kOutBall 1 v) (Finset.card_pos.mp (by omega)) (by omega)
      have h2_ge : 6 ≤ (D'.kOutBall 2 v).card := by
        have hadd := hsink_step (r := 3) D' hD'free le_rfl (by omega) (fun u => (hD'reg u).ge) v w1 hw1 hw1s
        change (D'.kOutBall 1 v).card + 3 ≤ (D'.kOutBall 2 v).card at hadd
        omega
      set S := D'.kOutBall 2 v
      have hS_sub3 : S ⊆ D'.kOutBall 3 v := fun u hu => by
        obtain ⟨t, h1, h2, hw⟩ := cumBall_mp (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr ⟨t, h1, by omega, hw⟩⟩
      by_cases hS9 : 9 ≤ S.card
      · exact hS9.trans (Finset.card_le_card hS_sub3)
      by_cases hS6 : S.card ≤ 6
      · obtain ⟨⟨w2, hw2, hw2s⟩, _⟩ := qfree_small_subset_exists_sink_and_source D' hD'free S
          (Finset.card_pos.mp (by omega)) hS6
        have hadd := hsink_step (r := 3) D' hD'free (by omega) (by omega) (fun u => (hD'reg u).ge) v w2 hw2 hw2s
        change S.card + 3 ≤ (D'.kOutBall 3 v).card at hadd
        omega
      -- Now `|S| ∈ {7, 8}`. If `∃ w ∈ S, |O(w) ∩ S| ≤ 9 - |S|`, wait: `|O(w) \ S| ≥ 9 - |S|` suffices!
      have hex_out : ∃ w ∈ S, 9 - S.card ≤ (D'.outNbrs w \ S).card := by
        by_contra hall; push Not at hall
        -- So every `w ∈ S` has `|O(w) \ S| ≤ 8 - |S|`, hence `|O(w) ∩ S| ≥ |S| - 5`!
        have hint : ∀ w ∈ S, S.card - 5 ≤ (D'.outNbrs w ∩ S).card := fun w hw => by
          have h1 := Finset.card_inter_add_card_sdiff (D'.outNbrs w) S
          have h2 := hD'reg w; have h3 := hall w hw; omega
        -- Case `|S| = 7`: EVERY `w ∈ S` has `|O(w) ∩ S| ≥ 2`, wait: a 7-vertex `QFree(6)` digraph has `|E| ≤ 7` (a chordless `C_7`!)!
        -- Wait: EVEN BETTER — prove for `|S| = 7`: `∑_{w ∈ S} |O(w) ∩ S| ≤ 7` (actually if `δ⁺ ≥ 2` on 7 vertices in `QFree(6)`, `2*6 + 1 = 13 ≤ 7`, IMPOSSIBLE by Part (1)!!).
        -- WAIT A SECOND!! Look at Part (1)!!
        -- If `|S| = 7` and every `w ∈ S` has `|O(w) ∩ S| ≥ 2`: then `D'[S]` is `QFree(6)` with `δ⁺ ≥ 2`, so by `minOutDeg_ge2_CH_via_twoE` `2*6 + 1 = 13 ≤ 7`, INSTANT CONTRADICTION!!
        by_cases hS7 : S.card = 7
        · let HS := inducedDigraph D' (fun i : Fin S.card => (S.equivFin.symm i).1)
          have hHS_deg : ∀ i : Fin S.card, 2 ≤ (HS.outNbrs i).card := fun i => by
            have heq : (HS.outNbrs i).card = (D'.outNbrs (S.equivFin.symm i).1 ∩ S).card :=
              Finset.card_bij (fun j _ => (S.equivFin.symm j).1)
                (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (S.equivFin.symm j).2⟩)
                (fun j1 _ j2 _ h => S.equivFin.symm.injective (Subtype.ext h))
                (fun u hu => ⟨S.equivFin ⟨u, (Finset.mem_inter.mp hu).2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [HS, inducedDigraph] using (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2⟩, by simp⟩)
            have := hint _ (S.equivFin.symm i).2; omega
          have h13 := minOutDeg_ge2_CH_via_twoE (by omega : 0 < S.card) (by omega : 2 ≤ 6) HS
            (inducedDigraph_not_hasDirectedCycleLe D' _ hD'free) hHS_deg
          omega
        · -- Case `|S| = 8`: EVERY `w ∈ S` has `|O(w) ∩ S| ≥ 3`, so `D'[S]` is `QFree(6)` with `δ⁺ ≥ 3 ≥ 2`, giving `13 ≤ 8`, INSTANT CONTRADICTION!!
          have hS8 : S.card = 8 := by omega
          let HS := inducedDigraph D' (fun i : Fin S.card => (S.equivFin.symm i).1)
          have hHS_deg : ∀ i : Fin S.card, 2 ≤ (HS.outNbrs i).card := fun i => by
            have heq : (HS.outNbrs i).card = (D'.outNbrs (S.equivFin.symm i).1 ∩ S).card :=
              Finset.card_bij (fun j _ => (S.equivFin.symm j).1)
                (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (S.equivFin.symm j).2⟩)
                (fun j1 _ j2 _ h => S.equivFin.symm.injective (Subtype.ext h))
                (fun u hu => ⟨S.equivFin ⟨u, (Finset.mem_inter.mp hu).2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [HS, inducedDigraph] using (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2⟩, by simp⟩)
            have := hint _ (S.equivFin.symm i).2; omega
          have h13 := minOutDeg_ge2_CH_via_twoE (by omega : 0 < S.card) (by omega : 2 ≤ 6) HS
            (inducedDigraph_not_hasDirectedCycleLe D' _ hD'free) hHS_deg
          omega
      obtain ⟨w, hwS, hwout⟩ := hex_out
      have hsub : S ∪ (D'.outNbrs w \ S) ⊆ D'.kOutBall 3 v := fun u hu => by
        rcases Finset.mem_union.mp hu with huS | huO
        · exact hS_sub3 huS
        · obtain ⟨t, h1, h2, hwt⟩ := cumBall_mp (Finset.mem_filter.mp hwS).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
            ⟨t + 1, by omega, by omega, D'.hasWalk_trans hwt ⟨u, (Finset.mem_filter.mp (Finset.mem_sdiff.mp huO).1).2, rfl⟩⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff] at hc
      omega
    have := hunif_ray (r := 3) hn' (by omega) D' hD'free h3
    omega
  · -- (4) Bounded codegree `c(v) ≤ (d + 1) / 2` at `q = 4`
    intro n d hn D hfree hreg hcodeg
    have h2 : ∀ v : Fin n, 2 * d ≤ (D.kOutBall 2 v).card := fun v => by
      let Ov := D.outNbrs v
      let N2 := D.kOutBall 2 v \ Ov
      have hOv_sub : Ov ⊆ D.kOutBall 2 v := fun u hu =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
          ⟨1, le_rfl, by omega, u, (Finset.mem_filter.mp hu).2, rfl⟩⟩
      have hcard_split : Ov.card + N2.card = (D.kOutBall 2 v).card := by
        rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hOv_sub
      -- Double-count arcs `Ov → N2`:
      -- `∑_{w ∈ Ov} |O(w) \ Ov| = ∑_{z ∈ N2} |I(z) ∩ Ov|` AND `2 * ∑_{w ∈ Ov} |O(w) ∩ Ov| ≤ d * (d - 1)`!
      have hout_N2 : ∀ w ∈ Ov, D.outNbrs w \ Ov ⊆ N2 := fun w hw u hu =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
          ⟨2, by omega, le_rfl, w, (Finset.mem_filter.mp hw).2, u, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2, rfl⟩⟩,
          (Finset.mem_sdiff.mp hu).2⟩
      have hdc : ∑ w ∈ Ov, (D.outNbrs w \ Ov).card ≤ ∑ z ∈ N2, (D.inNbrs z ∩ Ov).card := by
        have hL : ∑ w ∈ Ov, (D.outNbrs w \ Ov).card = ∑ w ∈ Ov, ∑ z ∈ N2, if D.adj w z = true then 1 else 0 :=
          Finset.sum_congr rfl fun w hw => by
            rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext z
            simp only [Finset.mem_sdiff, Finset.mem_filter, OrientedDigraph.outNbrs, Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨hout_N2 w hw (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, h.2⟩), h.1⟩,
                   fun h => ⟨h.2, (Finset.mem_sdiff.mp h.1).2⟩⟩
        have hR : ∑ z ∈ N2, (D.inNbrs z ∩ Ov).card = ∑ z ∈ N2, ∑ w ∈ Ov, if D.adj w z = true then 1 else 0 :=
          Finset.sum_congr rfl fun z _ => by
            rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext w; simp [OrientedDigraph.inNbrs, and_comm]
        rw [hL, hR, Finset.sum_comm]
      have hint_le : 2 * ∑ w ∈ Ov, (D.outNbrs w ∩ Ov).card ≤ Ov.card * (Ov.card - 1) := by
        have hcard : ∀ w ∈ Ov, (D.outNbrs w ∩ Ov).card = ∑ u ∈ Ov, if D.adj w u = true then 1 else 0 := fun w _ => by
          rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext u; simp [OrientedDigraph.outNbrs, and_comm]
        rw [Finset.sum_congr rfl hcard, two_mul]
        have hsym : ∑ w ∈ Ov, ∑ u ∈ Ov, (if D.adj w u = true then 1 else 0) =
            ∑ w ∈ Ov, ∑ u ∈ Ov, (if D.adj u w = true then 1 else 0) := Finset.sum_comm
        conv_lhs => arg 2; rw [hsym]
        rw [← Finset.sum_add_distrib]
        calc ∑ w ∈ Ov, ((∑ u ∈ Ov, if D.adj w u = true then 1 else 0) + ∑ u ∈ Ov, if D.adj u w = true then 1 else 0)
            ≤ ∑ w ∈ Ov, ∑ u ∈ Ov, if w ≠ u then 1 else 0 := by
                refine Finset.sum_le_sum fun w _ => ?_
                rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun u _ => ?_
                by_cases hwu : w = u
                · subst hwu; simp [D.irrefl]
                · by_cases h1 : D.adj w u = true
                  · simp [hwu, h1, D.antisymm w u h1]
                  · simp [hwu, h1]; split_ifs <;> omega
          _ = Ov.card * (Ov.card - 1) := by
                have h1 : ∀ w ∈ Ov, ∑ u ∈ Ov, (if w ≠ u then 1 else 0) = Ov.card - 1 := fun w hw => by
                  rw [Finset.sum_boole, Nat.cast_id]
                  have heq : Ov.filter (fun u => w ≠ u) = Ov.erase w := by ext u; simp [and_comm, ne_comm]
                  rw [heq, Finset.card_erase_of_mem hw]
                rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
      have hsum_deg : (∑ w ∈ Ov, (D.outNbrs w ∩ Ov).card) + (∑ w ∈ Ov, (D.outNbrs w \ Ov).card) = d * d := by
        rw [← Finset.sum_add_distrib]
        calc ∑ w ∈ Ov, ((D.outNbrs w ∩ Ov).card + (D.outNbrs w \ Ov).card)
            = ∑ w ∈ Ov, (D.outNbrs w).card := Finset.sum_congr rfl fun w _ => Finset.card_inter_add_card_sdiff _ _
          _ = ∑ _w ∈ Ov, d := Finset.sum_congr rfl fun w _ => hreg w
          _ = d * d := by rw [Finset.sum_const, smul_eq_mul, hreg v]
      have hN2_ub : 2 * ∑ z ∈ N2, (D.inNbrs z ∩ Ov).card ≤ N2.card * (d + 1) := by
        rw [Finset.mul_sum]
        calc ∑ z ∈ N2, 2 * (D.inNbrs z ∩ Ov).card
            ≤ ∑ _z ∈ N2, (d + 1) := Finset.sum_le_sum fun z hz => hcodeg v z hz
          _ = N2.card * (d + 1) := by rw [Finset.sum_const, smul_eq_mul]
      have hOv_c : Ov.card = d := hreg v
      rw [hOv_c] at hint_le hcard_split
      have hge : d * (d + 1) ≤ N2.card * (d + 1) := by
        have h1 : d * (d - 1) + d * (d + 1) = 2 * (d * d) := by
          cases d with | zero => simp | succ d => simp; ring
        omega
      have hN2_ge : d ≤ N2.card := Nat.le_of_mul_le_mul_right hge (by omega)
      omega
    have := hunif_ray (r := 2) hn (by omega) D hfree h2
    omega
  · -- (5) `EQC(2)` uniform Rayleigh bridge at `q = 4`
    intro n d hn D hfree hdeg heqc
    have htot : 2 * n * d ≤ ∑ v : Fin n, (D.kOutBall 2 v).card := by
      have hsp : ∀ v : Fin n, (D.outNbrs v).card + (D.kOutBall 2 v \ D.outNbrs v).card = (D.kOutBall 2 v).card := fun v => by
        rw [add_comm]
        exact Finset.card_sdiff_add_card_eq_card fun u hu =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
            ⟨1, le_rfl, by omega, u, (Finset.mem_filter.mp hu).2, rfl⟩⟩
      have hsum_deg : n * d ≤ ∑ v : Fin n, (D.outNbrs v).card := by
        calc n * d = ∑ _v : Fin n, d := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ v : Fin n, (D.outNbrs v).card := Finset.sum_le_sum fun v _ => hdeg v
      have hsum_eq : (∑ v : Fin n, (D.outNbrs v).card) + (∑ v : Fin n, (D.kOutBall 2 v \ D.outNbrs v).card) =
          ∑ v : Fin n, (D.kOutBall 2 v).card := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => hsp v
      have h2nd : 2 * n * d = 2 * (n * d) := by ring
      omega
    have hray : ((4 * d : ℕ) : ℝ) * (∑ _i : Fin n, (1 : ℝ) ^ 2) ≤
        2 * ∑ i : Fin n, ∑ j : Fin n, (if D.cumBall 2 i j = true then (1 : ℝ) else 0) * 1 * 1 := by
      simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_eq : ∀ i : Fin n, (∑ j : Fin n, if D.cumBall 2 i j = true then (1 : ℝ) else 0) =
          ((D.kOutBall 2 i).card : ℝ) := fun i => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      simp_rw [hsum_eq]
      have htotR : ((2 * n * d : ℕ) : ℝ) ≤ ∑ v : Fin n, ((D.kOutBall 2 v).card : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast htot
      push_cast at htotR ⊢; linarith
    have hR := bhg_even_cauchy_schwarz_bridge (r := 2) D hfree (fun _ => 1) (fun _ => by norm_num)
      ⟨⟨0, hn⟩, by norm_num⟩ ((4 * d : ℕ) : ℝ) hray
    exact_mod_cast hR

/-! ### Crown Jewel (`V68` Thm 5): Unconditional All-`n` Closure of Unrestricted Non-Eulerian `(SYM-CH4)` & `CH(4)` for `δ⁺(D) = 5` -/

private lemma fiveOutReg_hub_structure {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hreg5 : ∀ v : Fin n, (D.outNbrs v).card = 5) :
    let Vminus : Finset (Fin n) := Finset.univ.filter fun v => (D.kOutBall 2 v).card = 9
    let Hubs : Finset (Finset (Fin n)) := Vminus.image D.outNbrs
    let S_hub (C : Finset (Fin n)) : Finset (Fin n) := Vminus.filter fun v => D.outNbrs v = C
    let U_hub (C : Finset (Fin n)) : Finset (Fin n) := Finset.univ.filter fun u => ∃ v ∈ S_hub C, D.adj u v = true
    let C_all : Finset (Fin n) := Hubs.biUnion id
    (∀ v : Fin n, 9 ≤ (D.kOutBall 2 v).card) ∧
    (∀ v ∈ Vminus, ∃ cyc : Fin 5 → Fin n,
      Function.Injective cyc ∧
      Finset.univ.image cyc = D.outNbrs v ∧
      (∀ t : Fin 5, D.outNbrs (cyc t) ∩ D.outNbrs v = {cyc ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩}) ∧
      (∀ t : Fin 5, D.outNbrs (cyc t) \ D.outNbrs v = D.kOutBall 2 v \ D.outNbrs v) ∧
      (D.kOutBall 2 v \ D.outNbrs v).card = 4) ∧
    ((∀ v1 ∈ Vminus, ∀ v2 ∈ Vminus, (D.outNbrs v1 ∩ D.outNbrs v2).Nonempty → D.outNbrs v1 = D.outNbrs v2) ∧
     (∀ v ∈ Vminus, ∀ w ∈ D.outNbrs v, 11 ≤ (D.kOutBall 2 w).card)) ∧
    (∀ C ∈ Hubs, C.card = 5) ∧
    (∀ C1 ∈ Hubs, ∀ C2 ∈ Hubs, C1 ≠ C2 → Disjoint C1 C2) ∧
    Disjoint C_all Vminus ∧
    (∑ C ∈ Hubs, (S_hub C).card = Vminus.card) ∧
    (∀ C ∈ Hubs, ∀ w ∈ C, (S_hub C).card + (U_hub C).card + 2 ≤ (D.kInBall 2 w).card) ∧
    (∀ C ∈ Hubs, ∑ w ∈ C, ∑ w' ∈ C, ((if D.cumBall 2 w w' = true then (1 : ℝ) else 0) +
      if D.cumBall 2 w' w = true then 1 else 0) = 20) := by
  intro Vminus Hubs S_hub U_hub C_all
  have hO_sub_H2 : ∀ v : Fin n, D.outNbrs v ⊆ D.kOutBall 2 v := fun v u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
      ⟨1, le_rfl, by omega, u, (Finset.mem_filter.mp hu).2, rfl⟩⟩
  have hH2_ge9 : ∀ v : Fin n, 9 ≤ (D.kOutBall 2 v).card := fun v => by
    by_cases hsink : ∃ w ∈ D.outNbrs v, ∀ u ∈ D.outNbrs v, D.adj w u = false
    · obtain ⟨w, hw, hws⟩ := hsink
      have hdisj : Disjoint (D.outNbrs v) (D.outNbrs w) := Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have h1 := hws u hu1; have h2 := (Finset.mem_filter.mp hu2).2; rw [h1] at h2; cases h2
      have hsub : D.outNbrs v ∪ D.outNbrs w ⊆ D.kOutBall 2 v := fun u hu => by
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact hO_sub_H2 v h1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
            ⟨2, by omega, le_rfl, w, (Finset.mem_filter.mp hw).2, u, (Finset.mem_filter.mp h2).2, rfl⟩⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdisj, hreg5 v, hreg5 w] at hc; omega
    · push Not at hsink
      -- Every `w ∈ O(v)` has `|O(w) ∩ O(v)| ≥ 1` on 5-vertex `QFree(4)`, hence `D[O(v)] ≅ C_5`!
      have hdeg1 : ∀ w ∈ D.outNbrs v, ∃ u ∈ D.outNbrs v, D.adj w u = true := fun w hw => by
        obtain ⟨u, hu, hne⟩ := hsink w hw; exact ⟨u, hu, Bool.eq_true_of_not_eq_false hne⟩
      -- Walk in `O(v)` finds a 5-cycle `f : Fin 5 → Fin n`!
      obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by rw [hreg5 v]; omega : 0 < (D.outNbrs v).card)
      let seq : ℕ → { u : Fin n // u ∈ D.outNbrs v } :=
        Nat.rec ⟨w0, hw0⟩ fun _ x => ⟨(hdeg1 x.1 x.2).choose, (hdeg1 x.1 x.2).choose_spec.1⟩
      have hadj : ∀ t, D.adj (seq t).1 (seq (t + 1)).1 = true := fun t => (hdeg1 (seq t).1 (seq t).2).choose_spec.2
      have hwalk : ∀ a t, D.hasWalk t (seq a).1 (seq (a + t)).1 := fun a t => by
        induction t with | zero => rfl | succ t ih => exact D.hasWalk_trans ih ⟨_, hadj (a + t), rfl⟩
      have hnotinj : ¬Function.Injective (fun i : Fin 6 => seq i.val) := fun hinj => by
        have := Fintype.card_le_of_injective _ hinj; simp [hreg5 v] at this
      obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hnotinj
      have hex : ∃ a b : Fin 6, a.val < b.val ∧ (seq a.val).1 = (seq b.val).1 := by
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
        · exact ⟨i, j, h, congrArg Subtype.val heq⟩
        · exact ⟨j, i, h, (congrArg Subtype.val heq).symm⟩
      obtain ⟨a, b, hab, heq'⟩ := hex
      have hdiff5 : b.val - a.val = 5 := by
        have hge5 : 5 ≤ b.val - a.val := by
          by_contra hlt5
          have hw := hwalk a.val (b.val - a.val)
          rw [show a.val + (b.val - a.val) = b.val by omega, ← heq'] at hw
          exact hfree ⟨b.val - a.val, by omega, by omega, (seq a.val).1, hw⟩
        have := b.isLt; omega
      -- Now `seq 0, seq 1, seq 2, seq 3, seq 4` is a spanning 5-cycle of `O(v)`, and has NO chords!
      have ha0 : a.val = 0 := by have := b.isLt; omega
      have hb5 : b.val = 5 := by omega
      let cyc : Fin 5 → Fin n := fun t => (seq t.val).1
      have hcyc_mem : ∀ t : Fin 5, cyc t ∈ D.outNbrs v := fun t => (seq t.val).2
      have hcyc_adj : ∀ t : Fin 5, D.adj (cyc t) (cyc ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) = true := fun t => by
        by_cases h4 : t.val < 4
        · have : (t.val + 1) % 5 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          dsimp only [cyc]; rw [this]; exact hadj t.val
        · have ht4 : t.val = 4 := by have := t.isLt; omega
          have h0 : (t.val + 1) % 5 = 0 := by rw [ht4]
          dsimp only [cyc]; rw [h0, ht4]
          have h5 : (seq 5).1 = (seq 0).1 := by rw [← hb5, ← ha0]; exact heq'.symm
          rw [← h5]; exact hadj 4
      have hcyc_inj : Function.Injective cyc := by
        have hlt : ∀ t1 t2 : Fin 5, t1 < t2 → cyc t1 ≠ cyc t2 := fun t1 t2 h12 heq12 => by
          have hw := hwalk t1.val (t2.val - t1.val)
          change (seq t1.val).1 = (seq t2.val).1 at heq12
          rw [show t1.val + (t2.val - t1.val) = t2.val by omega, ← heq12] at hw
          exact hfree ⟨t2.val - t1.val, by omega, by have := t2.isLt; omega, (seq t1.val).1, hw⟩
        intro t1 t2 h; rcases lt_trichotomy t1 t2 with h1 | rfl | h2
        · exact absurd h (hlt t1 t2 h1)
        · rfl
        · exact absurd h.symm (hlt t2 t1 h2)
      have hcyc_surj : Finset.univ.image cyc = D.outNbrs v :=
        Finset.eq_of_subset_of_card_le (fun u hu => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu; exact hcyc_mem t)
          (by rw [Finset.card_image_of_injective _ hcyc_inj, Finset.card_univ, Fintype.card_fin, hreg5 v])
      -- No chords: `O(cyc 0) ∩ O(v) = {cyc 1}`, so `|O(cyc 0) \ O(v)| = 4`!
      have hchord : D.outNbrs (cyc 0) ∩ D.outNbrs v = {cyc 1} := by
        ext u; rw [← hcyc_surj]; simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨h0u, ⟨t, rfl⟩⟩
          fin_cases t
          · change D.adj (cyc 0) (cyc 0) = true at h0u; rw [D.irrefl] at h0u; cases h0u
          · rfl
          · exfalso; exact hfree ⟨4, by omega, le_rfl, cyc 0, ⟨cyc 2, h0u, cyc 3, hcyc_adj 2, cyc 4, hcyc_adj 3, cyc 0, hcyc_adj 4, rfl⟩⟩
          · exfalso; exact hfree ⟨3, by omega, by omega, cyc 0, ⟨cyc 3, h0u, cyc 4, hcyc_adj 3, cyc 0, hcyc_adj 4, rfl⟩⟩
          · exfalso; exact hfree ⟨2, by omega, by omega, cyc 0, ⟨cyc 4, h0u, cyc 0, hcyc_adj 4, rfl⟩⟩
        · rintro rfl; exact ⟨hcyc_adj 0, 1, rfl⟩
      have hsub : D.outNbrs v ∪ (D.outNbrs (cyc 0) \ D.outNbrs v) ⊆ D.kOutBall 2 v := fun u hu => by
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact hO_sub_H2 v h1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
            ⟨2, by omega, le_rfl, cyc 0, (Finset.mem_filter.mp (hcyc_mem 0)).2, u, (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2, rfl⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff] at hc
      have hsp := Finset.card_inter_add_card_sdiff (D.outNbrs (cyc 0)) (D.outNbrs v)
      rw [hchord, Finset.card_singleton, hreg5 (cyc 0)] at hsp
      rw [hreg5 v] at hc; omega
  -- Exact structural characterization of every deficit vertex `v ∈ Vminus` (`|H2 v| = 9`):
  have hVminus_struct : ∀ v ∈ Vminus,
      ∃ cyc : Fin 5 → Fin n,
        Function.Injective cyc ∧
        Finset.univ.image cyc = D.outNbrs v ∧
        (∀ t : Fin 5, D.outNbrs (cyc t) ∩ D.outNbrs v = {cyc ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩}) ∧
        (∀ t : Fin 5, D.outNbrs (cyc t) \ D.outNbrs v = D.kOutBall 2 v \ D.outNbrs v) ∧
        (D.kOutBall 2 v \ D.outNbrs v).card = 4 := by
    intro v hv
    have hv9 : (D.kOutBall 2 v).card = 9 := (Finset.mem_filter.mp hv).2
    have hZ4 : (D.kOutBall 2 v \ D.outNbrs v).card = 4 := by
      have h := Finset.card_sdiff_add_card_eq_card (hO_sub_H2 v); rw [hreg5 v, hv9] at h; omega
    have hdeg1 : ∀ w ∈ D.outNbrs v, ∃ u ∈ D.outNbrs v, D.adj w u = true := fun w hw => by
      by_contra hnone; push Not at hnone
      have hdisj : Disjoint (D.outNbrs v) (D.outNbrs w) := Finset.disjoint_left.mpr fun u hu1 hu2 =>
        Bool.false_ne_true ((Bool.eq_false_iff.mpr (hnone u hu1)).symm.trans (Finset.mem_filter.mp hu2).2)
      have hsub : D.outNbrs v ∪ D.outNbrs w ⊆ D.kOutBall 2 v := fun u hu => by
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact hO_sub_H2 v h1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
            ⟨2, by omega, le_rfl, w, (Finset.mem_filter.mp hw).2, u, (Finset.mem_filter.mp h2).2, rfl⟩⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdisj, hreg5 v, hreg5 w, hv9] at hc; omega
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by rw [hreg5 v]; omega : 0 < (D.outNbrs v).card)
    let seq : ℕ → { u : Fin n // u ∈ D.outNbrs v } :=
      Nat.rec ⟨w0, hw0⟩ fun _ x => ⟨(hdeg1 x.1 x.2).choose, (hdeg1 x.1 x.2).choose_spec.1⟩
    have hadj : ∀ t, D.adj (seq t).1 (seq (t + 1)).1 = true := fun t => (hdeg1 (seq t).1 (seq t).2).choose_spec.2
    have hwalk : ∀ a t, D.hasWalk t (seq a).1 (seq (a + t)).1 := fun a t => by
      induction t with | zero => rfl | succ t ih => exact D.hasWalk_trans ih ⟨_, hadj (a + t), rfl⟩
    have hnotinj : ¬Function.Injective (fun i : Fin 6 => seq i.val) := fun hinj => by
      have := Fintype.card_le_of_injective _ hinj; simp [hreg5 v] at this
    obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hnotinj
    have hex : ∃ a b : Fin 6, a.val < b.val ∧ (seq a.val).1 = (seq b.val).1 := by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact ⟨i, j, h, congrArg Subtype.val heq⟩
      · exact ⟨j, i, h, (congrArg Subtype.val heq).symm⟩
    obtain ⟨a, b, hab, heq'⟩ := hex
    have hdiff5 : b.val - a.val = 5 := by
      have hge5 : 5 ≤ b.val - a.val := by
        by_contra hlt5
        have hw := hwalk a.val (b.val - a.val)
        rw [show a.val + (b.val - a.val) = b.val by omega, ← heq'] at hw
        exact hfree ⟨b.val - a.val, by omega, by omega, (seq a.val).1, hw⟩
      have := b.isLt; omega
    have ha0 : a.val = 0 := by have := b.isLt; omega
    have hb5 : b.val = 5 := by omega
    let cyc : Fin 5 → Fin n := fun t => (seq t.val).1
    have hcyc_mem : ∀ t : Fin 5, cyc t ∈ D.outNbrs v := fun t => (seq t.val).2
    have hcyc_adj : ∀ t : Fin 5, D.adj (cyc t) (cyc ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) = true := fun t => by
      by_cases h4 : t.val < 4
      · have : (t.val + 1) % 5 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [cyc]; rw [this]; exact hadj t.val
      · have ht4 : t.val = 4 := by have := t.isLt; omega
        have h0 : (t.val + 1) % 5 = 0 := by rw [ht4]
        dsimp only [cyc]; rw [h0, ht4]
        have h5 : (seq 5).1 = (seq 0).1 := by rw [← hb5, ← ha0]; exact heq'.symm
        rw [← h5]; exact hadj 4
    have hcyc_inj : Function.Injective cyc := by
      have hlt : ∀ t1 t2 : Fin 5, t1 < t2 → cyc t1 ≠ cyc t2 := fun t1 t2 h12 heq12 => by
        have hw := hwalk t1.val (t2.val - t1.val)
        change (seq t1.val).1 = (seq t2.val).1 at heq12
        rw [show t1.val + (t2.val - t1.val) = t2.val by omega, ← heq12] at hw
        exact hfree ⟨t2.val - t1.val, by omega, by have := t2.isLt; omega, (seq t1.val).1, hw⟩
      intro t1 t2 h; rcases lt_trichotomy t1 t2 with h1 | rfl | h2
      · exact absurd h (hlt t1 t2 h1)
      · rfl
      · exact absurd h.symm (hlt t2 t1 h2)
    have hcyc_surj : Finset.univ.image cyc = D.outNbrs v :=
      Finset.eq_of_subset_of_card_le (fun u hu => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu; exact hcyc_mem t)
        (by rw [Finset.card_image_of_injective _ hcyc_inj, Finset.card_univ, Fintype.card_fin, hreg5 v])
    have hchord : ∀ t : Fin 5, D.outNbrs (cyc t) ∩ D.outNbrs v = {cyc ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩} := fun t => by
      ext u; rw [← hcyc_surj]; simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨htu, ⟨s, rfl⟩⟩
        have hstep_walk : ∀ (k : ℕ) (a : Fin 5), D.hasWalk k (cyc a) (cyc ⟨(a.val + k) % 5, Nat.mod_lt _ (by omega)⟩) := by
          intro k; induction k with
          | zero => intro a; simp [Nat.mod_eq_of_lt a.isLt]; rfl
          | succ k ihk =>
              intro a
              have h1 := ihk a
              let xk : Fin 5 := ⟨(a.val + k) % 5, Nat.mod_lt _ (by omega)⟩
              have h2 := hcyc_adj xk
              have hfin : (⟨(xk.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
                  ⟨(a.val + (k + 1)) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp [xk]; omega)
              rw [hfin] at h2
              exact D.hasWalk_trans h1 ⟨_, h2, rfl⟩
        by_cases h1 : s = ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
        · exact congrArg cyc h1
        · exfalso
          by_cases h0 : s = t
          · subst h0; rw [D.irrefl] at htu; cases htu
          · let d := (t.val + 5 - s.val) % 5
            have hd_rng : 1 ≤ d ∧ d ≤ 3 := by
              have := t.isLt; have := s.isLt
              have hne0 : s.val ≠ t.val := fun h => h0 (Fin.ext h)
              have hne1 : s.val ≠ (t.val + 1) % 5 := fun h => h1 (Fin.ext h)
              dsimp only [d]; omega
            have hback := hstep_walk d s
            have hback_end : (⟨(s.val + d) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = t := by
              apply Fin.ext; dsimp only [d]; have := t.isLt; have := s.isLt; omega
            rw [hback_end] at hback
            exact hfree ⟨d + 1, by omega, by omega, cyc t, ⟨cyc s, htu, hback⟩⟩
      · rintro rfl; exact ⟨hcyc_adj t, ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩, rfl⟩
    have hZ_eq : ∀ t : Fin 5, D.outNbrs (cyc t) \ D.outNbrs v = D.kOutBall 2 v \ D.outNbrs v := fun t => by
      have hsub : D.outNbrs (cyc t) \ D.outNbrs v ⊆ D.kOutBall 2 v \ D.outNbrs v := fun u hu =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
          ⟨2, by omega, le_rfl, cyc t, (Finset.mem_filter.mp (hcyc_mem t)).2, u,
           (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2, rfl⟩⟩, (Finset.mem_sdiff.mp hu).2⟩
      have hcard : (D.outNbrs (cyc t) \ D.outNbrs v).card = 4 := by
        have h := Finset.card_inter_add_card_sdiff (D.outNbrs (cyc t)) (D.outNbrs v)
        rw [hchord t, Finset.card_singleton, hreg5 (cyc t)] at h; omega
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨cyc, hcyc_inj, hcyc_surj, hchord, hZ_eq, hZ4⟩
  -- Step 2: Hub rigidity (unique successor determined purely by `w`!), pairwise disjointness, & `|H2 w| ≥ 11`!
  have hhub_disj_and_surplus :
      (∀ v1 ∈ Vminus, ∀ v2 ∈ Vminus, (D.outNbrs v1 ∩ D.outNbrs v2).Nonempty → D.outNbrs v1 = D.outNbrs v2) ∧
      (∀ v ∈ Vminus, ∀ w ∈ D.outNbrs v, 11 ≤ (D.kOutBall 2 w).card) := by
    have huniq_succ : ∀ v ∈ Vminus, ∀ (cyc : Fin 5 → Fin n),
        Function.Injective cyc → Finset.univ.image cyc = D.outNbrs v →
        (∀ t : Fin 5, D.outNbrs (cyc t) ∩ D.outNbrs v = {cyc ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩}) →
        (∀ t : Fin 5, D.outNbrs (cyc t) \ D.outNbrs v = D.kOutBall 2 v \ D.outNbrs v) →
        (D.kOutBall 2 v \ D.outNbrs v).card = 4 →
        ∀ t : Fin 5, ∀ u ∈ D.outNbrs (cyc t),
          (D.outNbrs u ∩ D.outNbrs (cyc t)).card = 4 ↔ u = cyc ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := by
      intro v _ cyc hcinj hcsurj hchord hZeq hZ4 t u hu
      set w := cyc t
      set w1 := cyc ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
      set Z := D.kOutBall 2 v \ D.outNbrs v
      have hOw_eq : D.outNbrs w = insert w1 Z := by
        have h1 : D.outNbrs w = (D.outNbrs w ∩ D.outNbrs v) ∪ (D.outNbrs w \ D.outNbrs v) := by
          ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        rw [h1, hchord t, hZeq t, Finset.singleton_union]
      have hw1_notZ : w1 ∉ Z := fun h => (Finset.mem_sdiff.mp h).2 (hcsurj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hw1_sub : Z ⊆ D.outNbrs w1 := fun z hz => by
        rw [← hZeq ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩] at hz
        exact (Finset.mem_sdiff.mp hz).1
      have hw1_deg4 : (D.outNbrs w1 ∩ D.outNbrs w).card = 4 := by
        have heq : D.outNbrs w1 ∩ D.outNbrs w = Z := by
          rw [hOw_eq]; ext z; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hz1, rfl | hzZ⟩
            · have := (Finset.mem_filter.mp hz1).2; rw [D.irrefl] at this; cases this
            · exact hzZ
          · intro hzZ; exact ⟨hw1_sub hzZ, Or.inr hzZ⟩
        rw [heq, hZ4]
      constructor
      · intro hdeg4
        rw [hOw_eq] at hu
        rcases Finset.mem_insert.mp hu with rfl | huZ
        · rfl
        · exfalso
          -- `u ∈ Z`: cannot point to `w1` (since `w1 → u`!) and cannot point to `u` (`irrefl`), so `|O(u) ∩ O(w)| ≤ 3`!
          have hsub : D.outNbrs u ∩ D.outNbrs w ⊆ Z.erase u := fun z hz => by
            obtain ⟨hzu, hzw⟩ := Finset.mem_inter.mp hz
            rw [hOw_eq] at hzw
            rcases Finset.mem_insert.mp hzw with rfl | hzZ
            · have h1 := (Finset.mem_filter.mp (hw1_sub huZ)).2
              have h2 := (Finset.mem_filter.mp hzu).2
              rw [D.antisymm w1 u h1] at h2; cases h2
            · refine Finset.mem_erase.mpr ⟨(fun heq => by subst heq; have := (Finset.mem_filter.mp hzu).2; rw [D.irrefl] at this; cases this), hzZ⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem huZ, hZ4] at hc; omega
      · rintro rfl; exact hw1_deg4
    constructor
    · intro v1 hv1 v2 hv2 ⟨w, hw⟩
      obtain ⟨c1, hc1inj, hc1s, hc1ch, hc1Z, hc14⟩ := hVminus_struct v1 hv1
      obtain ⟨c2, hc2inj, hc2s, hc2ch, hc2Z, hc24⟩ := hVminus_struct v2 hv2
      have hw1 : w ∈ Finset.univ.image c1 := hc1s.symm ▸ (Finset.mem_inter.mp hw).1
      have hw2 : w ∈ Finset.univ.image c2 := hc2s.symm ▸ (Finset.mem_inter.mp hw).2
      obtain ⟨t1, _, ht1⟩ := Finset.mem_image.mp hw1
      obtain ⟨t2, _, ht2⟩ := Finset.mem_image.mp hw2
      have hstep : ∀ k : ℕ, c1 ⟨(t1.val + k) % 5, Nat.mod_lt _ (by omega)⟩ =
          c2 ⟨(t2.val + k) % 5, Nat.mod_lt _ (by omega)⟩ := fun k => by
        induction k with
        | zero =>
            simp only [add_zero, Nat.mod_eq_of_lt t1.isLt, Nat.mod_eq_of_lt t2.isLt, Fin.eta]
            exact ht1.trans ht2.symm
        | succ k ih =>
            set s1 : Fin 5 := ⟨(t1.val + k) % 5, Nat.mod_lt _ (by omega)⟩
            set s2 : Fin 5 := ⟨(t2.val + k) % 5, Nat.mod_lt _ (by omega)⟩
            have h1_mem : c1 ⟨(s1.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ ∈ D.outNbrs (c1 s1) :=
              (Finset.mem_inter.mp (by rw [hc1ch s1]; exact Finset.mem_singleton_self _)).1
            have h1_deg : (D.outNbrs (c1 ⟨(s1.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) ∩ D.outNbrs (c1 s1)).card = 4 :=
              (huniq_succ v1 hv1 c1 hc1inj hc1s hc1ch hc1Z hc14 s1 _ h1_mem).mpr rfl
            rw [ih] at h1_mem h1_deg
            have heq := (huniq_succ v2 hv2 c2 hc2inj hc2s hc2ch hc2Z hc24 s2 _ h1_mem).mp h1_deg
            have hm1 : (s1.val + 1) % 5 = (t1.val + (k + 1)) % 5 := by dsimp [s1]; omega
            have hm2 : (s2.val + 1) % 5 = (t2.val + (k + 1)) % 5 := by dsimp [s2]; omega
            simpa only [hm1, hm2] using heq
      rw [← hc1s, ← hc2s]
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        let k := (a.val + 5 - t1.val) % 5
        have hka : (⟨(t1.val + k) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = a := by
          apply Fin.ext; dsimp [k]; have := a.isLt; have := t1.isLt; omega
        exact ⟨⟨(t2.val + k) % 5, Nat.mod_lt _ (by omega)⟩, (hka ▸ hstep k).symm⟩
      · rintro ⟨a, rfl⟩
        let k := (a.val + 5 - t2.val) % 5
        have hka : (⟨(t2.val + k) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = a := by
          apply Fin.ext; dsimp [k]; have := a.isLt; have := t2.isLt; omega
        exact ⟨⟨(t1.val + k) % 5, Nat.mod_lt _ (by omega)⟩, hka ▸ hstep k⟩
    · intro v hv w hw
      obtain ⟨cyc, hcinj, hcsurj, hchord, hZeq, hZ4⟩ := hVminus_struct v hv
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hcsurj.symm ▸ hw)
      set Z := D.kOutBall 2 v \ D.outNbrs v
      obtain ⟨⟨zstar, hzstar_Z, hzstar_sink⟩, _⟩ := qfree_small_subset_exists_sink_and_source D hfree Z
        (Finset.card_pos.mp (by omega)) (by omega)
      set t1 : Fin 5 := ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
      set t2 : Fin 5 := ⟨(t1.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
      have hw1_mem : cyc t1 ∈ D.outNbrs (cyc t) :=
        (Finset.mem_inter.mp (by rw [hchord t]; exact Finset.mem_singleton_self _)).1
      have hw2_mem : cyc t2 ∈ D.outNbrs (cyc t1) :=
        (Finset.mem_inter.mp (by rw [hchord t1]; exact Finset.mem_singleton_self _)).1
      have hzstar_Ow : zstar ∈ D.outNbrs (cyc t) := (Finset.mem_sdiff.mp (hZeq t ▸ hzstar_Z)).1
      -- `O(cyc t)` (5), `O(zstar)` (5), and `{cyc t2}` (1) are pairwise disjoint subsets of `H2 (cyc t)`!
      have hOz_disj_C : Disjoint (D.outNbrs zstar) (D.outNbrs v) := Finset.disjoint_left.mpr fun u hu1 hu2 => by
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (hcsurj.symm ▸ hu2)
        have hsz : zstar ∈ D.outNbrs (cyc s) := (Finset.mem_sdiff.mp (hZeq s ▸ hzstar_Z)).1
        have h1 := (Finset.mem_filter.mp hu1).2
        rw [D.antisymm (cyc s) zstar (Finset.mem_filter.mp hsz).2] at h1; cases h1
      have hOz_disj_Z : Disjoint (D.outNbrs zstar) Z := Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have h1 := hzstar_sink u hu2; have h2 := (Finset.mem_filter.mp hu1).2; rw [h1] at h2; cases h2
      have hOw_sub_CZ : D.outNbrs (cyc t) ⊆ D.outNbrs v ∪ Z := fun u hu => by
        by_cases h : u ∈ D.outNbrs v
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (hZeq t ▸ Finset.mem_sdiff.mpr ⟨hu, h⟩)
      have hdisj1 : Disjoint (D.outNbrs (cyc t)) (D.outNbrs zstar) :=
        (Finset.disjoint_union_left.mpr ⟨hOz_disj_C.symm, hOz_disj_Z.symm⟩).mono_left hOw_sub_CZ
      have hw2_notOw : cyc t2 ∉ D.outNbrs (cyc t) := fun hm => by
        have hmem : cyc t2 ∈ D.outNbrs (cyc t) ∩ D.outNbrs v :=
          Finset.mem_inter.mpr ⟨hm, hcsurj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        rw [hchord t, Finset.mem_singleton] at hmem
        have := congrArg Fin.val (hcinj hmem)
        dsimp only [t1, t2] at this; have := t.isLt; omega
      have hw2_notOz : cyc t2 ∉ D.outNbrs zstar := fun hm =>
        Finset.disjoint_left.mp hOz_disj_C hm (hcsurj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hsub : insert (cyc t2) (D.outNbrs (cyc t) ∪ D.outNbrs zstar) ⊆ D.kOutBall 2 (cyc t) := fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
            ⟨2, by omega, le_rfl, cyc t1, (Finset.mem_filter.mp hw1_mem).2, cyc t2, (Finset.mem_filter.mp hw2_mem).2, rfl⟩⟩
        · rcases Finset.mem_union.mp hu' with h1 | h2
          · exact hO_sub_H2 (cyc t) h1
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
              ⟨2, by omega, le_rfl, zstar, (Finset.mem_filter.mp hzstar_Ow).2, u, (Finset.mem_filter.mp h2).2, rfl⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hw2_notOw, hw2_notOz]),
        Finset.card_union_of_disjoint hdisj1, hreg5 (cyc t), hreg5 zstar] at hc
      omega
  -- Hub properties (`Hubs`, `S_hub`, `U_hub`, `C_all` already introduced above)!
  have hC_card5 : ∀ C ∈ Hubs, C.card = 5 := fun C hC => by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC; exact hreg5 v
  have hHubs_disj : ∀ C1 ∈ Hubs, ∀ C2 ∈ Hubs, C1 ≠ C2 → Disjoint C1 C2 := fun C1 h1 C2 h2 hne => by
    obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨v2, hv2, rfl⟩ := Finset.mem_image.mp h2
    refine Finset.disjoint_left.mpr fun w hw1 hw2 =>
      hne (hhub_disj_and_surplus.1 v1 hv1 v2 hv2 ⟨w, Finset.mem_inter.mpr ⟨hw1, hw2⟩⟩)
  have hCall_disj_Vm : Disjoint C_all Vminus := Finset.disjoint_left.mpr fun w hwC hwV => by
    obtain ⟨C, hC, hw⟩ := Finset.mem_biUnion.mp hwC
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
    have h11 := hhub_disj_and_surplus.2 v hv w hw
    have h9 : (D.kOutBall 2 w).card = 9 := (Finset.mem_filter.mp hwV).2
    omega
  have hVm_part : ∑ C ∈ Hubs, (S_hub C).card = Vminus.card := by
    simp only [Finset.card_eq_sum_ones, S_hub]
    exact Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem D.outNbrs hv) _
  -- Step 3: For every `C ∈ Hubs` and `w ∈ C`, `|H2T w| ≥ |S_hub C| + |U_hub C| + 2`!
  have hhub_bwd_deg : ∀ C ∈ Hubs, ∀ w ∈ C,
      (S_hub C).card + (U_hub C).card + 2 ≤ (D.kInBall 2 w).card := by
    intro C hC w hwC
    obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨cyc, hcinj, hcsurj, hchord, _, _⟩ := hVminus_struct v0 hv0
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hcsurj.symm ▸ hwC)
    set tm1 : Fin 5 := ⟨(t.val + 4) % 5, Nat.mod_lt _ (by omega)⟩
    set tm2 : Fin 5 := ⟨(t.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
    have hadj1 : D.adj (cyc tm1) (cyc t) = true := by
      have hm := (Finset.mem_inter.mp (by rw [hchord tm1]; exact Finset.mem_singleton_self _)).1
      have heq : (⟨(tm1.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = t := by
        apply Fin.ext; dsimp [tm1]; have := t.isLt; omega
      rw [heq] at hm; exact (Finset.mem_filter.mp hm).2
    have hadj2 : D.adj (cyc tm2) (cyc tm1) = true := by
      have hm := (Finset.mem_inter.mp (by rw [hchord tm2]; exact Finset.mem_singleton_self _)).1
      have heq : (⟨(tm2.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = tm1 := by
        apply Fin.ext; dsimp [tm1, tm2]; have := t.isLt; omega
      rw [heq] at hm; exact (Finset.mem_filter.mp hm).2
    let P2 : Finset (Fin n) := {cyc tm1, cyc tm2}
    have hP2_card : P2.card = 2 := Finset.card_pair fun h => by
      have := congrArg Fin.val (hcinj h); dsimp [tm1, tm2] at this; have := t.isLt; omega
    have hP2_subC : P2 ⊆ D.outNbrs v0 := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hcsurj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rw [Finset.mem_singleton.mp hu']; exact hcsurj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hS_disj_C : Disjoint (S_hub (D.outNbrs v0)) (D.outNbrs v0) := Finset.disjoint_left.mpr fun u huS huC =>
      Finset.disjoint_left.mp hCall_disj_Vm (Finset.mem_biUnion.mpr ⟨D.outNbrs v0, hC, huC⟩) (Finset.mem_filter.mp huS).1
    have hU_disj_C : Disjoint (U_hub (D.outNbrs v0)) (D.outNbrs v0) := Finset.disjoint_left.mpr fun u huU huC => by
      obtain ⟨_, v, hvS, huv⟩ := Finset.mem_filter.mp huU
      have hvC : u ∈ D.outNbrs v := (Finset.mem_filter.mp hvS).2.symm ▸ huC
      have hvu : D.adj v u = true := (Finset.mem_filter.mp hvC).2
      rw [D.antisymm v u hvu] at huv; cases huv
    have hS_disj_U : Disjoint (S_hub (D.outNbrs v0)) (U_hub (D.outNbrs v0)) := Finset.disjoint_left.mpr fun u huS huU => by
      obtain ⟨_, v, hvS, huv⟩ := Finset.mem_filter.mp huU
      have hvC : v ∈ D.outNbrs v0 := (Finset.mem_filter.mp huS).2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
      exact Finset.disjoint_left.mp hS_disj_C hvS hvC
    have hsub : S_hub (D.outNbrs v0) ∪ (U_hub (D.outNbrs v0) ∪ P2) ⊆ D.kInBall 2 (cyc t) := fun u hu => by
      rcases Finset.mem_union.mp hu with huS | hu'
      · have hmem : cyc t ∈ D.outNbrs u := (Finset.mem_filter.mp huS).2.symm ▸ hwC
        have huv : D.adj u (cyc t) = true := (Finset.mem_filter.mp hmem).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr ⟨1, le_rfl, by omega, cyc t, huv, rfl⟩⟩
      · rcases Finset.mem_union.mp hu' with huU | huP
        · obtain ⟨_, v, hvS, huv⟩ := Finset.mem_filter.mp huU
          have hmem : cyc t ∈ D.outNbrs v := (Finset.mem_filter.mp hvS).2.symm ▸ hwC
          have hvw : D.adj v (cyc t) = true := (Finset.mem_filter.mp hmem).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr ⟨2, by omega, le_rfl, v, huv, cyc t, hvw, rfl⟩⟩
        · rcases Finset.mem_insert.mp huP with rfl | huP2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr ⟨1, le_rfl, by omega, cyc t, hadj1, rfl⟩⟩
          · rw [Finset.mem_singleton.mp huP2]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr ⟨2, by omega, le_rfl, cyc tm1, hadj2, cyc t, hadj1, rfl⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hS_disj_U, hS_disj_C.mono_right hP2_subC⟩),
      Finset.card_union_of_disjoint (hU_disj_C.mono_right hP2_subC), hP2_card] at hc
    omega
  -- Also intra-hub `M4` sum on any `C ∈ Hubs` equals `20` (complete `J_5 - I_5`!)
  have hhub_intra : ∀ C ∈ Hubs,
      ∑ w ∈ C, ∑ w' ∈ C, ((if D.cumBall 2 w w' = true then (1 : ℝ) else 0) +
        if D.cumBall 2 w' w = true then 1 else 0) = 20 := by
    intro C hC
    obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨cyc, hcinj, hcsurj, hchord, _, _⟩ := hVminus_struct v0 hv0
    have hpair : ∀ t1 t2 : Fin 5, t1 ≠ t2 → D.cumBall 2 (cyc t1) (cyc t2) = true ∨ D.cumBall 2 (cyc t2) (cyc t1) = true := by
      intro t1 t2 hne
      have h1 : ∀ a : Fin 5, D.adj (cyc a) (cyc ⟨(a.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) = true := fun a => by
        have hm : cyc ⟨(a.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ ∈ D.outNbrs (cyc a) ∩ D.outNbrs v0 := by
          rw [hchord a]; exact Finset.mem_singleton_self _
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2
      have hd12 : ∀ a b : Fin 5, (b.val = (a.val + 1) % 5 ∨ b.val = (a.val + 2) % 5) → D.cumBall 2 (cyc a) (cyc b) = true := by
        intro a b hab; rcases hab with h | h
        · have hb : b = ⟨(a.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext h
          rw [hb]; exact cumBall_mpr ⟨1, le_rfl, by omega, _, h1 a, rfl⟩
        · set a1 : Fin 5 := ⟨(a.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
          have hb : b = ⟨(a1.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; dsimp [a1]; have := a.isLt; omega
          rw [hb]; exact cumBall_mpr ⟨2, by omega, le_rfl, cyc a1, h1 a, _, h1 a1, rfl⟩
      have hcases : (t2.val = (t1.val + 1) % 5 ∨ t2.val = (t1.val + 2) % 5) ∨
          (t1.val = (t2.val + 1) % 5 ∨ t1.val = (t2.val + 2) % 5) := by
        have hne_v : t1.val ≠ t2.val := fun h => hne (Fin.ext h)
        have := t1.isLt; have := t2.isLt; omega
      rcases hcases with h | h
      · exact Or.inl (hd12 t1 t2 h)
      · exact Or.inr (hd12 t2 t1 h)
    rw [← hcsurj, Finset.sum_image (fun _ _ _ _ h => hcinj h)]
    simp_rw [Finset.sum_image (fun _ _ _ _ h => hcinj h)]
    have hterm : ∀ t1 t2 : Fin 5,
        ((if D.cumBall 2 (cyc t1) (cyc t2) = true then (1 : ℝ) else 0) +
          if D.cumBall 2 (cyc t2) (cyc t1) = true then 1 else 0) = if t1 = t2 then 0 else 1 := fun t1 t2 => by
      by_cases heq : t1 = t2
      · subst heq
        have hno : D.cumBall 2 (cyc t1) (cyc t1) = false := by
          rw [Bool.eq_false_iff]; intro h
          obtain ⟨k, h1, h2, hw⟩ := cumBall_mp h
          exact hfree ⟨k, h1, by omega, cyc t1, hw⟩
        simp [hno]
      · simp only [heq, ↓reduceIte]
        have hnot_both : ¬(D.cumBall 2 (cyc t1) (cyc t2) = true ∧ D.cumBall 2 (cyc t2) (cyc t1) = true) := by
          rintro ⟨h1, h2⟩
          obtain ⟨k1, h1a, h1b, hw1⟩ := cumBall_mp h1
          obtain ⟨k2, h2a, h2b, hw2⟩ := cumBall_mp h2
          exact hfree ⟨k1 + k2, by omega, by omega, cyc t1, D.hasWalk_trans hw1 hw2⟩
        rcases hpair t1 t2 heq with h1 | h2
        · have hn2 : ¬(D.cumBall 2 (cyc t2) (cyc t1) = true) := fun h => hnot_both ⟨h1, h⟩
          simp [h1, hn2]
        · have hn1 : ¬(D.cumBall 2 (cyc t1) (cyc t2) = true) := fun h => hnot_both ⟨h, h2⟩
          simp [hn1, h2]
    simp_rw [hterm]
    have hsum5 : ∀ t1 : Fin 5, ∑ t2 : Fin 5, (if t1 = t2 then (0 : ℝ) else 1) = 4 := fun t1 => by
      have hsplit : ∑ t2 : Fin 5, (if t1 = t2 then (0 : ℝ) else 1) =
          (∑ _t2 : Fin 5, (1 : ℝ)) - ∑ t2 : Fin 5, (if t1 = t2 then (1 : ℝ) else 0) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t2 _ => by split_ifs <;> ring
      rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]; norm_num
    simp_rw [hsum5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  exact ⟨hH2_ge9, hVminus_struct, hhub_disj_and_surplus, hC_card5, hHubs_disj, hCall_disj_Vm, hVm_part, hhub_bwd_deg, hhub_intra⟩

private lemma fiveOutReg_master_quadratic {n : ℕ} (D : OrientedDigraph n)
    (hreg5 : ∀ v : Fin n, (D.outNbrs v).card = 5) :
    let Vminus : Finset (Fin n) := Finset.univ.filter fun v => (D.kOutBall 2 v).card = 9
    let Hubs : Finset (Finset (Fin n)) := Vminus.image D.outNbrs
    let S_hub (C : Finset (Fin n)) : Finset (Fin n) := Vminus.filter fun v => D.outNbrs v = C
    let U_hub (C : Finset (Fin n)) : Finset (Fin n) := Finset.univ.filter fun u => ∃ v ∈ S_hub C, D.adj u v = true
    let C_all : Finset (Fin n) := Hubs.biUnion id
    let e (v : Fin n) : ℝ :=
      if v ∈ Vminus then 0
      else if v ∈ C_all then ((D.kOutBall 2 v).card : ℝ) - 11
      else ((D.kOutBall 2 v).card : ℝ) - 10
    let tC (C : Finset (Fin n)) : ℝ := max 0 ((((S_hub C).card : ℝ) + ((U_hub C).card : ℝ) - 7) / 16)
    let phi (k u : ℕ) : ℝ := 2 * (5 - (k : ℝ)) + (5 / 16 : ℝ) * (max 0 ((k : ℝ) + (u : ℝ) - 7)) ^ 2
    let x (v : Fin n) : ℝ := 1 + ∑ C ∈ Hubs, if v ∈ C then tC C else 0
    let M4 (u v : Fin n) : ℝ := (if D.cumBall 2 u v = true then 1 else 0) + (if D.cumBall 2 v u = true then 1 else 0)
    (∀ v ∈ Vminus, ∀ w ∈ D.outNbrs v, 11 ≤ (D.kOutBall 2 w).card) →
    (∀ C ∈ Hubs, C.card = 5) →
    (∀ C1 ∈ Hubs, ∀ C2 ∈ Hubs, C1 ≠ C2 → Disjoint C1 C2) →
    Disjoint C_all Vminus →
    (∑ C ∈ Hubs, (S_hub C).card = Vminus.card) →
    (∀ C ∈ Hubs, ∀ w ∈ C, (S_hub C).card + (U_hub C).card + 2 ≤ (D.kInBall 2 w).card) →
    (∀ C ∈ Hubs, ∑ w ∈ C, ∑ w' ∈ C, M4 w w' = 20) →
    2 * (∑ v : Fin n, e v) + ∑ C ∈ Hubs, phi (S_hub C).card (U_hub C).card ≤
      (∑ u : Fin n, ∑ v : Fin n, M4 u v * x u * x v) - 20 * ∑ v : Fin n, (x v) ^ 2 := by
  intro Vminus Hubs S_hub U_hub C_all e tC phi x M4 hhub_surplus hC_card5 hHubs_disj hCall_disj_Vm hVm_part hhub_bwd_deg hhub_intra
  have hM4_symm : ∀ u v, M4 u v = M4 v u := fun u v => by dsimp [M4]; ring
  have hM4_nn : ∀ u v, 0 ≤ M4 u v := fun u v => by dsimp [M4]; split_ifs <;> norm_num
  let δ (v : Fin n) : ℝ := ∑ C ∈ Hubs, if v ∈ C then tC C else 0
  have hδ_sq : ∑ v : Fin n, (δ v) ^ 2 = ∑ C ∈ Hubs, 5 * (tC C) ^ 2 := by
    have h1 : ∀ v : Fin n, (δ v) ^ 2 = ∑ C ∈ Hubs, if v ∈ C then (tC C) ^ 2 else 0 := fun v => by
      by_cases hv : v ∈ C_all
      · obtain ⟨C0, hC0, hvC0⟩ := Finset.mem_biUnion.mp hv
        change v ∈ C0 at hvC0
        have huniq : ∀ C ∈ Hubs, C ≠ C0 → v ∉ C := fun C hC hne hvC =>
          Finset.disjoint_left.mp (hHubs_disj C hC C0 hC0 hne) hvC hvC0
        have hδ_val : δ v = tC C0 := by
          dsimp only [δ]; rw [Finset.sum_eq_single C0]
          · simp [hvC0]
          · intro C hC hne; simp [huniq C hC hne]
          · intro hm; exact absurd hC0 hm
        rw [hδ_val, Finset.sum_eq_single C0]
        · simp [hvC0]
        · intro C hC hne; simp [huniq C hC hne]
        · intro hm; exact absurd hC0 hm
      · have hnone : ∀ C ∈ Hubs, v ∉ C := fun C hC hvC => hv (Finset.mem_biUnion.mpr ⟨C, hC, hvC⟩)
        have hδ0 : δ v = 0 := Finset.sum_eq_zero fun C hC => by simp [hnone C hC]
        rw [hδ0, zero_pow (by norm_num)]
        symm; exact Finset.sum_eq_zero fun C hC => by simp [hnone C hC]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun v : Fin n => v ∈ C) = C := by ext v; simp
    rw [hf, Finset.sum_const, hC_card5 C hC, nsmul_eq_mul]; push_cast; ring
  have hM4_row : ∀ u : Fin n, ∑ v : Fin n, M4 u v = ((D.kOutBall 2 u).card : ℝ) + ((D.kInBall 2 u).card : ℝ) := fun u => by
    simp_rw [M4, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hbase : (∑ u : Fin n, ∑ v : Fin n, M4 u v) - 20 * (n : ℝ) =
      2 * (∑ v : Fin n, e v) + ∑ C ∈ Hubs, 2 * (5 - ((S_hub C).card : ℝ)) := by
    have htot_H2 : ∑ u : Fin n, ∑ v : Fin n, M4 u v = 2 * ∑ u : Fin n, ((D.kOutBall 2 u).card : ℝ) := by
      have hsym : ∑ u : Fin n, ∑ v : Fin n, (if D.cumBall 2 v u = true then (1 : ℝ) else 0) =
          ∑ u : Fin n, ∑ v : Fin n, (if D.cumBall 2 u v = true then (1 : ℝ) else 0) := Finset.sum_comm
      simp_rw [M4, Finset.sum_add_distrib, hsym, ← two_mul]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have hCall_card : C_all.card = 5 * Hubs.card := by
      dsimp only [C_all]
      rw [Finset.card_biUnion (t := id) (fun C1 h1 C2 h2 hne => hHubs_disj C1 h1 C2 h2 hne)]
      calc ∑ C ∈ Hubs, C.card = ∑ _C ∈ Hubs, 5 := Finset.sum_congr rfl fun C hC => hC_card5 C hC
        _ = 5 * Hubs.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hdiff_pt : ∀ v : Fin n, ((D.kOutBall 2 v).card : ℝ) - 10 =
        e v + (if v ∈ C_all then 1 else 0) - (if v ∈ Vminus then 1 else 0) := fun v => by
      dsimp only [e]
      by_cases h1 : v ∈ Vminus
      · have hnot : v ∉ C_all := fun h => Finset.disjoint_left.mp hCall_disj_Vm h h1
        have h9 : (D.kOutBall 2 v).card = 9 := (Finset.mem_filter.mp h1).2
        simp only [h1, hnot, ↓reduceIte, h9]; norm_num
      · simp only [h1, ↓reduceIte]; split_ifs <;> ring
    have hsum_diff : ∑ v : Fin n, (((D.kOutBall 2 v).card : ℝ) - 10) =
        (∑ v : Fin n, e v) + (C_all.card : ℝ) - (Vminus.card : ℝ) := by
      simp_rw [hdiff_pt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter]
      have hf1 : (Finset.univ.filter fun v : Fin n => v ∈ C_all) = C_all := by ext v; simp
      have hf2 : (Finset.univ.filter fun v : Fin n => v ∈ Vminus) = Vminus := by ext v; simp
      rw [hf1, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
    have hsum_hubs : ∑ C ∈ Hubs, (2 * (5 - ((S_hub C).card : ℝ))) = 2 * ((C_all.card : ℝ) - (Vminus.card : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, hVm_part, hCall_card]
      push_cast; ring
    rw [htot_H2, hsum_hubs]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_diff
    linarith
  have hlin_ge : ∑ C ∈ Hubs, 10 * tC C * (((S_hub C).card : ℝ) + ((U_hub C).card : ℝ) - 7) ≤
      2 * ∑ u : Fin n, (∑ v : Fin n, M4 u v - 20) * δ u := by
    have hrewrite : ∑ u : Fin n, (∑ v : Fin n, M4 u v - 20) * δ u =
        ∑ C ∈ Hubs, tC C * ∑ u ∈ C, (∑ v : Fin n, M4 u v - 20) := by
      have h1 : ∀ u : Fin n, (∑ v : Fin n, M4 u v - 20) * δ u =
          ∑ C ∈ Hubs, if u ∈ C then tC C * (∑ v : Fin n, M4 u v - 20) else 0 := fun u => by
        dsimp only [δ]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ => by split_ifs <;> ring
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr (by ext u; simp) fun _ _ => rfl
    rw [hrewrite, Finset.mul_sum]
    refine Finset.sum_le_sum fun C hC => ?_
    have hC_sum_ge : 5 * (((S_hub C).card : ℝ) + ((U_hub C).card : ℝ) - 7) ≤ ∑ u ∈ C, (∑ v : Fin n, M4 u v - 20) := by
      obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hC
      have hpt : ∀ u ∈ D.outNbrs v0, (((S_hub (D.outNbrs v0)).card : ℝ) + ((U_hub (D.outNbrs v0)).card : ℝ) - 7) ≤
          ∑ v : Fin n, M4 u v - 20 := fun u hu => by
        rw [hM4_row u]
        have h11 : (11 : ℝ) ≤ ((D.kOutBall 2 u).card : ℝ) := by exact_mod_cast hhub_surplus v0 hv0 u hu
        have hbwd : ((S_hub (D.outNbrs v0)).card : ℝ) + ((U_hub (D.outNbrs v0)).card : ℝ) + 2 ≤ ((D.kInBall 2 u).card : ℝ) := by
          have := hhub_bwd_deg (D.outNbrs v0) hC u hu; exact_mod_cast this
        linarith
      calc 5 * (((S_hub (D.outNbrs v0)).card : ℝ) + ((U_hub (D.outNbrs v0)).card : ℝ) - 7)
          = ∑ _u ∈ D.outNbrs v0, (((S_hub (D.outNbrs v0)).card : ℝ) + ((U_hub (D.outNbrs v0)).card : ℝ) - 7) := by
              rw [Finset.sum_const, hreg5 v0, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ u ∈ D.outNbrs v0, (∑ v : Fin n, M4 u v - 20) := Finset.sum_le_sum hpt
    have ht_nn : 0 ≤ tC C := le_max_left _ _
    nlinarith
  have hquad_δ : ∑ C ∈ Hubs, 20 * (tC C) ^ 2 ≤ ∑ u : Fin n, ∑ v : Fin n, M4 u v * δ u * δ v := by
    have hexp : ∑ u : Fin n, ∑ v : Fin n, M4 u v * δ u * δ v =
        ∑ C1 ∈ Hubs, ∑ C2 ∈ Hubs, tC C1 * tC C2 * ∑ u ∈ C1, ∑ v ∈ C2, M4 u v := by
      have h1 : ∀ u v : Fin n, M4 u v * δ u * δ v =
          ∑ C1 ∈ Hubs, ∑ C2 ∈ Hubs, (if u ∈ C1 then tC C1 else 0) * (if v ∈ C2 then tC C2 else 0) * M4 u v := fun u v => by
        dsimp only [δ]
        calc M4 u v * (∑ C1 ∈ Hubs, if u ∈ C1 then tC C1 else 0) * (∑ C2 ∈ Hubs, if v ∈ C2 then tC C2 else 0)
            = (∑ C1 ∈ Hubs, M4 u v * (if u ∈ C1 then tC C1 else 0)) * (∑ C2 ∈ Hubs, if v ∈ C2 then tC C2 else 0) := by
                conv_lhs => arg 1; rw [Finset.mul_sum]
          _ = ∑ C1 ∈ Hubs, (M4 u v * (if u ∈ C1 then tC C1 else 0)) * (∑ C2 ∈ Hubs, if v ∈ C2 then tC C2 else 0) :=
                Finset.sum_mul _ _ _
          _ = ∑ C1 ∈ Hubs, ∑ C2 ∈ Hubs, (if u ∈ C1 then tC C1 else 0) * (if v ∈ C2 then tC C2 else 0) * M4 u v := by
                refine Finset.sum_congr rfl fun C1 _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun C2 _ => by ring
      simp_rw [h1]
      calc ∑ u : Fin n, ∑ v : Fin n, ∑ C1 ∈ Hubs, ∑ C2 ∈ Hubs, (if u ∈ C1 then tC C1 else 0) * (if v ∈ C2 then tC C2 else 0) * M4 u v
          = ∑ u : Fin n, ∑ C1 ∈ Hubs, ∑ v : Fin n, ∑ C2 ∈ Hubs, (if u ∈ C1 then tC C1 else 0) * (if v ∈ C2 then tC C2 else 0) * M4 u v :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ C1 ∈ Hubs, ∑ u : Fin n, ∑ v : Fin n, ∑ C2 ∈ Hubs, (if u ∈ C1 then tC C1 else 0) * (if v ∈ C2 then tC C2 else 0) * M4 u v :=
              Finset.sum_comm
        _ = ∑ C1 ∈ Hubs, ∑ u : Fin n, ∑ C2 ∈ Hubs, ∑ v : Fin n, (if u ∈ C1 then tC C1 else 0) * (if v ∈ C2 then tC C2 else 0) * M4 u v :=
              Finset.sum_congr rfl fun C1 _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ C1 ∈ Hubs, ∑ C2 ∈ Hubs, ∑ u : Fin n, ∑ v : Fin n, (if u ∈ C1 then tC C1 else 0) * (if v ∈ C2 then tC C2 else 0) * M4 u v :=
              Finset.sum_congr rfl fun C1 _ => Finset.sum_comm
        _ = ∑ C1 ∈ Hubs, ∑ C2 ∈ Hubs, tC C1 * tC C2 * ∑ u ∈ C1, ∑ v ∈ C2, M4 u v := by
              refine Finset.sum_congr rfl fun C1 _ => Finset.sum_congr rfl fun C2 _ => ?_
              rw [Finset.mul_sum]
              have hf1 : ∑ u : Fin n, ∑ v : Fin n, (if u ∈ C1 then tC C1 else 0) * (if v ∈ C2 then tC C2 else 0) * M4 u v =
                  ∑ u ∈ C1, ∑ v ∈ C2, tC C1 * tC C2 * M4 u v := by
                have hinner : ∀ u : Fin n, ∑ v : Fin n, (if u ∈ C1 then tC C1 else 0) * (if v ∈ C2 then tC C2 else 0) * M4 u v =
                    if u ∈ C1 then ∑ v ∈ C2, tC C1 * tC C2 * M4 u v else 0 := fun u => by
                  by_cases hu : u ∈ C1
                  · simp only [hu, ↓reduceIte]
                    have hpt : ∀ v : Fin n, tC C1 * (if v ∈ C2 then tC C2 else 0) * M4 u v =
                        if v ∈ C2 then tC C1 * tC C2 * M4 u v else 0 := fun v => by split_ifs <;> ring
                    simp_rw [hpt, ← Finset.sum_filter]; refine Finset.sum_congr (by ext v; simp) fun _ _ => rfl
                  · simp [hu]
                simp_rw [hinner, ← Finset.sum_filter]; refine Finset.sum_congr (by ext u; simp) fun _ _ => rfl
              rw [hf1]; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    rw [hexp]
    have htC_nn : ∀ C : Finset (Fin n), 0 ≤ tC C := fun C => le_max_left _ _
    refine Finset.sum_le_sum fun C1 hC1 => ?_
    have hdiag_le : tC C1 * tC C1 * (∑ u ∈ C1, ∑ v ∈ C1, M4 u v) ≤
        ∑ C2 ∈ Hubs, tC C1 * tC C2 * ∑ u ∈ C1, ∑ v ∈ C2, M4 u v :=
      Finset.single_le_sum (f := fun C2 => tC C1 * tC C2 * ∑ u ∈ C1, ∑ v ∈ C2, M4 u v)
        (fun C2 _ => mul_nonneg (mul_nonneg (htC_nn C1) (htC_nn C2))
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hM4_nn _ _)) hC1
    rw [hhub_intra C1 hC1] at hdiag_le; linarith [sq (tC C1)]
  have hexpand : (∑ u : Fin n, ∑ v : Fin n, M4 u v * x u * x v) - 20 * ∑ v : Fin n, (x v) ^ 2 =
      ((∑ u : Fin n, ∑ v : Fin n, M4 u v) - 20 * (n : ℝ)) +
      (2 * ∑ u : Fin n, (∑ v : Fin n, M4 u v - 20) * δ u) +
      ((∑ u : Fin n, ∑ v : Fin n, M4 u v * δ u * δ v) - 20 * ∑ v : Fin n, (δ v) ^ 2) := by
    have hx_def : ∀ v, x v = 1 + δ v := fun _ => rfl
    have hsym_lin : ∑ u : Fin n, ∑ v : Fin n, M4 u v * δ v = ∑ u : Fin n, (∑ v : Fin n, M4 u v) * δ u := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by rw [hM4_symm u v]
    have h1 : ∑ u : Fin n, ∑ v : Fin n, M4 u v * x u * x v =
        (∑ u : Fin n, ∑ v : Fin n, M4 u v) +
        2 * (∑ u : Fin n, (∑ v : Fin n, M4 u v) * δ u) +
        (∑ u : Fin n, ∑ v : Fin n, M4 u v * δ u * δ v) := by
      have hpt : ∀ u v, M4 u v * x u * x v = M4 u v + M4 u v * δ u + M4 u v * δ v + M4 u v * δ u * δ v :=
        fun u v => by rw [hx_def u, hx_def v]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hsym_lin]; ring
    have h2 : ∑ v : Fin n, (x v) ^ 2 = (n : ℝ) + 2 * (∑ v : Fin n, δ v) + ∑ v : Fin n, (δ v) ^ 2 := by
      have hpt : ∀ v, (x v) ^ 2 = 1 + 2 * δ v + (δ v) ^ 2 := fun v => by rw [hx_def v]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h3 : ∑ u : Fin n, (∑ v : Fin n, M4 u v - 20) * δ u =
        (∑ u : Fin n, (∑ v : Fin n, M4 u v) * δ u) - 20 * ∑ u : Fin n, δ u := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hphi_eq : ∑ C ∈ Hubs, phi (S_hub C).card (U_hub C).card =
      (∑ C ∈ Hubs, 2 * (5 - ((S_hub C).card : ℝ))) +
      (∑ C ∈ Hubs, 10 * tC C * (((S_hub C).card : ℝ) + ((U_hub C).card : ℝ) - 7)) +
      ((∑ C ∈ Hubs, 20 * (tC C) ^ 2) - 20 * ∑ C ∈ Hubs, 5 * (tC C) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    dsimp only [phi, tC]
    rcases le_total (((S_hub C).card : ℝ) + ((U_hub C).card : ℝ) - 7) 0 with hle | hge
    · rw [max_eq_left hle, max_eq_left (div_nonpos_of_nonpos_of_nonneg hle (by norm_num))]; ring
    · rw [max_eq_right hge, max_eq_right (div_nonneg hge (by norm_num))]; ring
  rw [hexpand, hbase, hδ_sq, hphi_eq]; linarith

private lemma bad_hub_arith_cw (k u a w c : ℕ)
    (hcls : (6 ≤ k ∧ k ≤ 10 ∧ u = 2) ∨ (6 ≤ k ∧ k ≤ 9 ∧ u = 3))
    (hka : k ≤ u * a) (hw1 : 1 ≤ w) (hwu : w ≤ u) (hca : a ≤ c)
    (hfull : w = u → c = k) (hmid : w = 2 → u = 3 → k ≤ c + a) :
    (1 : ℝ) ≤ (c : ℝ) - (w : ℝ) ∧
    -(2 * (5 - (k : ℝ)) + (5 / 16 : ℝ) * (max 0 ((k : ℝ) + (u : ℝ) - 7)) ^ 2) / 2 + 13 / 32 ≤
      (c : ℝ) - (w : ℝ) := by
  rcases hcls with ⟨hk6, hk10, rfl⟩ | ⟨hk6, hk9, rfl⟩
  · rcases (show w = 1 ∨ w = 2 by omega) with rfl | rfl
    · have h2c : k ≤ 2 * c := by omega
      interval_cases k <;>
      · first
        | (have hc5 : (5 : ℝ) ≤ (c : ℝ) := (by exact_mod_cast (show 5 ≤ c by omega)); norm_num; constructor <;> linarith)
        | (have hc4 : (4 : ℝ) ≤ (c : ℝ) := (by exact_mod_cast (show 4 ≤ c by omega)); norm_num; constructor <;> linarith)
        | (have hc3 : (3 : ℝ) ≤ (c : ℝ) := (by exact_mod_cast (show 3 ≤ c by omega)); norm_num; constructor <;> linarith)
    · rw [hfull rfl]
      interval_cases k <;> norm_num
  · rcases (show w = 1 ∨ w = 2 ∨ w = 3 by omega) with rfl | rfl | rfl
    · have h3c : k ≤ 3 * c := by omega
      interval_cases k <;>
      · first
        | (have hc3 : (3 : ℝ) ≤ (c : ℝ) := (by exact_mod_cast (show 3 ≤ c by omega)); constructor <;> (norm_num; linarith))
        | (have hc2 : (2 : ℝ) ≤ (c : ℝ) := (by exact_mod_cast (show 2 ≤ c by omega)); constructor <;> (norm_num; linarith))
    · have h2c : k ≤ 2 * c := by have := hmid rfl rfl; omega
      interval_cases k <;>
      · first
        | (have hc5 : (5 : ℝ) ≤ (c : ℝ) := (by exact_mod_cast (show 5 ≤ c by omega)); constructor <;> (norm_num; linarith))
        | (have hc4 : (4 : ℝ) ≤ (c : ℝ) := (by exact_mod_cast (show 4 ≤ c by omega)); constructor <;> (norm_num; linarith))
        | (have hc3 : (3 : ℝ) ≤ (c : ℝ) := (by exact_mod_cast (show 3 ≤ c by omega)); constructor <;> (norm_num; linarith))
    · rw [hfull rfl]
      interval_cases k <;> norm_num

private lemma bad_hub_arith_q (k u a q : ℕ)
    (hcls : (6 ≤ k ∧ k ≤ 10 ∧ u = 2) ∨ (6 ≤ k ∧ k ≤ 9 ∧ u = 3))
    (hka : k ≤ u * a)
    (hq : a ≤ q ∨ (u = 2 ∧ k - 4 ≤ q) ∨ (u = 3 ∧ 1 ≤ q)) :
    -(2 * (5 - (k : ℝ)) + (5 / 16 : ℝ) * (max 0 ((k : ℝ) + (u : ℝ) - 7)) ^ 2) / 2 ≤ (q : ℝ) := by
  rcases hcls with ⟨hk6, hk10, rfl⟩ | ⟨hk6, hk9, rfl⟩
  · rcases hq with haq | ⟨_, hkq⟩ | ⟨h3, _⟩
    · have h2q : k ≤ 2 * q := by omega
      interval_cases k <;>
      · first
        | (have hq5 : (5 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast (show 5 ≤ q by omega)); norm_num; linarith)
        | (have hq4 : (4 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast (show 4 ≤ q by omega)); norm_num; linarith)
        | (have hq3 : (3 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast (show 3 ≤ q by omega)); norm_num; linarith)
    · interval_cases k <;>
      · first
        | (have hq6 : (6 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast (show 6 ≤ q by omega)); norm_num; linarith)
        | (have hq5 : (5 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast (show 5 ≤ q by omega)); norm_num; linarith)
        | (have hq4 : (4 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast (show 4 ≤ q by omega)); norm_num; linarith)
        | (have hq3 : (3 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast (show 3 ≤ q by omega)); norm_num; linarith)
        | (have hq2 : (2 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast (show 2 ≤ q by omega)); norm_num; linarith)
    · omega
  · rcases hq with haq | ⟨h2, _⟩ | ⟨_, hq1⟩
    · have h3q : k ≤ 3 * q := by omega
      interval_cases k <;>
      · first
        | (have hq3 : (3 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast (show 3 ≤ q by omega)); norm_num; linarith)
        | (have hq2 : (2 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast (show 2 ≤ q by omega)); norm_num; linarith)
    · omega
    · have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      interval_cases k <;> (norm_num; linarith)

/-- **CROWN JEWEL #2A (`V68` Thm 5 Core — Hub-Boosted Rayleigh Inequality at `δ⁺ = 5`):**
    On EVERY finite nonempty strongly connected `5`-out-regular `QFree(4)` digraph `D`,
    the explicit hub-boosted vector `x = 1 + ∑_{C ∈ Hubs} t_C^* 1_C` (`x ≥ 1`) satisfies
    `20 * ∑ v, (x v)^2 ≤ 2 * ∑ u, ∑ v, 1[cumBall 2 u v] * x u * x v`! -/
theorem sc_fiveOutRegular_qfree4_hubBoosted_rayleigh {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hreg5 : ∀ v : Fin n, (D.outNbrs v).card = 5)
    (hsc : ∀ u v : Fin n, ∃ k : ℕ, D.hasWalk k u v) :
    ∃ x : Fin n → ℝ, (∀ v : Fin n, 1 ≤ x v) ∧
      20 * (∑ v : Fin n, (x v) ^ 2) ≤
        2 * ∑ u : Fin n, ∑ v : Fin n, (if D.cumBall 2 u v = true then (1 : ℝ) else 0) * x u * x v := by
  have hminIn1 : ∀ v : Fin n, ∃ u : Fin n, D.adj u v = true := fun v => by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hreg5 v]; omega : 0 < (D.outNbrs v).card)
    have hvw : w ≠ v := fun h => by have := (Finset.mem_filter.mp hw).2; rw [h, D.irrefl] at this; cases this
    obtain ⟨k, hk⟩ := hsc w v
    have hlast : ∀ (s : ℕ) (a b : Fin n), D.hasWalk s a b → a ≠ b → ∃ u, D.adj u b = true := fun s => by
      induction s with
      | zero => intro a b h hne; exact absurd h hne
      | succ s ih =>
          intro a b ⟨z, haz, hzb⟩ _
          by_cases hzb_eq : z = b
          · subst hzb_eq; exact ⟨a, haz⟩
          · exact ih z b hzb hzb_eq
    exact hlast k w v hk hvw
  have hO_sub_H2 : ∀ v : Fin n, D.outNbrs v ⊆ D.kOutBall 2 v := fun v u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
      ⟨1, le_rfl, by omega, u, (Finset.mem_filter.mp hu).2, rfl⟩⟩
  let Vminus : Finset (Fin n) := Finset.univ.filter fun v => (D.kOutBall 2 v).card = 9
  let Hubs : Finset (Finset (Fin n)) := Vminus.image D.outNbrs
  let S_hub (C : Finset (Fin n)) : Finset (Fin n) := Vminus.filter fun v => D.outNbrs v = C
  let U_hub (C : Finset (Fin n)) : Finset (Fin n) := Finset.univ.filter fun u => ∃ v ∈ S_hub C, D.adj u v = true
  let C_all : Finset (Fin n) := Hubs.biUnion id
  obtain ⟨hH2_ge9, hVminus_struct, hhub_disj_and_surplus, hC_card5, hHubs_disj, hCall_disj_Vm,
    hVm_part, hhub_bwd_deg, hhub_intra⟩ := fiveOutReg_hub_structure D hfree hreg5
  let e : Fin n → ℝ := fun v =>
    if v ∈ Vminus then 0
    else if v ∈ C_all then ((D.kOutBall 2 v).card : ℝ) - 11
    else ((D.kOutBall 2 v).card : ℝ) - 10
  have he_nn : ∀ v : Fin n, 0 ≤ e v := fun v => by
    dsimp only [e]; split_ifs with h1 h2
    · exact le_rfl
    · obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hC
      have h11 : (11 : ℝ) ≤ ((D.kOutBall 2 v).card : ℝ) := by exact_mod_cast hhub_disj_and_surplus.2 v0 hv0 v hvC
      linarith
    · have h10 : (10 : ℝ) ≤ ((D.kOutBall 2 v).card : ℝ) := by
        have h9 := hH2_ge9 v
        have hne9 : (D.kOutBall 2 v).card ≠ 9 := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact_mod_cast (show 10 ≤ (D.kOutBall 2 v).card by omega)
      linarith
  let tC (C : Finset (Fin n)) : ℝ := max 0 ((((S_hub C).card : ℝ) + ((U_hub C).card : ℝ) - 7) / 16)
  let phi (k u : ℕ) : ℝ := 2 * (5 - (k : ℝ)) + (5 / 16 : ℝ) * (max 0 ((k : ℝ) + (u : ℝ) - 7)) ^ 2
  let x : Fin n → ℝ := fun v => 1 + ∑ C ∈ Hubs, if v ∈ C then tC C else 0
  have hx_ge1 : ∀ v : Fin n, 1 ≤ x v := fun v => by
    dsimp only [x]
    have hnn : 0 ≤ ∑ C ∈ Hubs, if v ∈ C then tC C else 0 :=
      Finset.sum_nonneg fun C _ => by split_ifs; exact le_max_left _ _; exact le_rfl
    linarith
  refine ⟨x, hx_ge1, ?_⟩
  let M4 (u v : Fin n) : ℝ := (if D.cumBall 2 u v = true then 1 else 0) + (if D.cumBall 2 v u = true then 1 else 0)
  have hquad_eq_M4 : 2 * ∑ u : Fin n, ∑ v : Fin n, (if D.cumBall 2 u v = true then (1 : ℝ) else 0) * x u * x v =
      ∑ u : Fin n, ∑ v : Fin n, M4 u v * x u * x v := by
    have hsym : ∑ u : Fin n, ∑ v : Fin n, (if D.cumBall 2 v u = true then (1 : ℝ) else 0) * x u * x v =
        ∑ u : Fin n, ∑ v : Fin n, (if D.cumBall 2 u v = true then (1 : ℝ) else 0) * x u * x v := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    simp_rw [M4, add_mul, Finset.sum_add_distrib, hsym]; ring
  have hmaster : 2 * (∑ v : Fin n, e v) + ∑ C ∈ Hubs, phi (S_hub C).card (U_hub C).card ≤
      (∑ u : Fin n, ∑ v : Fin n, M4 u v * x u * x v) - 20 * ∑ v : Fin n, (x v) ^ 2 :=
    fiveOutReg_master_quadratic D hreg5 hhub_disj_and_surplus.2 hC_card5 hHubs_disj
      hCall_disj_Vm hVm_part hhub_bwd_deg hhub_intra
  -- Step 5: Classify `Bad := {C ∈ Hubs | phi (|S_C|) (|U_C|) < 0}` — EXACTLY 9 `(k, u)` pairs!
  let Bad : Finset (Finset (Fin n)) := Hubs.filter fun C => phi (S_hub C).card (U_hub C).card < 0
  let Dbad (C : Finset (Fin n)) : ℝ := -phi (S_hub C).card (U_hub C).card / 2
  have hBad_class : ∀ C ∈ Bad,
      (6 ≤ (S_hub C).card ∧ (S_hub C).card ≤ 10 ∧ (U_hub C).card = 2) ∨
      (6 ≤ (S_hub C).card ∧ (S_hub C).card ≤ 9 ∧ (U_hub C).card = 3) := by
    intro C hC
    have hC_hub : C ∈ Hubs := (Finset.mem_filter.mp hC).1
    have hneg : phi (S_hub C).card (U_hub C).card < 0 := (Finset.mem_filter.mp hC).2
    set k := (S_hub C).card
    set u := (U_hub C).card
    -- `k ≤ 5 * u` because every `v ∈ S_hub C` has an in-neighbor in `U_hub C` (size `≤ 5` out-neighbors each!)
    have hku : k ≤ 5 * u := by
      have hsub : S_hub C ⊆ (U_hub C).biUnion D.outNbrs := fun v hv => by
        obtain ⟨x, hxv⟩ := hminIn1 v
        exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hxv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩⟩
      calc k ≤ ((U_hub C).biUnion D.outNbrs).card := Finset.card_le_card hsub
        _ ≤ ∑ x ∈ U_hub C, (D.outNbrs x).card := Finset.card_biUnion_le
        _ = ∑ _x ∈ U_hub C, 5 := Finset.sum_congr rfl fun x _ => hreg5 x
        _ = 5 * u := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hk_ge6 : 6 ≤ k := by
      by_contra hle5; push Not at hle5
      have hkR : (k : ℝ) ≤ 5 := by exact_mod_cast (show k ≤ 5 by omega)
      have hnn : 0 ≤ (5 / 16 : ℝ) * (max 0 ((k : ℝ) + (u : ℝ) - 7)) ^ 2 := by positivity
      dsimp only [phi] at hneg; linarith
    have hu_ge2 : 2 ≤ u := by omega
    have hu_le3 : u ≤ 3 := by
      by_contra hge4; push Not at hge4
      have huR : (4 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 4 ≤ u by omega)
      have hkR : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge6
      have hmax : max (0 : ℝ) ((k : ℝ) + (u : ℝ) - 7) = (k : ℝ) + (u : ℝ) - 7 := max_eq_right (by linarith)
      dsimp only [phi] at hneg; rw [hmax] at hneg
      have hquad : 0 < 2 * (5 - (k : ℝ)) + (5 / 16 : ℝ) * ((k : ℝ) + 4 - 7) ^ 2 := by
        nlinarith [sq_nonneg ((k : ℝ) - 31 / 5)]
      nlinarith
    have hk_le10 : k ≤ 10 := by
      by_contra hge11; push Not at hge11
      have hkR : (11 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 11 ≤ k by omega)
      have hkuR : (k : ℝ) ≤ 5 * (u : ℝ) := by exact_mod_cast hku
      have hmax : max (0 : ℝ) ((k : ℝ) + (u : ℝ) - 7) = (k : ℝ) + (u : ℝ) - 7 := max_eq_right (by linarith)
      dsimp only [phi] at hneg; rw [hmax] at hneg
      nlinarith
    rcases (show u = 2 ∨ u = 3 by omega) with hu2 | hu3
    · exact Or.inl ⟨hk_ge6, hk_le10, hu2⟩
    · have hk_le9 : k ≤ 9 := by
        by_contra h10; have hk10 : k = 10 := by omega
        dsimp only [phi] at hneg; rw [hk10, hu3] at hneg; norm_num at hneg
      exact Or.inr ⟨hk_ge6, hk_le9, hu3⟩
  -- Step 6: Zero-double-counting heavy-representative discharging proving `∑_{C ∈ Bad} Dbad C ≤ ∑ v, e v`!
  have hdischarge : ∑ C ∈ Bad, Dbad C ≤ ∑ v : Fin n, e v := by
    -- Helper: `U_hub C` is disjoint from `Vminus ∪ C_all` for every `C ∈ Bad`, and `Z C0` is disjoint from `S_hub C`!
    have hZ_of : ∀ C ∈ Hubs, ∃ Z : Finset (Fin n), Z.card = 4 ∧
        (∀ v ∈ S_hub C, D.kOutBall 2 v \ C = Z) ∧ (∀ w ∈ C, D.outNbrs w \ C = Z) := by
      intro C hC
      obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨cyc, _, hcsurj, _, hZeq, hZ4⟩ := hVminus_struct v0 hv0
      refine ⟨D.kOutBall 2 v0 \ D.outNbrs v0, hZ4, fun v hv => ?_, fun w hw => ?_⟩
      · obtain ⟨hvVm, hvO⟩ := Finset.mem_filter.mp hv
        obtain ⟨cyc', _, hcsurj', _, hZeq', _⟩ := hVminus_struct v hvVm
        have hw0 : cyc 0 ∈ D.outNbrs v := hvO.symm ▸ (hcsurj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0))
        obtain ⟨t', _, ht'⟩ := Finset.mem_image.mp (hcsurj'.symm ▸ hw0)
        calc D.kOutBall 2 v \ D.outNbrs v0 = D.kOutBall 2 v \ D.outNbrs v := by rw [hvO]
          _ = D.outNbrs (cyc' t') \ D.outNbrs v := (hZeq' t').symm
          _ = D.outNbrs (cyc 0) \ D.outNbrs v0 := by rw [ht', hvO]
          _ = D.kOutBall 2 v0 \ D.outNbrs v0 := hZeq 0
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hcsurj.symm ▸ hw); exact hZeq t
    choose Zhub hZhub_card hZhub_S hZhub_C using hZ_of
    have hU_disj_VmC : ∀ C ∈ Bad, Disjoint (U_hub C) Vminus ∧ Disjoint (U_hub C) C_all := by
      intro C hC
      have hu_le3 : (U_hub C).card ≤ 3 := by rcases hBad_class C hC with h | h <;> omega
      constructor
      · refine Finset.disjoint_left.mpr fun u huU huVm => ?_
        obtain ⟨_, v, hvS, huv⟩ := Finset.mem_filter.mp huU
        have hvC_all : v ∈ C_all := Finset.mem_biUnion.mpr ⟨D.outNbrs u, Finset.mem_image_of_mem _ huVm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
        exact Finset.disjoint_left.mp hCall_disj_Vm hvC_all (Finset.mem_filter.mp hvS).1
      · refine Finset.disjoint_left.mpr fun u huU huCall => ?_
        obtain ⟨C', hC', huC'⟩ := Finset.mem_biUnion.mp huCall
        obtain ⟨_, v, hvS, huv⟩ := Finset.mem_filter.mp huU
        have hv_notC' : v ∉ C' := fun hvC' => Finset.disjoint_left.mp hCall_disj_Vm
          (Finset.mem_biUnion.mpr ⟨C', hC', hvC'⟩) (Finset.mem_filter.mp hvS).1
        have hvZ' : v ∈ Zhub C' hC' := by
          rw [← hZhub_C C' hC' u huC']; exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, hv_notC'⟩
        have hC'_sub : C' ⊆ U_hub C := fun w hwC' => by
          have hwv : v ∈ D.outNbrs w := (Finset.mem_sdiff.mp (hZhub_C C' hC' w hwC' ▸ hvZ')).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvS, (Finset.mem_filter.mp hwv).2⟩
        have hc := Finset.card_le_card hC'_sub; rw [hC_card5 C' hC'] at hc; omega
    have hCZ_disj_Sbad : ∀ (C0 : Finset (Fin n)) (hC0 : C0 ∈ Hubs), ∀ C ∈ Bad, Disjoint (C0 ∪ Zhub C0 hC0) (S_hub C) := fun C0 hC0 C hC =>
      Finset.disjoint_left.mpr fun v hvCZ hvS => by
        rcases Finset.mem_union.mp hvCZ with hvC0 | hvZ0
        · exact Finset.disjoint_left.mp hCall_disj_Vm (Finset.mem_biUnion.mpr ⟨C0, hC0, hvC0⟩) (Finset.mem_filter.mp hvS).1
        · obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by rw [hC_card5 C0 hC0]; omega : 0 < C0.card)
          have hvO : v ∈ D.outNbrs w0 \ C0 := (hZhub_C C0 hC0 w0 hw0).symm ▸ hvZ0
          have hwv : D.adj w0 v = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvO).1).2
          exact Finset.disjoint_left.mp (hU_disj_VmC C hC).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvS, hwv⟩) (Finset.mem_biUnion.mpr ⟨C0, hC0, hw0⟩)
    -- For each `C ∈ Bad`, pick source `u* C ∈ Umax C`!
    let aDeg (u : Fin n) (C : Finset (Fin n)) : ℕ := (D.outNbrs u ∩ S_hub C).card
    have hex_rep : ∀ C ∈ Bad, ∃ u : Fin n, u ∈ U_hub C ∧
        (∀ x ∈ U_hub C, aDeg x C ≤ aDeg u C) ∧
        (∀ x ∈ U_hub C, aDeg x C = aDeg u C → D.adj x u = false) := by
      intro C hC
      have hu_rng : (U_hub C).Nonempty ∧ (U_hub C).card ≤ 3 := by
        rcases hBad_class C hC with h | h <;> exact ⟨Finset.card_pos.mp (by omega), by omega⟩
      obtain ⟨um, hum, hum_max⟩ := Finset.exists_max_image (U_hub C) (fun x => aDeg x C) hu_rng.1
      let Umax := (U_hub C).filter fun x => aDeg x C = aDeg um C
      have hUmax_ne : Umax.Nonempty := ⟨um, Finset.mem_filter.mpr ⟨hum, rfl⟩⟩
      have hUmax_le4 : Umax.card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
      obtain ⟨_, ⟨u, hu, husrc⟩⟩ := qfree_small_subset_exists_sink_and_source D hfree Umax hUmax_ne hUmax_le4
      obtain ⟨huU, hueq⟩ := Finset.mem_filter.mp hu
      exact ⟨u, huU, fun x hx => hueq.symm ▸ hum_max x hx,
        fun x hx hxeq => husrc x (Finset.mem_filter.mpr ⟨hx, hxeq.trans hueq⟩)⟩
    choose uRep huRep_mem huRep_max huRep_src using hex_rep
    -- Pick canonical hub representative `yHub C ∈ C` for every `C ∈ Hubs`!
    have hex_hubV : ∀ C ∈ Hubs, ∃ y : Fin n, y ∈ C := fun C hC => Finset.card_pos.mp (by rw [hC_card5 C hC]; omega)
    choose yHub hyHub_mem using hex_hubV
    -- Hub-redirection map `yOf : Fin n → Fin n` on `H := {uRep C hC | C ∈ Bad}`!
    let yOf : Fin n → Fin n := fun u =>
      let y0 := (hminIn1 u).choose
      if h : ∃ C' ∈ Hubs, y0 ∈ C' then yHub h.choose h.choose_spec.1 else y0
    have hyOf_adj : ∀ C (hC : C ∈ Bad), D.adj (yOf (uRep C hC)) (uRep C hC) = true := fun C hC => by
      dsimp only [yOf]
      set y0 := (hminIn1 (uRep C hC)).choose
      have hy0_adj : D.adj y0 (uRep C hC) = true := (hminIn1 (uRep C hC)).choose_spec
      split_ifs with h
      · set C' := h.choose
        have hC' : C' ∈ Hubs := h.choose_spec.1
        have hy0C' : y0 ∈ C' := h.choose_spec.2
        have hu_notC' : uRep C hC ∉ C' := fun hm =>
          Finset.disjoint_left.mp (hU_disj_VmC C hC).2 (huRep_mem C hC) (Finset.mem_biUnion.mpr ⟨C', hC', hm⟩)
        have huZ' : uRep C hC ∈ Zhub C' hC' := by
          rw [← hZhub_C C' hC' y0 hy0C']
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0_adj⟩, hu_notC'⟩
        have huO : uRep C hC ∈ D.outNbrs (yHub C' hC') \ C' := (hZhub_C C' hC' (yHub C' hC') (hyHub_mem C' hC')).symm ▸ huZ'
        exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp huO).1).2
      · exact hy0_adj
    -- Partition `Bad` by `yOf (uRep C hC)`!
    let fY : Finset (Fin n) → Fin n := fun C => if h : C ∈ Bad then yOf (uRep C h) else ⟨0, hn⟩
    let Yset : Finset (Fin n) := Bad.image fY
    let Jy (y : Fin n) : Finset (Finset (Fin n)) := Bad.filter fun C => fY C = y
    let Py (y : Fin n) : Finset (Fin n) :=
      if h : ∃ C' ∈ Hubs, y ∈ C' then h.choose else {y}
    -- Receiver blocks `Py y` (`y ∈ Yset`) are pairwise disjoint!
    have hPy_disj : ∀ y1 ∈ Yset, ∀ y2 ∈ Yset, y1 ≠ y2 → Disjoint (Py y1) (Py y2) := by
      -- First note: if `y ∈ Yset` and `y ∈ C'` (`C' ∈ Hubs`), then `y = yHub C' hC'`!
      have hy_canon : ∀ y ∈ Yset, ∀ C' (hC' : C' ∈ Hubs), y ∈ C' → y = yHub C' hC' := by
        intro y hy C' hC' hyC'
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hy
        simp only [fY, hC, ↓reduceDIte] at hyC' ⊢
        dsimp only [yOf] at hyC' ⊢
        split_ifs at hyC' ⊢ with h
        · have heq : h.choose = C' := by
            by_contra hne
            exact Finset.disjoint_left.mp (hHubs_disj h.choose h.choose_spec.1 C' hC' hne)
              (hyHub_mem h.choose h.choose_spec.1) hyC'
          have hyHub_eq : ∀ (A B : Finset (Fin n)) (hA : A ∈ Hubs) (hB : B ∈ Hubs), A = B → yHub A hA = yHub B hB := by
            intro A B hA hB hab; subst hab; rfl
          exact hyHub_eq _ _ _ _ heq
        · exact absurd ⟨C', hC', hyC'⟩ h
      intro y1 hy1 y2 hy2 hne
      dsimp only [Py]
      by_cases h1 : ∃ C' ∈ Hubs, y1 ∈ C' <;> by_cases h2 : ∃ C' ∈ Hubs, y2 ∈ C'
      · simp only [h1, h2, ↓reduceDIte]
        refine hHubs_disj h1.choose h1.choose_spec.1 h2.choose h2.choose_spec.1 fun heq => hne ?_
        have e1 := hy_canon y1 hy1 h1.choose h1.choose_spec.1 h1.choose_spec.2
        have e2 := hy_canon y2 hy2 h2.choose h2.choose_spec.1 h2.choose_spec.2
        have hyHub_eq : ∀ (A B : Finset (Fin n)) (hA : A ∈ Hubs) (hB : B ∈ Hubs), A = B → yHub A hA = yHub B hB := by
          intro A B hA hB hab; subst hab; rfl
        rw [e1, e2]; exact hyHub_eq _ _ _ _ heq
      · simp only [h1, h2, ↓reduceDIte]
        exact Finset.disjoint_singleton_right.mpr fun hm => h2 ⟨h1.choose, h1.choose_spec.1, hm⟩
      · simp only [h1, h2, ↓reduceDIte]
        exact Finset.disjoint_singleton_left.mpr fun hm => h1 ⟨h2.choose, h2.choose_spec.1, hm⟩
      · simp only [h1, h2, ↓reduceDIte]
        exact Finset.disjoint_singleton.mpr hne
    -- Arithmetic facts for all 9 bad `(k, u)` pairs!
    have harith_cw : ∀ C (hC : C ∈ Bad) (w c : ℕ),
        1 ≤ w → w ≤ (U_hub C).card →
        aDeg (uRep C hC) C ≤ c →
        (w = (U_hub C).card → c = (S_hub C).card) →
        (w = 2 → (U_hub C).card = 3 → (S_hub C).card ≤ c + aDeg (uRep C hC) C) →
        (1 : ℝ) ≤ (c : ℝ) - (w : ℝ) ∧ Dbad C + 13 / 32 ≤ (c : ℝ) - (w : ℝ) := by
      intro C hC w c hw1 hwu hca hfull hmid
      set k := (S_hub C).card
      set u := (U_hub C).card
      set a := aDeg (uRep C hC) C
      have hka : k ≤ u * a := by
        have hsub : S_hub C ⊆ (U_hub C).biUnion fun x => D.outNbrs x ∩ S_hub C := fun v hv => by
          obtain ⟨x, hxv⟩ := hminIn1 v
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hxv⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩, hv⟩⟩
        calc k ≤ ((U_hub C).biUnion fun x => D.outNbrs x ∩ S_hub C).card := Finset.card_le_card hsub
          _ ≤ ∑ x ∈ U_hub C, aDeg x C := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ U_hub C, a := Finset.sum_le_sum fun x hx => huRep_max C hC x hx
          _ = u * a := by rw [Finset.sum_const, smul_eq_mul]
      exact bad_hub_arith_cw k u a w c (hBad_class C hC) hka hw1 hwu hca hfull hmid
    -- Local discharging inequality at EVERY receiver `y ∈ Yset`: `∑_{C ∈ Jy y} Dbad C ≤ ∑_{v ∈ Py y} e v`!
    have hlocal : ∀ y ∈ Yset, ∑ C ∈ Jy y, Dbad C ≤ ∑ v ∈ Py y, e v := by
      intro y hy
      have hJy_sub : Jy y ⊆ Bad := Finset.filter_subset _ _
      have hy_adj_rep : ∀ C (hC : C ∈ Jy y), uRep C (hJy_sub hC) ∈ D.outNbrs y := fun C hC => by
        have hfy : fY C = y := (Finset.mem_filter.mp hC).2
        simp only [fY, hJy_sub hC, ↓reduceDIte] at hfy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfy ▸ hyOf_adj C (hJy_sub hC)⟩
      have hy_notVm : y ∉ Vminus := fun hyVm => by
        obtain ⟨C0, hC0, hf0⟩ := Finset.mem_image.mp hy
        have hC0_Jy : C0 ∈ Jy y := Finset.mem_filter.mpr ⟨hC0, hf0⟩
        have huO := hy_adj_rep C0 hC0_Jy
        exact Finset.disjoint_left.mp (hU_disj_VmC C0 hC0).2 (huRep_mem C0 hC0)
          (Finset.mem_biUnion.mpr ⟨D.outNbrs y, Finset.mem_image_of_mem _ hyVm, huO⟩)
      let Wy : Finset (Fin n) := D.outNbrs y ∩ (Jy y).biUnion U_hub
      let T_of (C : Finset (Fin n)) : Finset (Fin n) := (D.outNbrs y ∩ U_hub C).biUnion (fun u => D.outNbrs u ∩ S_hub C)
      let Ty : Finset (Fin n) := (Jy y).biUnion T_of
      have hT_disj : ∀ C1 ∈ Jy y, ∀ C2 ∈ Jy y, C1 ≠ C2 → Disjoint (T_of C1) (T_of C2) := fun C1 _ C2 _ hne =>
        Finset.disjoint_left.mpr fun v h1 h2 => by
          obtain ⟨u1, _, hv1⟩ := Finset.mem_biUnion.mp h1
          obtain ⟨u2, _, hv2⟩ := Finset.mem_biUnion.mp h2
          have e1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv1).2).2
          have e2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv2).2).2
          exact hne (e1.symm.trans e2)
      have hTy_card : Ty.card = ∑ C ∈ Jy y, (T_of C).card := Finset.card_biUnion hT_disj
      have hWy_le : Wy.card ≤ ∑ C ∈ Jy y, (D.outNbrs y ∩ U_hub C).card := by
        have hsub : Wy ⊆ (Jy y).biUnion (fun C => D.outNbrs y ∩ U_hub C) := fun u hu => by
          obtain ⟨huO, huB⟩ := Finset.mem_inter.mp hu
          obtain ⟨C, hC, huU⟩ := Finset.mem_biUnion.mp huB
          exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_inter.mpr ⟨huO, huU⟩⟩
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      -- Every `C ∈ Jy y` obeys `harith_cw` at `w = |O(y) ∩ U_hub C|, c = |T_of C|`!
      have hcw_all : ∀ C ∈ Jy y,
          (1 : ℝ) ≤ ((T_of C).card : ℝ) - ((D.outNbrs y ∩ U_hub C).card : ℝ) ∧
          Dbad C + 13 / 32 ≤ ((T_of C).card : ℝ) - ((D.outNbrs y ∩ U_hub C).card : ℝ) := fun C hC => by
        have hCb : C ∈ Bad := hJy_sub hC
        refine harith_cw C hCb (D.outNbrs y ∩ U_hub C).card (T_of C).card
          (Finset.card_pos.mpr ⟨uRep C hCb, Finset.mem_inter.mpr ⟨hy_adj_rep C hC, huRep_mem C hCb⟩⟩)
          (Finset.card_le_card Finset.inter_subset_right) ?_ ?_ ?_
        · exact Finset.card_le_card fun v hv => Finset.mem_biUnion.mpr
            ⟨uRep C hCb, Finset.mem_inter.mpr ⟨hy_adj_rep C hC, huRep_mem C hCb⟩, hv⟩
        · intro hfull
          have heq : D.outNbrs y ∩ U_hub C = U_hub C := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hfull.ge
          have hTeq : T_of C = S_hub C := by
            refine Finset.Subset.antisymm (fun v hv => by obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hv; exact (Finset.mem_inter.mp h).2)
              fun v hv => by
                obtain ⟨x, hxv⟩ := hminIn1 v
                exact Finset.mem_biUnion.mpr ⟨x, heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hxv⟩,
                  Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩, hv⟩⟩
          rw [hTeq]
        · intro hw2 hu3
          have hsdiff_c : (U_hub C \ (D.outNbrs y ∩ U_hub C)).card = 1 := by
            have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : D.outNbrs y ∩ U_hub C ⊆ U_hub C)
            omega
          obtain ⟨u3, hu3_eq⟩ := Finset.card_eq_one.mp hsdiff_c
          have hu3U : u3 ∈ U_hub C := (Finset.mem_sdiff.mp (hu3_eq.symm ▸ Finset.mem_singleton_self u3)).1
          have hcov : S_hub C ⊆ T_of C ∪ (D.outNbrs u3 ∩ S_hub C) := fun v hv => by
            obtain ⟨x, hxv⟩ := hminIn1 v
            have hxU : x ∈ U_hub C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hxv⟩
            by_cases hxO : x ∈ D.outNbrs y ∩ U_hub C
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, hxO, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩, hv⟩⟩)
            · have hx3 : x = u3 := Finset.mem_singleton.mp (hu3_eq ▸ Finset.mem_sdiff.mpr ⟨hxU, hxO⟩)
              subst hx3; exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩, hv⟩)
          have hc := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
          have hle := huRep_max C hCb u3 hu3U; dsimp only [aDeg] at hle ⊢; omega
      have hTy_sub_H2 : Ty ⊆ D.kOutBall 2 y := fun v hv => by
        obtain ⟨C, _, hvT⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hvT
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
          ⟨2, by omega, le_rfl, u, (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2,
           v, (Finset.mem_filter.mp (Finset.mem_inter.mp hvu).1).2, rfl⟩⟩
      -- Three exhaustive cases for `y`!
      by_cases hyC_ex : ∃ C' ∈ Hubs, y ∈ C'
      · -- **Case 2 (`y ∈ C'` for some `C' ∈ Hubs`, `Py y = C'`):**
        have hPy_eq : Py y = hyC_ex.choose := by simp only [Py, hyC_ex, ↓reduceDIte]
        set C' := hyC_ex.choose
        have hC' : C' ∈ Hubs := hyC_ex.choose_spec.1
        have hyC' : y ∈ C' := hyC_ex.choose_spec.2
        have hWy_sub_Z' : Wy ⊆ Zhub C' hC' := fun u hu => by
          obtain ⟨huO, huB⟩ := Finset.mem_inter.mp hu
          obtain ⟨C, hC, huU⟩ := Finset.mem_biUnion.mp huB
          have hu_notC' : u ∉ C' := fun hm =>
            Finset.disjoint_left.mp (hU_disj_VmC C (hJy_sub hC)).2 huU (Finset.mem_biUnion.mpr ⟨C', hC', hm⟩)
          rw [← hZhub_C C' hC' y hyC']; exact Finset.mem_sdiff.mpr ⟨huO, hu_notC'⟩
        have hTy_disj_CZ' : Disjoint Ty (C' ∪ Zhub C' hC') := Finset.disjoint_left.mpr fun v hvT hvCZ => by
          obtain ⟨C, hC, hvTC⟩ := Finset.mem_biUnion.mp hvT
          obtain ⟨_, _, hvu⟩ := Finset.mem_biUnion.mp hvTC
          exact Finset.disjoint_left.mp (hCZ_disj_Sbad C' hC' C (hJy_sub hC)) hvCZ (Finset.mem_inter.mp hvu).2
        have hWy_le4 : Wy.card ≤ 4 := (Finset.card_le_card hWy_sub_Z').trans (le_of_eq (hZhub_card C' hC'))
        obtain ⟨v', hv', hC'eq⟩ := Finset.mem_image.mp hC'
        obtain ⟨cyc', hcinj', hcsurj', hchord', hZeq', hZ4'⟩ := hVminus_struct v' hv'
        by_cases hWy3 : Wy.card ≤ 3
        · -- Subcase 2a (`|Wy| ≤ 3`): `e(y) ≥ ∑ (c_j - w_j) ≥ ∑ Dbad`!
          let Rz := Zhub C' hC' \ Wy
          have hRz_card : Rz.card = 4 - Wy.card := by
            rw [Finset.card_sdiff_of_subset hWy_sub_Z', hZhub_card C' hC']
          obtain ⟨⟨rstar, hrstar_Rz, hrstar_sink⟩, _⟩ := qfree_small_subset_exists_sink_and_source D hfree Rz
            (Finset.card_pos.mp (by omega)) (by omega)
          have hrstar_Z : rstar ∈ Zhub C' hC' := (Finset.mem_sdiff.mp hrstar_Rz).1
          have hrstar_notWy : rstar ∉ Wy := (Finset.mem_sdiff.mp hrstar_Rz).2
          have hrstar_Oy : rstar ∈ D.outNbrs y := (Finset.mem_sdiff.mp (hZhub_C C' hC' y hyC' ▸ hrstar_Z)).1
          have hrstar_disj_Ty : Disjoint (D.outNbrs rstar) Ty := Finset.disjoint_left.mpr fun v hv1 hv2 => by
            obtain ⟨C, hC, hvT⟩ := Finset.mem_biUnion.mp hv2
            obtain ⟨_, _, hvu⟩ := Finset.mem_biUnion.mp hvT
            have hrU : rstar ∈ U_hub C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, (Finset.mem_inter.mp hvu).2,
              (Finset.mem_filter.mp hv1).2⟩
            exact hrstar_notWy (Finset.mem_inter.mpr ⟨hrstar_Oy, Finset.mem_biUnion.mpr ⟨C, hC, hrU⟩⟩)
          have hrstar_disj_C' : Disjoint (D.outNbrs rstar) C' := Finset.disjoint_left.mpr fun w hw1 hw2 => by
            have hwr : rstar ∈ D.outNbrs w := (Finset.mem_sdiff.mp (hZhub_C C' hC' w hw2 ▸ hrstar_Z)).1
            have h1 := (Finset.mem_filter.mp hw1).2
            rw [D.antisymm w rstar (Finset.mem_filter.mp hwr).2] at h1; cases h1
          -- `O(y)` (5), `Ty` (`∑ c_j`), `O(r*) \ Wy` (`≥ 5 - |Wy|`), and `{y^{++}}` (1) are pairwise disjoint in `H2 y`!
          have hy_in_img : y ∈ Finset.univ.image cyc' := hcsurj'.symm ▸ (hC'eq ▸ hyC')
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy_in_img
          set t1 : Fin 5 := ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
          set t2 : Fin 5 := ⟨(t1.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
          have hw1_mem : cyc' t1 ∈ D.outNbrs (cyc' t) :=
            (Finset.mem_inter.mp (by rw [hchord' t]; exact Finset.mem_singleton_self _)).1
          have hw2_mem : cyc' t2 ∈ D.outNbrs (cyc' t1) :=
            (Finset.mem_inter.mp (by rw [hchord' t1]; exact Finset.mem_singleton_self _)).1
          have hw2_C' : cyc' t2 ∈ C' := hC'eq ▸ (hcsurj' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hw2_notOy : cyc' t2 ∉ D.outNbrs (cyc' t) := fun hm => by
            have hmem : cyc' t2 ∈ D.outNbrs (cyc' t) ∩ D.outNbrs v' := Finset.mem_inter.mpr ⟨hm, hC'eq ▸ hw2_C'⟩
            rw [hchord' t, Finset.mem_singleton] at hmem
            have := congrArg Fin.val (hcinj' hmem); dsimp [t1, t2] at this; have := t.isLt; omega
          let Or_new := D.outNbrs rstar \ Wy
          have hOr_disj_Oy : Disjoint Or_new (D.outNbrs (cyc' t)) := Finset.disjoint_left.mpr fun u hu1 hu2 => by
            obtain ⟨huR, huNotW⟩ := Finset.mem_sdiff.mp hu1
            by_cases huC' : u ∈ C'
            · exact Finset.disjoint_left.mp hrstar_disj_C' huR huC'
            · have huZ : u ∈ Zhub C' hC' := by rw [← hZhub_C C' hC' (cyc' t) hyC']; exact Finset.mem_sdiff.mpr ⟨hu2, huC'⟩
              have huRz : u ∈ Rz := Finset.mem_sdiff.mpr ⟨huZ, huNotW⟩
              have h1 := hrstar_sink u huRz; have h2 := (Finset.mem_filter.mp huR).2; rw [h1] at h2; cases h2
          have hOy_sub_CZ : D.outNbrs (cyc' t) ⊆ C' ∪ Zhub C' hC' := fun u hu => by
            by_cases h : u ∈ C'
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (hZhub_C C' hC' (cyc' t) hyC' ▸ Finset.mem_sdiff.mpr ⟨hu, h⟩)
          have hsub_H2 : insert (cyc' t2) (D.outNbrs (cyc' t) ∪ (Ty ∪ Or_new)) ⊆ D.kOutBall 2 (cyc' t) := fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
                ⟨2, by omega, le_rfl, cyc' t1, (Finset.mem_filter.mp hw1_mem).2, cyc' t2, (Finset.mem_filter.mp hw2_mem).2, rfl⟩⟩
            · rcases Finset.mem_union.mp hu1 with hOy | hu2
              · exact hO_sub_H2 _ hOy
              · rcases Finset.mem_union.mp hu2 with hT | hOr
                · exact hTy_sub_H2 hT
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
                    ⟨2, by omega, le_rfl, rstar, (Finset.mem_filter.mp hrstar_Oy).2, u,
                     (Finset.mem_filter.mp (Finset.mem_sdiff.mp hOr).1).2, rfl⟩⟩
          have hw2_not_rest : cyc' t2 ∉ D.outNbrs (cyc' t) ∪ (Ty ∪ Or_new) := fun hm => by
            rcases Finset.mem_union.mp hm with h1 | hm2
            · exact hw2_notOy h1
            · rcases Finset.mem_union.mp hm2 with h2 | h3
              · exact Finset.disjoint_left.mp hTy_disj_CZ' h2 (Finset.mem_union_left _ hw2_C')
              · exact Finset.disjoint_left.mp hrstar_disj_C' (Finset.mem_sdiff.mp h3).1 hw2_C'
          have hdisj_Oy_rest : Disjoint (D.outNbrs (cyc' t)) (Ty ∪ Or_new) :=
            Finset.disjoint_union_right.mpr ⟨(hTy_disj_CZ'.mono_right hOy_sub_CZ).symm, hOr_disj_Oy.symm⟩
          have hdisj_Ty_Or : Disjoint Ty Or_new := hrstar_disj_Ty.symm.mono_right Finset.sdiff_subset
          have hc_H2 := Finset.card_le_card hsub_H2
          rw [Finset.card_insert_of_notMem hw2_not_rest, Finset.card_union_of_disjoint hdisj_Oy_rest,
            Finset.card_union_of_disjoint hdisj_Ty_Or, hreg5 (cyc' t), hTy_card] at hc_H2
          have hOr_ge : 5 - Wy.card ≤ Or_new.card := by
            have := Finset.le_card_sdiff Wy (D.outNbrs rstar); rw [hreg5 rstar] at this; omega
          have hey : e (cyc' t) = ((D.kOutBall 2 (cyc' t)).card : ℝ) - 11 := by
            have hCall : cyc' t ∈ C_all := Finset.mem_biUnion.mpr ⟨C', hC', hyC'⟩
            simp only [e, hy_notVm, hCall, ↓reduceIte]
          have hsum_cw : ∑ C ∈ Jy (cyc' t), Dbad C ≤ (∑ C ∈ Jy (cyc' t), ((T_of C).card : ℝ)) - (Wy.card : ℝ) := by
            have h1 : ∑ C ∈ Jy (cyc' t), Dbad C ≤ ∑ C ∈ Jy (cyc' t), (((T_of C).card : ℝ) - ((D.outNbrs (cyc' t) ∩ U_hub C).card : ℝ)) :=
              Finset.sum_le_sum fun C hC => by linarith [(hcw_all C hC).2]
            rw [Finset.sum_sub_distrib] at h1
            have h2 : (Wy.card : ℝ) ≤ ∑ C ∈ Jy (cyc' t), ((D.outNbrs (cyc' t) ∩ U_hub C).card : ℝ) := by
              rw [← Nat.cast_sum]; exact_mod_cast hWy_le
            linarith
          have he_ge : (∑ C ∈ Jy (cyc' t), ((T_of C).card : ℝ)) - (Wy.card : ℝ) ≤ e (cyc' t) := by
            rw [hey]
            have hnat : 11 + (∑ C ∈ Jy (cyc' t), (T_of C).card) ≤ (D.kOutBall 2 (cyc' t)).card + Wy.card := by omega
            have hcast : ((11 + ∑ C ∈ Jy (cyc' t), (T_of C).card : ℕ) : ℝ) ≤ (((D.kOutBall 2 (cyc' t)).card + Wy.card : ℕ) : ℝ) := by
              exact_mod_cast hnat
            push_cast at hcast; linarith
          rw [hPy_eq]
          exact (hsum_cw.trans he_ge).trans (Finset.single_le_sum (fun v _ => he_nn v) hyC')
        · -- Subcase 2b (`|Wy| = 4`, so `Wy = Z'`, `|Jy y| ≥ 2`, and EVERY `w ∈ C'` contributes `e(w) ≥ ∑ (c_j - w_j) - 1`!)
          have hWy4 : Wy.card = 4 := by omega
          have hWy_eq_Z' : Wy = Zhub C' hC' := Finset.eq_of_subset_of_card_le hWy_sub_Z' (by rw [hZhub_card C' hC', hWy4])
          have hJy_ge2 : 2 ≤ (Jy y).card := by
            have hle3 : ∑ C ∈ Jy y, (D.outNbrs y ∩ U_hub C).card ≤ 3 * (Jy y).card := by
              calc ∑ C ∈ Jy y, (D.outNbrs y ∩ U_hub C).card
                  ≤ ∑ _C ∈ Jy y, 3 := Finset.sum_le_sum fun C hC => by
                      have h1 : (D.outNbrs y ∩ U_hub C).card ≤ (U_hub C).card := Finset.card_le_card Finset.inter_subset_right
                      rcases hBad_class C (hJy_sub hC) with h | h <;> omega
                _ = 3 * (Jy y).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            omega
          -- Every `w ∈ C'` satisfies `Z' ⊆ O(w)`, hence `O(w)` (5), `Ty` (`∑ c_j`), and `{w^{++}}` (1) are pairwise disjoint in `H2 w`!
          have hew : ∀ w ∈ C', (∑ C ∈ Jy y, (((T_of C).card : ℝ) - ((D.outNbrs y ∩ U_hub C).card : ℝ))) - 1 ≤ e w := fun w hwC' => by
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hcsurj'.symm ▸ (hC'eq ▸ hwC'))
            set t1 : Fin 5 := ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
            set t2 : Fin 5 := ⟨(t1.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
            have hw1_mem : cyc' t1 ∈ D.outNbrs (cyc' t) :=
              (Finset.mem_inter.mp (by rw [hchord' t]; exact Finset.mem_singleton_self _)).1
            have hw2_mem : cyc' t2 ∈ D.outNbrs (cyc' t1) :=
              (Finset.mem_inter.mp (by rw [hchord' t1]; exact Finset.mem_singleton_self _)).1
            have hw2_C' : cyc' t2 ∈ C' := hC'eq ▸ (hcsurj' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
            have hw2_notOw : cyc' t2 ∉ D.outNbrs (cyc' t) := fun hm => by
              have hmem : cyc' t2 ∈ D.outNbrs (cyc' t) ∩ D.outNbrs v' := Finset.mem_inter.mpr ⟨hm, hC'eq ▸ hw2_C'⟩
              rw [hchord' t, Finset.mem_singleton] at hmem
              have := congrArg Fin.val (hcinj' hmem); dsimp [t1, t2] at this; have := t.isLt; omega
            have hOw_sub_CZ : D.outNbrs (cyc' t) ⊆ C' ∪ Zhub C' hC' := fun u hu => by
              by_cases h : u ∈ C'
              · exact Finset.mem_union_left _ h
              · exact Finset.mem_union_right _ (hZhub_C C' hC' (cyc' t) hwC' ▸ Finset.mem_sdiff.mpr ⟨hu, h⟩)
            have hTy_sub_H2w : Ty ⊆ D.kOutBall 2 (cyc' t) := fun v hv => by
              obtain ⟨C, hC, hvT⟩ := Finset.mem_biUnion.mp hv
              obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hvT
              have huWy : u ∈ Wy := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1,
                Finset.mem_biUnion.mpr ⟨C, hC, (Finset.mem_inter.mp hu).2⟩⟩
              have huOw : u ∈ D.outNbrs (cyc' t) := (Finset.mem_sdiff.mp (hZhub_C C' hC' (cyc' t) hwC' ▸ (hWy_eq_Z' ▸ huWy))).1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
                ⟨2, by omega, le_rfl, u, (Finset.mem_filter.mp huOw).2, v, (Finset.mem_filter.mp (Finset.mem_inter.mp hvu).1).2, rfl⟩⟩
            have hsub : insert (cyc' t2) (D.outNbrs (cyc' t) ∪ Ty) ⊆ D.kOutBall 2 (cyc' t) := fun u hu => by
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
                  ⟨2, by omega, le_rfl, cyc' t1, (Finset.mem_filter.mp hw1_mem).2, cyc' t2, (Finset.mem_filter.mp hw2_mem).2, rfl⟩⟩
              · rcases Finset.mem_union.mp hu1 with h1 | h2
                · exact hO_sub_H2 _ h1
                · exact hTy_sub_H2w h2
            have hw2_not : cyc' t2 ∉ D.outNbrs (cyc' t) ∪ Ty := fun hm => by
              rcases Finset.mem_union.mp hm with h1 | h2
              · exact hw2_notOw h1
              · exact Finset.disjoint_left.mp hTy_disj_CZ' h2 (Finset.mem_union_left _ hw2_C')
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hw2_not, Finset.card_union_of_disjoint (hTy_disj_CZ'.mono_right hOw_sub_CZ).symm,
              hreg5 (cyc' t), hTy_card] at hc
            have hnotVm : cyc' t ∉ Vminus := fun hm =>
              Finset.disjoint_left.mp hCall_disj_Vm (Finset.mem_biUnion.mpr ⟨C', hC', hwC'⟩) hm
            have hCall : cyc' t ∈ C_all := Finset.mem_biUnion.mpr ⟨C', hC', hwC'⟩
            have he_val : e (cyc' t) = ((D.kOutBall 2 (cyc' t)).card : ℝ) - 11 := by simp only [e, hnotVm, hCall, ↓reduceIte]
            rw [he_val, Finset.sum_sub_distrib]
            have hcast1 : ((6 + ∑ C ∈ Jy y, (T_of C).card : ℕ) : ℝ) ≤ ((D.kOutBall 2 (cyc' t)).card : ℝ) := by
              exact_mod_cast (show 6 + ∑ C ∈ Jy y, (T_of C).card ≤ (D.kOutBall 2 (cyc' t)).card by omega)
            have hcast2 : (4 : ℝ) ≤ ∑ C ∈ Jy y, ((D.outNbrs y ∩ U_hub C).card : ℝ) := by
              rw [← Nat.cast_sum]; exact_mod_cast (show 4 ≤ ∑ C ∈ Jy y, (D.outNbrs y ∩ U_hub C).card by omega)
            push_cast at hcast1; linarith
          -- Sum `hew` over all 5 vertices of `C'`!
          rw [hPy_eq]
          have hsum5 : 5 * ((∑ C ∈ Jy y, (((T_of C).card : ℝ) - ((D.outNbrs y ∩ U_hub C).card : ℝ))) - 1) ≤ ∑ w ∈ C', e w := by
            calc 5 * ((∑ C ∈ Jy y, (((T_of C).card : ℝ) - ((D.outNbrs y ∩ U_hub C).card : ℝ))) - 1)
                = ∑ _w ∈ C', ((∑ C ∈ Jy y, (((T_of C).card : ℝ) - ((D.outNbrs y ∩ U_hub C).card : ℝ))) - 1) := by
                    rw [Finset.sum_const, hC_card5 C' hC', nsmul_eq_mul]; push_cast; ring
              _ ≤ ∑ w ∈ C', e w := Finset.sum_le_sum hew
          have hsum_ge2 : (2 : ℝ) ≤ ∑ C ∈ Jy y, (((T_of C).card : ℝ) - ((D.outNbrs y ∩ U_hub C).card : ℝ)) := by
            have h1 : ∑ _C ∈ Jy y, (1 : ℝ) ≤ ∑ C ∈ Jy y, (((T_of C).card : ℝ) - ((D.outNbrs y ∩ U_hub C).card : ℝ)) :=
              Finset.sum_le_sum fun C hC => (hcw_all C hC).1
            rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
            have h2 : (2 : ℝ) ≤ ((Jy y).card : ℝ) := by exact_mod_cast hJy_ge2
            linarith
          have hsum_D : ∑ C ∈ Jy y, Dbad C ≤ ∑ C ∈ Jy y, (((T_of C).card : ℝ) - ((D.outNbrs y ∩ U_hub C).card : ℝ)) :=
            Finset.sum_le_sum fun C hC => by linarith [(hcw_all C hC).2]
          linarith
      · -- `y ∉ C_all`, so `Py y = {y}` and `e y = |H2 y| - 10`!
        have hPy_eq : Py y = {y} := by simp only [Py, hyC_ex, ↓reduceDIte]
        have hy_notCall : y ∉ C_all := fun hm => by
          obtain ⟨C', hC', hyC'⟩ := Finset.mem_biUnion.mp hm; exact hyC_ex ⟨C', hC', hyC'⟩
        have hey : e y = ((D.kOutBall 2 y).card : ℝ) - 10 := by simp only [e, hy_notVm, hy_notCall, ↓reduceIte]
        rw [hPy_eq, Finset.sum_singleton, hey]
        by_cases hOyS : (D.outNbrs y ∩ (Jy y).biUnion S_hub).Nonempty
        · -- **Case 3 (`O(y) ∩ S_{C0} ≠ ∅` for some `C0 ∈ Jy y`):**
          obtain ⟨v0, hv0⟩ := hOyS
          obtain ⟨hv0_Oy, hv0_bi⟩ := Finset.mem_inter.mp hv0
          obtain ⟨C0, hC0_Jy, hv0_S0⟩ := Finset.mem_biUnion.mp hv0_bi
          have hC0_Hub : C0 ∈ Hubs := (Finset.mem_filter.mp (hJy_sub hC0_Jy)).1
          have hC0_sub_H2 : C0 ⊆ D.kOutBall 2 y := fun w hw => by
            have hv0_mem : w ∈ D.outNbrs v0 := (Finset.mem_filter.mp hv0_S0).2.symm ▸ hw
            have hv0w : D.adj v0 w = true := (Finset.mem_filter.mp hv0_mem).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
              ⟨2, by omega, le_rfl, v0, (Finset.mem_filter.mp hv0_Oy).2, w, hv0w, rfl⟩⟩
          -- Core 5-vertex block `K0 ⊆ (C0 ∪ Z0) \ O(y)` inside `H2 y \ O(y)` (disjoint from `Ty \ O(y)`)!
          have hex_K0 : ∃ K0 : Finset (Fin n), K0 ⊆ (C0 ∪ Zhub C0 hC0_Hub) \ D.outNbrs y ∧
              K0 ⊆ D.kOutBall 2 y ∧ 5 ≤ K0.card := by
            by_cases hOyC0 : (D.outNbrs y ∩ C0).Nonempty
            · obtain ⟨w0, hw0⟩ := hOyC0
              obtain ⟨hw0_Oy, hw0_C0⟩ := Finset.mem_inter.mp hw0
              have hZ0_sub_H2 : Zhub C0 hC0_Hub ⊆ D.kOutBall 2 y := fun z hz => by
                have hzO : z ∈ D.outNbrs w0 \ C0 := (hZhub_C C0 hC0_Hub w0 hw0_C0).symm ▸ hz
                have hwz : D.adj w0 z = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzO).1).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
                  ⟨2, by omega, le_rfl, w0, (Finset.mem_filter.mp hw0_Oy).2, z, hwz, rfl⟩⟩
              refine ⟨(C0 ∪ Zhub C0 hC0_Hub) \ D.outNbrs y, Finset.Subset.refl _,
                Finset.sdiff_subset.trans (Finset.union_subset hC0_sub_H2 hZ0_sub_H2), ?_⟩
              -- `v0 ∈ O(y) ∩ S_0` and `uRep C0 ∈ O(y) ∩ U_0` are distinct and BOTH outside `C0 ∪ Z0`!
              set u0 := uRep C0 (hJy_sub hC0_Jy)
              have hv0_notCZ : v0 ∉ C0 ∪ Zhub C0 hC0_Hub := fun hm =>
                Finset.disjoint_left.mp (hCZ_disj_Sbad C0 hC0_Hub C0 (hJy_sub hC0_Jy)) hm hv0_S0
              have hu0_Oy : u0 ∈ D.outNbrs y := hy_adj_rep C0 hC0_Jy
              have hu0_notCZ : u0 ∉ C0 ∪ Zhub C0 hC0_Hub := fun hm => by
                rcases Finset.mem_union.mp hm with h1 | h2
                · exact Finset.disjoint_left.mp (hU_disj_VmC C0 (hJy_sub hC0_Jy)).2 (huRep_mem C0 (hJy_sub hC0_Jy))
                    (Finset.mem_biUnion.mpr ⟨C0, hC0_Hub, h1⟩)
                · obtain ⟨_, v1, hv1S, hu0v1⟩ := Finset.mem_filter.mp (huRep_mem C0 (hJy_sub hC0_Jy))
                  obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by rw [hC_card5 C0 hC0_Hub]; omega : 0 < C0.card)
                  have hv1_mem : w1 ∈ D.outNbrs v1 := (Finset.mem_filter.mp hv1S).2.symm ▸ hw1
                  have hv1w1 : D.adj v1 w1 = true := (Finset.mem_filter.mp hv1_mem).2
                  have hw1_mem : u0 ∈ D.outNbrs w1 \ C0 := (hZhub_C C0 hC0_Hub w1 hw1).symm ▸ h2
                  have hw1u0 : D.adj w1 u0 = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw1_mem).1).2
                  exact hfree ⟨3, by omega, by omega, u0, ⟨v1, hu0v1, w1, hv1w1, u0, hw1u0, rfl⟩⟩
              have hv0_ne_u0 : v0 ≠ u0 := fun h =>
                Finset.disjoint_left.mp (hU_disj_VmC C0 (hJy_sub hC0_Jy)).1 (h ▸ huRep_mem C0 (hJy_sub hC0_Jy))
                  (Finset.mem_filter.mp hv0_S0).1
              have hinter_le3 : ((C0 ∪ Zhub C0 hC0_Hub) ∩ D.outNbrs y).card ≤ 3 := by
                have hsub : (C0 ∪ Zhub C0 hC0_Hub) ∩ D.outNbrs y ⊆ (D.outNbrs y \ {v0, u0}) := fun z hz => by
                  obtain ⟨hzCZ, hzOy⟩ := Finset.mem_inter.mp hz
                  refine Finset.mem_sdiff.mpr ⟨hzOy, fun hm => ?_⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with rfl | rfl; exact hv0_notCZ hzCZ; exact hu0_notCZ hzCZ
                have hpair_sub : ({v0, u0} : Finset (Fin n)) ⊆ D.outNbrs y := fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
                have hc := Finset.card_le_card hsub
                rw [Finset.card_sdiff_of_subset hpair_sub, hreg5 y, Finset.card_pair hv0_ne_u0] at hc; exact hc
              have hdisj_CZ : Disjoint C0 (Zhub C0 hC0_Hub) := Finset.disjoint_left.mpr fun z hzC hzZ => by
                rw [← hZhub_C C0 hC0_Hub z hzC] at hzZ; exact (Finset.mem_sdiff.mp hzZ).2 hzC
              have hCZ9 : (C0 ∪ Zhub C0 hC0_Hub).card = 9 := by
                rw [Finset.card_union_of_disjoint hdisj_CZ, hC_card5 C0 hC0_Hub, hZhub_card C0 hC0_Hub]
              have hsp := Finset.card_inter_add_card_sdiff (C0 ∪ Zhub C0 hC0_Hub) (D.outNbrs y)
              omega
            · have hdisj : Disjoint C0 (D.outNbrs y) := Finset.disjoint_left.mpr fun w hwC hwO =>
                hOyC0 ⟨w, Finset.mem_inter.mpr ⟨hwO, hwC⟩⟩
              refine ⟨C0, fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hw,
                Finset.disjoint_left.mp hdisj hw⟩, hC0_sub_H2, by rw [hC_card5 C0 hC0_Hub]⟩
          obtain ⟨K0, hK0_CZ, hK0_H2, hK0_ge5⟩ := hex_K0
          -- Disjoint union `O(y)` (5) ⊔ `K0` (≥ 5) ⊔ `(Ty \ O(y))` (`∑ |(T_of C) \ O(y)|`) ⊆ `H2 y`!
          have hTy_sdiff_card : (Ty \ D.outNbrs y).card = ∑ C ∈ Jy y, (T_of C \ D.outNbrs y).card := by
            have heq : Ty \ D.outNbrs y = (Jy y).biUnion fun C => T_of C \ D.outNbrs y := by
              ext v; simp only [Ty, Finset.mem_sdiff, Finset.mem_biUnion]
              constructor
              · rintro ⟨⟨C, hC, hvC⟩, hnot⟩; exact ⟨C, hC, hvC, hnot⟩
              · rintro ⟨C, hC, hvC, hnot⟩; exact ⟨⟨C, hC, hvC⟩, hnot⟩
            rw [heq]; exact Finset.card_biUnion fun C1 h1 C2 h2 hne =>
              (hT_disj C1 h1 C2 h2 hne).mono Finset.sdiff_subset Finset.sdiff_subset
          have hK0_disj_Ty : Disjoint K0 (Ty \ D.outNbrs y) := Finset.disjoint_left.mpr fun v hvK hvT => by
            obtain ⟨C, hC, hvTC⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hvT).1
            obtain ⟨_, _, hvu⟩ := Finset.mem_biUnion.mp hvTC
            exact Finset.disjoint_left.mp (hCZ_disj_Sbad C0 hC0_Hub C (hJy_sub hC))
              (Finset.mem_sdiff.mp (hK0_CZ hvK)).1 (Finset.mem_inter.mp hvu).2
          have hK0_disj_Oy : Disjoint K0 (D.outNbrs y) := Finset.disjoint_left.mpr fun v hvK hvO =>
            (Finset.mem_sdiff.mp (hK0_CZ hvK)).2 hvO
          have hsub_H2 : D.outNbrs y ∪ (K0 ∪ (Ty \ D.outNbrs y)) ⊆ D.kOutBall 2 y :=
            Finset.union_subset (hO_sub_H2 y) (Finset.union_subset hK0_H2 (Finset.sdiff_subset.trans hTy_sub_H2))
          have hc_H2 := Finset.card_le_card hsub_H2
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hK0_disj_Oy.symm, Finset.disjoint_sdiff⟩),
            Finset.card_union_of_disjoint hK0_disj_Ty, hreg5 y, hTy_sdiff_card] at hc_H2
          -- Check `Dbad C ≤ |(T_of C) \ O(y)|` for EVERY `C ∈ Jy y`!
          have hq_ge : ∀ C ∈ Jy y, Dbad C ≤ ((T_of C \ D.outNbrs y).card : ℝ) := fun C hC => by
            have hCb : C ∈ Bad := hJy_sub hC
            set k := (S_hub C).card
            set u := (U_hub C).card
            set a := aDeg (uRep C hCb) C
            have hka : k ≤ u * a := by
              have hsub : S_hub C ⊆ (U_hub C).biUnion fun x => D.outNbrs x ∩ S_hub C := fun v hv => by
                obtain ⟨x, hxv⟩ := hminIn1 v
                exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hxv⟩,
                  Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩, hv⟩⟩
              calc k ≤ ((U_hub C).biUnion fun x => D.outNbrs x ∩ S_hub C).card := Finset.card_le_card hsub
                _ ≤ ∑ x ∈ U_hub C, aDeg x C := Finset.card_biUnion_le
                _ ≤ ∑ _x ∈ U_hub C, a := Finset.sum_le_sum fun x hx => huRep_max C hCb x hx
                _ = u * a := by rw [Finset.sum_const, smul_eq_mul]
            have hrep_sub : D.outNbrs (uRep C hCb) ∩ S_hub C ⊆ T_of C := fun v hv =>
              Finset.mem_biUnion.mpr ⟨uRep C hCb, Finset.mem_inter.mpr ⟨hy_adj_rep C hC, huRep_mem C hCb⟩, hv⟩
            by_cases hs0 : (D.outNbrs y ∩ S_hub C).card = 0
            · -- `s_j = 0`: `T_of C ⊆ S_hub C` is disjoint from `O(y)`, so `|T_of C \ O(y)| ≥ a ≥ ⌈k/u⌉ ≥ Dbad C`!
              have hdisj_Oy : Disjoint (D.outNbrs (uRep C hCb) ∩ S_hub C) (D.outNbrs y) :=
                Finset.disjoint_left.mpr fun v hv1 hv2 => by
                  have hpos : 0 < (D.outNbrs y ∩ S_hub C).card := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv2, (Finset.mem_inter.mp hv1).2⟩⟩
                  omega
              have hge_a : a ≤ (T_of C \ D.outNbrs y).card := Finset.card_le_card fun v hv =>
                Finset.mem_sdiff.mpr ⟨hrep_sub hv, Finset.disjoint_left.mp hdisj_Oy hv⟩
              exact bad_hub_arith_q k u a (T_of C \ D.outNbrs y).card (hBad_class C hCb) hka (Or.inl hge_a)
            · -- `s_j ≥ 1`, so `y ∈ U_hub C` and `y → uRep C hCb`!
              obtain ⟨vy, hvy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hs0)
              have hyU : y ∈ U_hub C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, vy, (Finset.mem_inter.mp hvy).2,
                (Finset.mem_filter.mp (Finset.mem_inter.mp hvy).1).2⟩
              have hy_ne_rep : y ≠ uRep C hCb := fun h => by
                have := (Finset.mem_filter.mp (hy_adj_rep C hC)).2; rw [h, D.irrefl] at this; cases this
              rcases hBad_class C hCb with ⟨hk6, hk10, hu2⟩ | ⟨hk6, hk9, hu3⟩
              · -- `|U_hub C| = 2`: `U_hub C = {y, uRep C}`, so `S_hub C \ O(y) ⊆ T_of C \ O(y)` AND `s_j ≤ 4`!
                have hUeq : U_hub C = {y, uRep C hCb} :=
                  (Finset.eq_of_subset_of_card_le (fun z hz => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl
                    exact hyU; exact huRep_mem C hCb)
                    (by rw [Finset.card_pair hy_ne_rep, hu2])).symm
                have hsub_s : S_hub C \ D.outNbrs y ⊆ T_of C \ D.outNbrs y := fun v hv => by
                  obtain ⟨hvS, hvNotO⟩ := Finset.mem_sdiff.mp hv
                  obtain ⟨x, hxv⟩ := hminIn1 v
                  have hxU : x ∈ U_hub C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvS, hxv⟩
                  rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hxU
                  rcases hxU with rfl | rfl
                  · exact False.elim (hvNotO (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hxv⟩))
                  · exact Finset.mem_sdiff.mpr ⟨hrep_sub (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩, hvS⟩), hvNotO⟩
                have hs_le4 : (D.outNbrs y ∩ S_hub C).card ≤ 4 := by
                  have hsub4 : D.outNbrs y ∩ S_hub C ⊆ (D.outNbrs y).erase (uRep C hCb) := fun v hv =>
                    Finset.mem_erase.mpr ⟨fun heq => Finset.disjoint_left.mp (hU_disj_VmC C hCb).1
                      (heq ▸ huRep_mem C hCb) (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).1, (Finset.mem_inter.mp hv).1⟩
                  have hc := Finset.card_le_card hsub4
                  rw [Finset.card_erase_of_mem (hy_adj_rep C hC), hreg5 y] at hc; exact hc
                have hq_ge_nat : k - 4 ≤ (T_of C \ D.outNbrs y).card := by
                  have h1 := Finset.card_le_card hsub_s
                  have h2 := Finset.card_inter_add_card_sdiff (S_hub C) (D.outNbrs y)
                  rw [Finset.inter_comm] at h2
                  change (D.outNbrs y ∩ S_hub C).card + (S_hub C \ D.outNbrs y).card = k at h2
                  omega
                exact bad_hub_arith_q k u a (T_of C \ D.outNbrs y).card (hBad_class C hCb) hka (Or.inr (Or.inl ⟨hu2, hq_ge_nat⟩))
              · -- `|U_hub C| = 3`: `y → uRep C` and `uRep C` is source in `Umax` ⇒ `aDeg y C < a`, so `q_j ≥ 1 ≥ Dbad C`!
                have hlt_a : aDeg y C < a := by
                  have hle := huRep_max C hCb y hyU
                  have hne : aDeg y C ≠ a := fun heq => by
                    have hfalse := huRep_src C hCb y hyU heq
                    have htrue := (Finset.mem_filter.mp (hy_adj_rep C hC)).2
                    rw [hfalse] at htrue; cases htrue
                  omega
                have hq_ge1 : 1 ≤ (T_of C \ D.outNbrs y).card := by
                  have h1 : ((D.outNbrs (uRep C hCb) ∩ S_hub C) \ (D.outNbrs y ∩ S_hub C)).card ≤ (T_of C \ D.outNbrs y).card :=
                    Finset.card_le_card fun v hv => by
                      obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.mp hv
                      exact Finset.mem_sdiff.mpr ⟨hrep_sub hv1, fun hOy => hv2 (Finset.mem_inter.mpr ⟨hOy, (Finset.mem_inter.mp hv1).2⟩)⟩
                  have h2 := Finset.le_card_sdiff (D.outNbrs y ∩ S_hub C) (D.outNbrs (uRep C hCb) ∩ S_hub C)
                  dsimp only [aDeg, a] at hlt_a; omega
                exact bad_hub_arith_q k u a (T_of C \ D.outNbrs y).card (hBad_class C hCb) hka (Or.inr (Or.inr ⟨hu3, hq_ge1⟩))
          have hsum_q := Finset.sum_le_sum hq_ge
          have hcast : ((10 + ∑ C ∈ Jy y, (T_of C \ D.outNbrs y).card : ℕ) : ℝ) ≤ ((D.kOutBall 2 y).card : ℝ) := by
            exact_mod_cast (show 10 + ∑ C ∈ Jy y, (T_of C \ D.outNbrs y).card ≤ (D.kOutBall 2 y).card by omega)
          push_cast at hcast; linarith
        · -- **Case 1 (`y ∉ C_all` and `O(y) ∩ ⋃_{C ∈ Jy y} S_hub C = ∅`):**
          have hOy_disj_Ty : Disjoint (D.outNbrs y) Ty := Finset.disjoint_left.mpr fun v hvO hvT => by
            obtain ⟨C, hC, hvTC⟩ := Finset.mem_biUnion.mp hvT
            obtain ⟨_, _, hvu⟩ := Finset.mem_biUnion.mp hvTC
            exact hOyS ⟨v, Finset.mem_inter.mpr ⟨hvO, Finset.mem_biUnion.mpr ⟨C, hC, (Finset.mem_inter.mp hvu).2⟩⟩⟩
          let Ry := D.outNbrs y \ Wy
          have hWy_sub_Oy : Wy ⊆ D.outNbrs y := Finset.inter_subset_left
          have hRy_card : Ry.card = 5 - Wy.card := by rw [Finset.card_sdiff_of_subset hWy_sub_Oy, hreg5 y]
          have hH2_ge_case1 : 5 + Ty.card + (5 - Wy.card) ≤ (D.kOutBall 2 y).card := by
            by_cases hRy0 : Ry.card = 0
            · have hsub : D.outNbrs y ∪ Ty ⊆ D.kOutBall 2 y := Finset.union_subset (hO_sub_H2 y) hTy_sub_H2
              have hc := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hOy_disj_Ty, hreg5 y] at hc; omega
            · have hWy_ge1 : 1 ≤ Wy.card := by
                obtain ⟨C0, hC0, hf0⟩ := Finset.mem_image.mp hy
                have hC0_Jy : C0 ∈ Jy y := Finset.mem_filter.mpr ⟨hC0, hf0⟩
                exact Finset.card_pos.mpr ⟨uRep C0 hC0, Finset.mem_inter.mpr ⟨hy_adj_rep C0 hC0_Jy,
                  Finset.mem_biUnion.mpr ⟨C0, hC0_Jy, huRep_mem C0 hC0⟩⟩⟩
              obtain ⟨⟨rstar, hrstar_Ry, hrstar_sink⟩, _⟩ := qfree_small_subset_exists_sink_and_source D hfree Ry
                (Finset.card_pos.mp (Nat.pos_of_ne_zero hRy0)) (by omega)
              have hrstar_Oy : rstar ∈ D.outNbrs y := (Finset.mem_sdiff.mp hrstar_Ry).1
              have hrstar_notWy : rstar ∉ Wy := (Finset.mem_sdiff.mp hrstar_Ry).2
              let Or_new := D.outNbrs rstar \ Wy
              have hOr_disj_Oy : Disjoint Or_new (D.outNbrs y) := Finset.disjoint_left.mpr fun u hu1 hu2 => by
                obtain ⟨huR, huNotW⟩ := Finset.mem_sdiff.mp hu1
                have huRy : u ∈ Ry := Finset.mem_sdiff.mpr ⟨hu2, huNotW⟩
                have h1 := hrstar_sink u huRy; have h2 := (Finset.mem_filter.mp huR).2; rw [h1] at h2; cases h2
              have hOr_disj_Ty : Disjoint Or_new Ty := Finset.disjoint_left.mpr fun v hv1 hv2 => by
                obtain ⟨C, hC, hvTC⟩ := Finset.mem_biUnion.mp hv2
                obtain ⟨_, _, hvu⟩ := Finset.mem_biUnion.mp hvTC
                have hrU : rstar ∈ U_hub C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, (Finset.mem_inter.mp hvu).2,
                  (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv1).1).2⟩
                exact hrstar_notWy (Finset.mem_inter.mpr ⟨hrstar_Oy, Finset.mem_biUnion.mpr ⟨C, hC, hrU⟩⟩)
              have hsub : D.outNbrs y ∪ (Ty ∪ Or_new) ⊆ D.kOutBall 2 y :=
                Finset.union_subset (hO_sub_H2 y) (Finset.union_subset hTy_sub_H2 fun u hu =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr
                    ⟨2, by omega, le_rfl, rstar, (Finset.mem_filter.mp hrstar_Oy).2, u,
                     (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2, rfl⟩⟩)
              have hc := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hOy_disj_Ty, hOr_disj_Oy.symm⟩),
                Finset.card_union_of_disjoint hOr_disj_Ty.symm, hreg5 y] at hc
              have hOr_ge : 5 - Wy.card ≤ Or_new.card := by
                have := Finset.le_card_sdiff Wy (D.outNbrs rstar); rw [hreg5 rstar] at this; omega
              omega
          have hsum_cw : ∑ C ∈ Jy y, Dbad C ≤ (∑ C ∈ Jy y, ((T_of C).card : ℝ)) - (Wy.card : ℝ) := by
            have h1 : ∑ C ∈ Jy y, Dbad C ≤ ∑ C ∈ Jy y, (((T_of C).card : ℝ) - ((D.outNbrs y ∩ U_hub C).card : ℝ)) :=
              Finset.sum_le_sum fun C hC => by linarith [(hcw_all C hC).2]
            rw [Finset.sum_sub_distrib] at h1
            have h2 : (Wy.card : ℝ) ≤ ∑ C ∈ Jy y, ((D.outNbrs y ∩ U_hub C).card : ℝ) := by
              rw [← Nat.cast_sum]; exact_mod_cast hWy_le
            linarith
          have hWy_le5 : Wy.card ≤ 5 := (Finset.card_le_card hWy_sub_Oy).trans (le_of_eq (hreg5 y))
          have hcast : ((10 + ∑ C ∈ Jy y, (T_of C).card : ℕ) : ℝ) ≤ (((D.kOutBall 2 y).card + Wy.card : ℕ) : ℝ) := by
            rw [hTy_card] at hH2_ge_case1
            exact_mod_cast (show 10 + ∑ C ∈ Jy y, (T_of C).card ≤ (D.kOutBall 2 y).card + Wy.card by omega)
          push_cast at hcast; linarith
    -- Sum `hlocal` over disjoint receiver blocks `Py y` (`y ∈ Yset`)!
    calc ∑ C ∈ Bad, Dbad C
        = ∑ y ∈ Yset, ∑ C ∈ Jy y, Dbad C := (Finset.sum_fiberwise_of_maps_to (fun C hC => Finset.mem_image_of_mem fY hC) Dbad).symm
      _ ≤ ∑ y ∈ Yset, ∑ v ∈ Py y, e v := Finset.sum_le_sum hlocal
      _ = ∑ v ∈ Yset.biUnion Py, e v := (Finset.sum_biUnion hPy_disj).symm
      _ ≤ ∑ v : Fin n, e v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => he_nn v
  -- Combine `hmaster` + `hdischarge` + nonnegativity of `phi` on `Hubs \ Bad`!
  have hphi_ge : -2 * ∑ C ∈ Bad, Dbad C ≤ ∑ C ∈ Hubs, phi (S_hub C).card (U_hub C).card := by
    have hsp := Finset.sum_filter_add_sum_filter_not (s := Hubs) (p := fun C => phi (S_hub C).card (U_hub C).card < 0)
      (f := fun C => phi (S_hub C).card (U_hub C).card)
    have hnn_good : 0 ≤ ∑ C ∈ Hubs.filter (fun C => ¬(phi (S_hub C).card (U_hub C).card < 0)), phi (S_hub C).card (U_hub C).card :=
      Finset.sum_nonneg fun C hC => not_lt.mp (Finset.mem_filter.mp hC).2
    have hbad_eq : ∑ C ∈ Bad, phi (S_hub C).card (U_hub C).card = -2 * ∑ C ∈ Bad, Dbad C := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ => by dsimp only [Dbad]; ring
    linarith
  rw [hquad_eq_M4]; linarith

/-- **CROWN JEWEL #2B (`V68` Thm 5): Unconditional All-`n` Closure of Unrestricted Non-Eulerian
    `CH(4)` for `δ⁺(D) = 5` (and ALL `δ⁺(D) ≤ 5`!):**
    EVERY finite nonempty `QFree(4)` digraph `D` (arbitrarily irregular, non-Eulerian!)
    with `δ⁺(D) ≥ 5` satisfies **`21 ≤ n`**, and EVERY `QFree(4)` digraph with `δ⁺(D) ≥ d`
    for `d ≤ 5` satisfies **`4 * d + 1 ≤ n`**! -/
theorem unrestricted_nonEulerian_CH4_delta_eq_5 {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hminOut : ∀ v : Fin n, 5 ≤ (D.outNbrs v).card) :
    21 ≤ n := by
  obtain ⟨n', D', hn', hn'_le, hD'free, hD'reg5, hD'sc⟩ := bhg_reduce_to_sc_outRegular hn D hfree hminOut
  obtain ⟨x, hx1, hray⟩ := sc_fiveOutRegular_qfree4_hubBoosted_rayleigh hn' D' hD'free hD'reg5 hD'sc
  have hR := bhg_even_cauchy_schwarz_bridge (r := 2) D' hD'free x
    (fun v => by linarith [hx1 v]) ⟨⟨0, hn'⟩, by linarith [hx1 ⟨0, hn'⟩]⟩ 20 hray
  have h21 : 21 ≤ n' := by exact_mod_cast (show (21 : ℝ) ≤ (n' : ℝ) by linarith)
  omega

/-- Unified unconditional all-`n` unrestricted non-Eulerian `CH(4)` for ALL `δ⁺(D) ≤ 5`! -/
theorem unrestricted_nonEulerian_CH4_delta_le_5 {n d : ℕ} (hn : 0 < n) (hd5 : d ≤ 5)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (hminOut : ∀ v : Fin n, d ≤ (D.outNbrs v).card) :
    4 * d + 1 ≤ n := by
  by_cases hd4 : d ≤ 4
  · exact bhg_unconditional_multi_class_closures.2.1 hn hd4 D hfree hminOut
  · have hd_eq : d = 5 := by omega
    subst hd_eq
    exact unrestricted_nonEulerian_CH4_delta_eq_5 hn D hfree hminOut

end DATG.Capstone
