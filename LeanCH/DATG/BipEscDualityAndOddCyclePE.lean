/-
  LeanCH/DATG/BipEscDualityAndOddCyclePE.lean
  Stage `§5.30` Modular Leaf Module #4 (Module 51) — Root-Excavated `(BIP-ESC-2)`,
  Canonical Hall–Isotonic Duality, Connectivity-to-Escaping-Hall, Sawtooth Secular
  Law & `q = 3, β = 0` Unit-Circle Immunity, Motzkin–Straus `11/4` Cyclic-`I_D`
  `QFree(3)` Floor (`V76` Thms 1–5), `Live Gate 9` `QFree(2)` `SVB-3` Rigidity &
  Markov TT-Density Floor, `QFree(3)` Zero-Mask-Loss FAS-Opening `PE`, Full Weighted
  `C_4` & `C_5` `PE` + Lexicographic Lift, `D21(m, h)` `M(c)` Dual, AND Corrected
  `(SSG-EXACT-FIXED)` / Cyclic-Block `¬SSG(q)` / `δ^± ≥ 2` Exclusion (`V77` Thms 1–3):

  - **Part 1 (`V76` Thms 1–2):**
    `secondInShell`, `escInSet`, `trappedInSet`, `sinkInSet`, `reachTwoInSet`,
    `IsEscFlow`, `escMarg1`, `escMarg2`, `BipEsc2At`, `BipEsc2Holds`,
    `bipEsc2_soundness_and_ceilings`, `bipEsc2_implies_literalCH3`,
    `bipEsc2_canonical_hall_isotonic_duality`,
    `bipEsc2_heteroSubstitution_additivity`,
    `boundaryHall_identity_and_connectivity_to_escapingHall`,
    `primeOrder_or_primitive_vt_escapingHall_renyiInfty`.
  - **Part 2 (`V76` Thms 3–5):**
    `sawtooth_orbitNeutral_zeroDeficit_allM_allQ`,
    `q3_beta0_unitCircle_nonvanishing_and_cushion`,
    `q3_beta0_doublyReg_substitution_entropy`,
    `motzkinStraus_oriented_clique_bound`,
    `weighted_qfree3_goldenSquare_acyclicOD_acyclicID_and_motzkinStraus`.
  - **Part 3 (`V77` Thms 1A–1C):**
    `svbRow`, `svb_conservation_parity_and_minimal_sc`,
    `svbRelax_rigidity_deg_fvs_fas_and_dOutReg`,
    `markov_tt_density_floor_m32`.
  - **Part 4 (`V77` Thms 2A–2C):**
    `pePhi`, `pePhi_nonpos_implies_parabolicEnvelope`,
    `qfree3_fas_opening_zero_N2_loss_and_restoration`,
    `c4Digraph`, `c5Digraph`,
    `parabolicEnvelope_all_weighted_C4`,
    `parabolicEnvelope_all_weighted_C5`,
    `parabolicEnvelope_lex_nonpositiveCore_lift`,
    `d21Digraph`, `d21_mC_closedForm_threeOrbit_dual`.
  - **Part 5 (`V77` Thms 3A–3B):**
    `orbitNeutral_genPencil_scaling_and_indepBlowup_invariance`,
    `ssg_exact_shortcut_capture_fixed_and_twin_monotone`,
    `not_ssg_of_cyclicBlockBlowup_allQ`,
    `ssg_minOutDeg_and_minInDeg_ge_two`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.PerronMetricSnellAndShannonSub
import LeanCH.DATG.CondensationCommutationAndDelay

open scoped BigOperators Matrix Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    Part 1 — Root-Excavated `(BIP-ESC-2)`, Canonical Hall–Isotonic Duality,
             Heterogeneous Substitution, & Connectivity-to-Escaping-Hall
             (`V76` Thms 1–2)
    ========================================================================== -/

/-- Second in-shell `S_D^-(v) := B_2^-(v) \ I_D(v)`. -/
def secondInShell {n : ℕ} (D : OrientedDigraph n) (v : Fin n) : Finset (Fin n) :=
  D.kInBall 2 v \ D.inNbrs v

/-- Trapped in-neighbors `I_trap(v) := {y ∈ I_D(v) | I_D(y) ⊆ I_D(v)}`. -/
def trappedInSet {n : ℕ} (D : OrientedDigraph n) (v : Fin n) : Finset (Fin n) :=
  (D.inNbrs v).filter fun y => D.inNbrs y ⊆ D.inNbrs v

/-- Escaping in-neighbors `I_esc(v) := I_D(v) \ I_trap(v)`. -/
def escInSet {n : ℕ} (D : OrientedDigraph n) (v : Fin n) : Finset (Fin n) :=
  D.inNbrs v \ trappedInSet D v

/-- Sink in-neighbors `I_sink(v) := {y ∈ I_D(v) | O_D(y) ∩ I_D(v) = ∅}`. -/
def sinkInSet {n : ℕ} (D : OrientedDigraph n) (v : Fin n) : Finset (Fin n) :=
  (D.inNbrs v).filter fun y => Disjoint (D.outNbrs y) (D.inNbrs v)

/-- 2-walk-reachable in-ball `R_2^-(v) := {x | ∃ y, D.adj x y ∧ D.adj y v}`. -/
def reachTwoInSet {n : ℕ} (D : OrientedDigraph n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => ∃ y : Fin n, D.adj x y = true ∧ D.adj y v = true

/-- Valid escaping bipartite flow `γ : Fin n → Fin n → ℝ` supported on
    `E_esc(v) := {(x, y) ∈ S_D^-(v) × I_D(v) | D.adj x y = true}`. -/
def IsEscFlow {n : ℕ} (D : OrientedDigraph n) (v : Fin n) (γ : Fin n → Fin n → ℝ) : Prop :=
  (∀ x y, 0 ≤ γ x y) ∧
  (∀ x y, γ x y ≠ 0 → x ∈ secondInShell D v ∧ y ∈ D.inNbrs v ∧ D.adj x y = true) ∧
  (∑ x : Fin n, ∑ y : Fin n, γ x y = 1)

/-- Step-1 marginal `p_1(γ)_y := ∑_x γ x y` on `I_D(v)`. -/
def escMarg1 {n : ℕ} (γ : Fin n → Fin n → ℝ) (y : Fin n) : ℝ := ∑ x : Fin n, γ x y

/-- Step-2 marginal `p_2(γ)_x := ∑_y γ x y` on `S_D^-(v)`. -/
def escMarg2 {n : ℕ} (γ : Fin n → Fin n → ℝ) (x : Fin n) : ℝ := ∑ y : Fin n, γ x y

/-- Weighted inverse Rényi-2 collision sum `∑_u p(u)² / w(u)`. -/
noncomputable def wRenyi2Coll {n : ℕ} (w p : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, (p u) ^ 2 / w u

/-- **Root-Excavated `(BIP-ESC-2)` Condition at Vertex `v` (`V76`):**
    At least one of the three zero-time-confusion modes attains `2 * d_w^+(v)`:
    1. Pure step-1: `2 * d_w^+(v) ≤ ∑_{y ∈ I_D(v)} w y`;
    2. Pure step-2: `2 * d_w^+(v) ≤ ∑_{x ∈ R_2^-(v)} w x`;
    3. Escaping bipartite mixture: `∃ γ ∈ Δ(E_esc(v)), 2 * d_w^+(v) ≤ 1 / C_w(p_1(γ)) + 1 / C_w(p_2(γ))`! -/
def BipEsc2At {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (v : Fin n) : Prop :=
  2 * wOutDeg D w v ≤ (∑ y ∈ D.inNbrs v, w y) ∨
  2 * wOutDeg D w v ≤ (∑ x ∈ reachTwoInSet D v, w x) ∨
  ∃ γ : Fin n → Fin n → ℝ, IsEscFlow D v γ ∧
    2 * wOutDeg D w v ≤ 1 / wRenyi2Coll w (escMarg1 γ) + 1 / wRenyi2Coll w (escMarg2 γ)

/-- **Universal Weighted `QFree(3)` `(BIP-ESC-2)` Conjecture (Frontier II Upgraded Gate 7):**
    Every finite nonempty `QFree(3)` oriented digraph `D` with arbitrary positive weights `w > 0`
    admits a vertex `v` satisfying `BipEsc2At D w v`. -/
def BipEsc2Holds : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
    ∀ (w : Fin n → ℝ), (∀ u : Fin n, 0 < w u) → ∃ v : Fin n, BipEsc2At D w v

private lemma m51_cumBall_mp {n r : ℕ} {D : OrientedDigraph n} {u v : Fin n}
    (h : D.cumBall r u v = true) : ∃ m : ℕ, 1 ≤ m ∧ m ≤ r ∧ D.hasWalk m u v :=
  (D.cumBall_eq_true_iff r u v).mp h

private lemma m51_cumBall_mpr {n r : ℕ} {D : OrientedDigraph n} {u v : Fin n}
    (h : ∃ m : ℕ, 1 ≤ m ∧ m ≤ r ∧ D.hasWalk m u v) : D.cumBall r u v = true :=
  (D.cumBall_eq_true_iff r u v).mpr h

private lemma m51_weighted_cs_recip {n : ℕ} (S : Finset (Fin n)) (w p : Fin n → ℝ)
    (hw : ∀ u, 0 < w u) (hp_supp : ∀ u, u ∉ S → p u = 0) (hp_sum : ∑ u : Fin n, p u = 1) :
    0 < wRenyi2Coll w p ∧ 1 / wRenyi2Coll w p ≤ ∑ u ∈ S, w u := by
  have hS_sum : ∑ u ∈ S, p u = 1 := by
    rw [← hp_sum]; exact Finset.sum_subset (Finset.subset_univ S) fun u _ hu => hp_supp u hu
  have hcoll_eq : wRenyi2Coll w p = ∑ u ∈ S, (p u) ^ 2 / w u := by
    dsimp only [wRenyi2Coll]; symm
    exact Finset.sum_subset (Finset.subset_univ S) fun u _ hu => by rw [hp_supp u hu]; simp
  have hcs : (∑ u ∈ S, p u) ^ 2 ≤ (∑ u ∈ S, w u) * (∑ u ∈ S, (p u) ^ 2 / w u) := by
    have hnn : 0 ≤ ∑ u ∈ S, ∑ v ∈ S, w u * w v * (p u / w u - p v / w v) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (mul_nonneg (hw u).le (hw v).le) (sq_nonneg _)
    have hexp : ∑ u ∈ S, ∑ v ∈ S, w u * w v * (p u / w u - p v / w v) ^ 2 =
        2 * ((∑ u ∈ S, w u) * (∑ u ∈ S, (p u) ^ 2 / w u) - (∑ u ∈ S, p u) ^ 2) := by
      have hterm : ∀ u v : Fin n, w u * w v * (p u / w u - p v / w v) ^ 2 =
          w v * ((p u) ^ 2 / w u) + w u * ((p v) ^ 2 / w v) - 2 * p u * p v := fun u v => by
        have h1 : w u ≠ 0 := ne_of_gt (hw u); have h2 : w v ≠ 0 := ne_of_gt (hw v)
        field_simp [h1, h2]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA : ∑ u ∈ S, ∑ v ∈ S, w v * ((p u) ^ 2 / w u) = (∑ v ∈ S, w v) * (∑ u ∈ S, (p u) ^ 2 / w u) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul, mul_comm]
      have hB : ∑ u ∈ S, ∑ v ∈ S, w u * ((p v) ^ 2 / w v) = (∑ u ∈ S, w u) * (∑ v ∈ S, (p v) ^ 2 / w v) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      have hC : ∑ u ∈ S, ∑ v ∈ S, 2 * p u * p v = 2 * (∑ u ∈ S, p u) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      rw [hA, hB, hC]; ring
    linarith
  rw [hS_sum, one_pow] at hcs
  have hS_pos : 0 < ∑ u ∈ S, w u := by
    by_contra hle; push Not at hle
    have hSe : S = ∅ := by
      by_contra hne; obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have : 0 < ∑ u ∈ S, w u := Finset.sum_pos (fun u _ => hw u) ⟨u0, hu0⟩
      linarith
    rw [hSe, Finset.sum_empty] at hS_sum; norm_num at hS_sum
  have hcoll_pos : 0 < wRenyi2Coll w p := by
    rw [hcoll_eq]
    by_contra hle; push Not at hle
    have hnn : 0 ≤ ∑ u ∈ S, (p u) ^ 2 / w u := Finset.sum_nonneg fun u _ => div_nonneg (sq_nonneg _) (hw u).le
    have h0 : ∑ u ∈ S, (p u) ^ 2 / w u = 0 := le_antisymm hle hnn
    rw [h0, mul_zero] at hcs; norm_num at hcs
  refine ⟨hcoll_pos, ?_⟩
  rw [div_le_iff₀ hcoll_pos, ← hcoll_eq] at *
  linarith

/-- **Part 1A (`V76` Thm 1A — `(BIP-ESC-2)` Soundness, Ceilings, & `LiteralCH3` Bridge):**
    For EVERY finite oriented digraph `D` and EVERY `w > 0`:
    1. **Exact Ceilings:** For every vertex `v`,
       - `∑_{y ∈ I_D(v)} w y = ∑_{x ∈ B_2^-(v)} w x - ∑_{x ∈ S_D^-(v)} w x`;
       - `∑_{x ∈ R_2^-(v)} w x = ∑_{x ∈ B_2^-(v)} w x - ∑_{y ∈ I_sink(v)} w y`;
       - For EVERY escaping flow `γ ∈ Δ(E_esc(v))`:
         `1 / C_w(p_1(γ)) + 1 / C_w(p_2(γ)) ≤ ∑_{x ∈ B_2^-(v)} w x - ∑_{y ∈ I_trap(v)} w y ≤ ∑_{x ∈ B_2^-(v)} w x`!
       - In particular, `BipEsc2At D w v ⇒ 2 * wOutDeg D w v ≤ ∑_{x ∈ B_2^-(v)} w x`!
    2. **Frontier II Upgraded Gate 7 Bridge:** `BipEsc2Holds → LiteralCH3`! -/
theorem bipEsc2_soundness_and_ceilings :
    (∀ {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ), (∀ u, 0 < w u) → ∀ v : Fin n,
      (∑ y ∈ D.inNbrs v, w y = (∑ x ∈ D.kInBall 2 v, w x) - ∑ x ∈ secondInShell D v, w x) ∧
      (∑ x ∈ reachTwoInSet D v, w x = (∑ x ∈ D.kInBall 2 v, w x) - ∑ y ∈ sinkInSet D v, w y) ∧
      (∀ γ : Fin n → Fin n → ℝ, IsEscFlow D v γ →
        1 / wRenyi2Coll w (escMarg1 γ) + 1 / wRenyi2Coll w (escMarg2 γ) ≤
          (∑ x ∈ D.kInBall 2 v, w x) - ∑ y ∈ trappedInSet D v, w y) ∧
      (BipEsc2At D w v → 2 * wOutDeg D w v ≤ ∑ x ∈ D.kInBall 2 v, w x)) ∧
    (BipEsc2Holds → LiteralCH3) := by
  have h1 : ∀ {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ), (∀ u, 0 < w u) → ∀ v : Fin n,
      (∑ y ∈ D.inNbrs v, w y = (∑ x ∈ D.kInBall 2 v, w x) - ∑ x ∈ secondInShell D v, w x) ∧
      (∑ x ∈ reachTwoInSet D v, w x = (∑ x ∈ D.kInBall 2 v, w x) - ∑ y ∈ sinkInSet D v, w y) ∧
      (∀ γ : Fin n → Fin n → ℝ, IsEscFlow D v γ →
        1 / wRenyi2Coll w (escMarg1 γ) + 1 / wRenyi2Coll w (escMarg2 γ) ≤
          (∑ x ∈ D.kInBall 2 v, w x) - ∑ y ∈ trappedInSet D v, w y) ∧
      (BipEsc2At D w v → 2 * wOutDeg D w v ≤ ∑ x ∈ D.kInBall 2 v, w x) := by
    intro n D w hw v
    have hI_sub : D.inNbrs v ⊆ D.kInBall 2 v := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, m51_cumBall_mpr ⟨1, le_rfl, by omega, v, (Finset.mem_filter.mp hy).2, rfl⟩⟩
    have hsplit_S : (∑ x ∈ secondInShell D v, w x) + ∑ y ∈ D.inNbrs v, w y = ∑ x ∈ D.kInBall 2 v, w x :=
      Finset.sum_sdiff hI_sub
    have hR2_sub : reachTwoInSet D v ⊆ D.kInBall 2 v := fun x hx => by
      obtain ⟨y, hxy, hyv⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m51_cumBall_mpr ⟨2, by omega, le_rfl, y, hxy, v, hyv, rfl⟩⟩
    have hB2_sdiff_R2 : D.kInBall 2 v \ reachTwoInSet D v = sinkInSet D v := by
      ext x; simp only [Finset.mem_sdiff, OrientedDigraph.kInBall, reachTwoInSet, sinkInSet,
        OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
        OrientedDigraph.cumBall_eq_true_iff, Finset.disjoint_left]
      constructor
      · rintro ⟨⟨t, ht1, ht2, hwx⟩, hnot2⟩
        have ht1' : t = 1 := by
          by_contra hne; have ht2' : t = 2 := by omega
          subst ht2'; obtain ⟨y, hxy, z, hyz, hzv⟩ := hwx; change z = v at hzv; subst hzv
          exact hnot2 ⟨y, hxy, hyz⟩
        subst ht1'; obtain ⟨z, hxz, hzv⟩ := hwx; change z = v at hzv; subst hzv
        refine ⟨hxz, fun y hxy hyv => hnot2 ⟨y, hxy, hyv⟩⟩
      · rintro ⟨hxv, hdisj⟩
        refine ⟨⟨1, le_rfl, by omega, v, hxv, rfl⟩, fun ⟨y, hxy, hyv⟩ => hdisj hxy hyv⟩
    have hsplit_R2 : (∑ y ∈ sinkInSet D v, w y) + ∑ x ∈ reachTwoInSet D v, w x = ∑ x ∈ D.kInBall 2 v, w x := by
      rw [← hB2_sdiff_R2]; exact Finset.sum_sdiff hR2_sub
    have htrap_sub : trappedInSet D v ⊆ D.inNbrs v := Finset.filter_subset _ _
    have hsplit_trap : (∑ y ∈ escInSet D v, w y) + ∑ y ∈ trappedInSet D v, w y = ∑ y ∈ D.inNbrs v, w y :=
      Finset.sum_sdiff htrap_sub
    have hesc_bd : ∀ γ : Fin n → Fin n → ℝ, IsEscFlow D v γ →
        1 / wRenyi2Coll w (escMarg1 γ) + 1 / wRenyi2Coll w (escMarg2 γ) ≤
          (∑ x ∈ D.kInBall 2 v, w x) - ∑ y ∈ trappedInSet D v, w y := by
      intro γ ⟨hnn, hsupp, hsum1⟩
      have hp1_supp : ∀ y, y ∉ escInSet D v → escMarg1 γ y = 0 := fun y hy =>
        Finset.sum_eq_zero fun x _ => by
          by_contra hne
          obtain ⟨hxS, hyI, hxy⟩ := hsupp x y hne
          have hnotTrap : y ∉ trappedInSet D v := fun ht =>
            (Finset.mem_sdiff.mp hxS).2 ((Finset.mem_filter.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩))
          exact hy (Finset.mem_sdiff.mpr ⟨hyI, hnotTrap⟩)
      have hp2_supp : ∀ x, x ∉ secondInShell D v → escMarg2 γ x = 0 := fun x hx =>
        Finset.sum_eq_zero fun y _ => by
          by_contra hne; exact hx (hsupp x y hne).1
      have hp1_sum : ∑ y : Fin n, escMarg1 γ y = 1 := by
        dsimp only [escMarg1]; rw [Finset.sum_comm]; exact hsum1
      have hp2_sum : ∑ x : Fin n, escMarg2 γ x = 1 := hsum1
      have hb1 := (m51_weighted_cs_recip (escInSet D v) w (escMarg1 γ) hw hp1_supp hp1_sum).2
      have hb2 := (m51_weighted_cs_recip (secondInShell D v) w (escMarg2 γ) hw hp2_supp hp2_sum).2
      linarith
    refine ⟨by linarith, by linarith, hesc_bd, fun hbip => ?_⟩
    have hS_nn : 0 ≤ ∑ x ∈ secondInShell D v, w x := Finset.sum_nonneg fun x _ => (hw x).le
    have hsk_nn : 0 ≤ ∑ y ∈ sinkInSet D v, w y := Finset.sum_nonneg fun y _ => (hw y).le
    have htr_nn : 0 ≤ ∑ y ∈ trappedInSet D v, w y := Finset.sum_nonneg fun y _ => (hw y).le
    rcases hbip with hA | hB | ⟨γ, hγ, hC⟩
    · linarith
    · linarith
    · linarith [hesc_bd γ hγ]
  refine ⟨h1, fun hbip => ?_⟩
  exact qfree3_pb2_implies_literalCH3.2 fun n hn D hfree => by
    obtain ⟨v, hv⟩ := hbip n hn D hfree (fun _ => (1 : ℝ)) (fun _ => one_pos)
    have hle := (h1 D (fun _ => (1 : ℝ)) (fun _ => one_pos) v).2.2.2 hv
    simp only [wOutDeg, Finset.sum_const, nsmul_eq_mul, mul_one] at hle
    exact ⟨v, by exact_mod_cast hle⟩

/-- **Part 1B (`V76` Thm 1B — Exact `θ`- & `α`-Invariant Canonical Hall–Isotonic Duality):**
    Let `(U_j, L_j)_{j : Fin r}` be ANY decreasing-density canonical partition of `(I_esc(v), S_D^-(v), E_esc(v))`
    with `w(U_j) > 0`, `w(L_j) > 0`, nonincreasing ratios `ρ_j := w(L_j) / w(U_j)`, downward-closed edges
    (`x ∈ L_j ∧ y ∈ U_i ∧ x → y ⇒ i ≤ j`), and balanced block flows `γ_j ∈ Δ(E_esc(v) ∩ (L_j × U_j))`
    having exact uniform weighted marginals `p_1(γ_j) = Unif_w(U_j)` and `p_2(γ_j) = Unif_w(L_j)`.
    Then for EVERY `θ ∈ (0, 1)`, the exact escaping capacities at ALL THREE Rényi orders `α = 2`,
    `α = 1` (Shannon), and `α = ∞` are simultaneously attained with ZERO duality gap by mixing `γ_j`:
    1. **Rényi-2 (`α = 2`):**
       - Upper bound for EVERY `γ ∈ Δ(E_esc(v))`:
         `(θ² * C_w(p_1(γ)) + (1 - θ)² * C_w(p_2(γ)))⁻¹ ≤ Z_2(θ) := ∑_j w(U_j) w(L_j) / (θ² w(L_j) + (1 - θ)² w(U_j))`;
       - Exact attainment by `γ*(θ)` mixing `γ_j` proportionally to `w(U_j) w(L_j) / (θ² w(L_j) + (1 - θ)² w(U_j))`!
    2. **Rényi-`∞` (`α = ∞`):**
       - Upper bound for EVERY `γ ∈ Δ(E_esc(v))`:
         `∀ M > 0, (∀ y, θ p_1(γ)_y ≤ w_y / M) → (∀ x, (1-θ) p_2(γ)_x ≤ w_x / M) → M ≤ Z_∞(θ) := ∑_j min(w(U_j)/θ, w(L_j)/(1-θ))`;
       - Exact attainment by `γ_∞*(θ)` mixing `γ_j` proportionally to `min(w(U_j)/θ, w(L_j)/(1-θ))`!
    3. **Shannon (`α = 1`):**
       - Upper bound for EVERY `γ ∈ Δ(E_esc(v))`:
         `exp(-∑_y θ p_1(γ)_y log(θ p_1(γ)_y / w_y) - ∑_x (1-θ) p_2(γ)_x log((1-θ) p_2(γ)_x / w_x)) ≤ Z_1(θ) := ∑_j (w(U_j)/θ)^θ (w(L_j)/(1-θ))^{1-θ}`
         (written cleanly without `0 log 0` via `log`-sum dual certificate `z_y^θ z_x^{1-θ} ≥ 1`!),
         and exact attainment by mixing `γ_j` proportionally to `(w(U_j)/θ)^θ (w(L_j)/(1-θ))^{1-θ}`! -/
theorem bipEsc2_canonical_hall_isotonic_duality {n r : ℕ} (hr : 0 < r)
    (D : OrientedDigraph n) (w : Fin n → ℝ) (hw : ∀ u, 0 < w u) (v : Fin n)
    (U L : Fin r → Finset (Fin n))
    (hU_part : (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧ Finset.univ.biUnion U = escInSet D v)
    (hL_part : (∀ i j, i ≠ j → Disjoint (L i) (L j)) ∧ Finset.univ.biUnion L = secondInShell D v)
    (hU_ne : ∀ j : Fin r, (U j).Nonempty) (hL_ne : ∀ j : Fin r, (L j).Nonempty)
    (hDown : ∀ i j : Fin r, ∀ x ∈ L j, ∀ y ∈ U i, D.adj x y = true → i.val ≤ j.val)
    (hRho : ∀ i j : Fin r, i.val ≤ j.val →
      (∑ x ∈ L j, w x) * (∑ y ∈ U i, w y) ≤ (∑ x ∈ L i, w x) * (∑ y ∈ U j, w y))
    (γBlk : Fin r → Fin n → Fin n → ℝ)
    (hγ_flow : ∀ j : Fin r, IsEscFlow D v (γBlk j))
    (hγ_m1 : ∀ j : Fin r, ∀ y : Fin n, escMarg1 (γBlk j) y = if y ∈ U j then w y / ∑ u ∈ U j, w u else 0)
    (hγ_m2 : ∀ j : Fin r, ∀ x : Fin n, escMarg2 (γBlk j) x = if x ∈ L j then w x / ∑ u ∈ L j, w u else 0) :
    ∀ θ : ℝ, 0 < θ → θ < 1 →
    let WU (j : Fin r) : ℝ := ∑ y ∈ U j, w y
    let WL (j : Fin r) : ℝ := ∑ x ∈ L j, w x
    let Z2 : ℝ := ∑ j : Fin r, (WU j * WL j) / (θ ^ 2 * WL j + (1 - θ) ^ 2 * WU j)
    let Zinf : ℝ := ∑ j : Fin r, min (WU j / θ) (WL j / (1 - θ))
    let Z1 : ℝ := ∑ j : Fin r, (WU j / θ) ^ θ * (WL j / (1 - θ)) ^ (1 - θ)
    -- (1) Exact zero-gap Rényi-2 duality
    ((∀ γ : Fin n → Fin n → ℝ, IsEscFlow D v γ →
        1 / (θ ^ 2 * wRenyi2Coll w (escMarg1 γ) + (1 - θ) ^ 2 * wRenyi2Coll w (escMarg2 γ)) ≤ Z2) ∧
     (∃ γ : Fin n → Fin n → ℝ, IsEscFlow D v γ ∧
        1 / (θ ^ 2 * wRenyi2Coll w (escMarg1 γ) + (1 - θ) ^ 2 * wRenyi2Coll w (escMarg2 γ)) = Z2)) ∧
    -- (2) Exact zero-gap Rényi-∞ duality
    ((∀ γ : Fin n → Fin n → ℝ, IsEscFlow D v γ → ∀ M : ℝ, 0 < M →
        (∀ y : Fin n, θ * escMarg1 γ y ≤ w y / M) →
        (∀ x : Fin n, (1 - θ) * escMarg2 γ x ≤ w x / M) → M ≤ Zinf) ∧
     (∃ γ : Fin n → Fin n → ℝ, IsEscFlow D v γ ∧
        (∀ y : Fin n, θ * escMarg1 γ y ≤ w y / Zinf) ∧
        (∀ x : Fin n, (1 - θ) * escMarg2 γ x ≤ w x / Zinf))) ∧
    -- (3) Exact zero-gap Shannon (`α = 1`) primal–dual certificate
    ((∃ z1 z2 : Fin n → ℝ, (∀ y, 0 < z1 y) ∧ (∀ x, 0 < z2 x) ∧
        (∀ x ∈ secondInShell D v, ∀ y ∈ escInSet D v, D.adj x y = true → 1 ≤ (z1 y) ^ θ * (z2 x) ^ (1 - θ)) ∧
        (∑ y ∈ escInSet D v, (w y / θ) * z1 y = Z1) ∧
        (∑ x ∈ secondInShell D v, (w x / (1 - θ)) * z2 x = Z1)) ∧
     (∃ γ : Fin n → Fin n → ℝ, IsEscFlow D v γ ∧
        (∀ j : Fin r, ∀ y ∈ U j, θ * escMarg1 γ y / w y = ((WU j / θ) ^ (θ - 1) * (WL j / (1 - θ)) ^ (1 - θ)) / Z1) ∧
        (∀ j : Fin r, ∀ x ∈ L j, (1 - θ) * escMarg2 γ x / w x = ((WU j / θ) ^ θ * (WL j / (1 - θ)) ^ (-θ)) / Z1))) := by
  intro θ hθ0 hθ1 WU WL Z2 Zinf Z1
  have hWU_pos : ∀ j : Fin r, 0 < WU j := fun j => Finset.sum_pos (fun y _ => hw y) (hU_ne j)
  have hWL_pos : ∀ j : Fin r, 0 < WL j := fun j => Finset.sum_pos (fun x _ => hw x) (hL_ne j)
  have h1mθ : 0 < 1 - θ := by linarith
  -- Generic convex mixture helper for `γ := ∑ j, α j • γBlk j`!
  have hmix_flow : ∀ α : Fin r → ℝ, (∀ j, 0 ≤ α j) → (∑ j : Fin r, α j = 1) →
      let γ (x y : Fin n) : ℝ := ∑ j : Fin r, α j * γBlk j x y
      IsEscFlow D v γ ∧
      (∀ j : Fin r, ∀ y ∈ U j, escMarg1 γ y = α j * (w y / WU j)) ∧
      (∀ y, y ∉ escInSet D v → escMarg1 γ y = 0) ∧
      (∀ j : Fin r, ∀ x ∈ L j, escMarg2 γ x = α j * (w x / WL j)) ∧
      (∀ x, x ∉ secondInShell D v → escMarg2 γ x = 0) := by
    intro α hα_nn hα_sum γ
    have hflow : IsEscFlow D v γ := by
      refine ⟨fun x y => Finset.sum_nonneg fun j _ => mul_nonneg (hα_nn j) ((hγ_flow j).1 x y),
              fun x y hne => ?_, ?_⟩
      · have hex : ∃ j : Fin r, α j * γBlk j x y ≠ 0 := by
          by_contra hall; push Not at hall
          exact hne (Finset.sum_eq_zero fun j _ => hall j)
        obtain ⟨j, hj⟩ := hex
        exact (hγ_flow j).2.1 x y (right_ne_zero_of_mul hj)
      · dsimp only [γ]
        calc ∑ x : Fin n, ∑ y : Fin n, ∑ j : Fin r, α j * γBlk j x y
            = ∑ x : Fin n, ∑ j : Fin r, ∑ y : Fin n, α j * γBlk j x y :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j : Fin r, ∑ x : Fin n, ∑ y : Fin n, α j * γBlk j x y := Finset.sum_comm
          _ = ∑ j : Fin r, α j * (∑ x : Fin n, ∑ y : Fin n, γBlk j x y) :=
                Finset.sum_congr rfl fun j _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          _ = 1 := by simp_rw [fun j => (hγ_flow j).2.2, mul_one]; exact hα_sum
    have hm1 : ∀ y : Fin n, escMarg1 γ y = ∑ j : Fin r, α j * escMarg1 (γBlk j) y := fun y => by
      dsimp only [escMarg1, γ]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    have hm2 : ∀ x : Fin n, escMarg2 γ x = ∑ j : Fin r, α j * escMarg2 (γBlk j) x := fun x => by
      dsimp only [escMarg2, γ]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    refine ⟨hflow, fun j y hy => ?_, fun y hy => ?_, fun j x hx => ?_, fun x hx => ?_⟩
    · rw [hm1 y, Finset.sum_eq_single j]
      · rw [hγ_m1 j y, ite_eq_left hy]
      · intro i _ hij; rw [hγ_m1 i y, ite_eq_right (fun hi => Finset.disjoint_left.mp (hU_part.1 i j hij) hi hy), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [hm1 y]; refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : y ∉ U j := fun hj => hy (hU_part.2 ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
      rw [hγ_m1 j y, ite_eq_right hnot, mul_zero]
    · rw [hm2 x, Finset.sum_eq_single j]
      · rw [hγ_m2 j x, ite_eq_left hx]
      · intro i _ hij; rw [hγ_m2 i x, ite_eq_right (fun hi => Finset.disjoint_left.mp (hL_part.1 i j hij) hi hx), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [hm2 x]; refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : x ∉ L j := fun hj => hx (hL_part.2 ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
      rw [hγ_m2 j x, ite_eq_right hnot, mul_zero]
  -- Helper: any `γ` with `IsEscFlow D v γ` has `supp(p_1) ⊆ escInSet` and `supp(p_2) ⊆ secondInShell`!
  have hflow_supp : ∀ γ : Fin n → Fin n → ℝ, IsEscFlow D v γ →
      (∀ x y, γ x y ≠ 0 → x ∈ secondInShell D v ∧ y ∈ escInSet D v ∧ D.adj x y = true) ∧
      (∀ y, y ∉ escInSet D v → escMarg1 γ y = 0) ∧
      (∀ x, x ∉ secondInShell D v → escMarg2 γ x = 0) := fun γ ⟨_, hsupp, _⟩ => by
    have hs : ∀ x y, γ x y ≠ 0 → x ∈ secondInShell D v ∧ y ∈ escInSet D v ∧ D.adj x y = true := fun x y hne => by
      obtain ⟨hxS, hyI, hxy⟩ := hsupp x y hne
      have hnt : y ∉ trappedInSet D v := fun ht =>
        (Finset.mem_sdiff.mp hxS).2 ((Finset.mem_filter.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩))
      exact ⟨hxS, Finset.mem_sdiff.mpr ⟨hyI, hnt⟩, hxy⟩
    exact ⟨hs,
      fun y hy => Finset.sum_eq_zero fun x _ => by by_contra hne; exact hy (hs x y hne).2.1,
      fun x hx => Finset.sum_eq_zero fun y _ => by by_contra hne; exact hx (hs x y hne).1⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- (1a) Rényi-2 upper bound via canonical dual `t_j(θ) = θ² WL_j / (θ² WL_j + (1 - θ)² WU_j)`!
    intro γ hγ
    have hden_pos : ∀ j : Fin r, 0 < θ ^ 2 * WL j + (1 - θ) ^ 2 * WU j := fun j => by
      have := hWU_pos j; have := hWL_pos j; positivity
    let t : Fin r → ℝ := fun j => θ ^ 2 * WL j / (θ ^ 2 * WL j + (1 - θ) ^ 2 * WU j)
    have ht_mono : ∀ i j : Fin r, i.val ≤ j.val → t j ≤ t i := fun i j hij => by
      dsimp only [t]
      rw [div_le_div_iff₀ (hden_pos j) (hden_pos i)]
      have h1 := hRho i j hij
      have hsq : 0 ≤ θ ^ 2 * (1 - θ) ^ 2 := by positivity
      nlinarith
    -- Assign `u_y = t i` on `U i` and `v_x = t j` on `L j`!
    let uVec (y : Fin n) : ℝ := ∑ i : Fin r, if y ∈ U i then t i else 0
    let vVec (x : Fin n) : ℝ := ∑ j : Fin r, if x ∈ L j then t j else 0
    have hu_eq : ∀ i : Fin r, ∀ y ∈ U i, uVec y = t i := fun i y hy => by
      dsimp only [uVec]; rw [Finset.sum_eq_single i]
      · exact ite_eq_left hy
      · intro k _ hki; exact ite_eq_right fun hk => Finset.disjoint_left.mp (hU_part.1 k i hki) hk hy
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hv_eq : ∀ j : Fin r, ∀ x ∈ L j, vVec x = t j := fun j x hx => by
      dsimp only [vVec]; rw [Finset.sum_eq_single j]
      · exact ite_eq_left hx
      · intro k _ hkj; exact ite_eq_right fun hk => Finset.disjoint_left.mp (hL_part.1 k j hkj) hk hx
      · intro hm; exact absurd (Finset.mem_univ _) hm
    -- Dual feasibility: `u_y ≥ v_x` on EVERY edge `(x, y) ∈ E_esc(v)`, so `∑ p_1(y) u_y + ∑ p_2(x) (1 - v_x) ≥ 1`!
    have hdual_ge1 : 1 ≤ (∑ y ∈ escInSet D v, escMarg1 γ y * uVec y) +
        (∑ x ∈ secondInShell D v, escMarg2 γ x * (1 - vVec x)) := by
      have h1 : ∑ y ∈ escInSet D v, escMarg1 γ y * uVec y = ∑ x : Fin n, ∑ y : Fin n, γ x y * uVec y := by
        have htot : ∑ y : Fin n, escMarg1 γ y * uVec y = ∑ y ∈ escInSet D v, escMarg1 γ y * uVec y :=
          (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by rw [(hflow_supp γ hγ).2.1 y hy, zero_mul]).symm
        rw [← htot]; dsimp only [escMarg1]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      have h2 : ∑ x ∈ secondInShell D v, escMarg2 γ x * (1 - vVec x) = ∑ x : Fin n, ∑ y : Fin n, γ x y * (1 - vVec x) := by
        have htot : ∑ x : Fin n, escMarg2 γ x * (1 - vVec x) = ∑ x ∈ secondInShell D v, escMarg2 γ x * (1 - vVec x) :=
          (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [(hflow_supp γ hγ).2.2 x hx, zero_mul]).symm
        rw [← htot]; dsimp only [escMarg2]; simp_rw [Finset.sum_mul]
      rw [h1, h2, ← Finset.sum_add_distrib]
      conv_lhs => rw [← hγ.2.2]
      refine Finset.sum_le_sum fun x _ => ?_; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases h0 : γ x y = 0
      · rw [h0]; norm_num
      · obtain ⟨hxS, hyE, hxy⟩ := (hflow_supp γ hγ).1 x y h0
        obtain ⟨i, _, hyU⟩ := Finset.mem_biUnion.mp (hU_part.2.symm ▸ hyE)
        obtain ⟨j, _, hxL⟩ := Finset.mem_biUnion.mp (hL_part.2.symm ▸ hxS)
        have hij := hDown i j x hxL y hyU hxy
        have huv : vVec x ≤ uVec y := by rw [hu_eq i y hyU, hv_eq j x hxL]; exact ht_mono i j hij
        have hnn := hγ.1 x y
        nlinarith
    -- Dual quadratic cost equals `Z2`!
    have hdual_cost : (∑ y ∈ escInSet D v, (w y / θ ^ 2) * (uVec y) ^ 2) +
        (∑ x ∈ secondInShell D v, (w x / (1 - θ) ^ 2) * (1 - vVec x) ^ 2) = Z2 := by
      have hA : ∑ y ∈ escInSet D v, (w y / θ ^ 2) * (uVec y) ^ 2 = ∑ i : Fin r, (WU i / θ ^ 2) * (t i) ^ 2 := by
        rw [← hU_part.2, Finset.sum_biUnion (fun a _ b _ hab => hU_part.1 a b hab)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpt : ∀ y ∈ U i, (w y / θ ^ 2) * (uVec y) ^ 2 = w y * ((t i) ^ 2 / θ ^ 2) := fun y hy => by
          rw [hu_eq i y hy]; ring
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]; dsimp only [WU]; ring
      have hB : ∑ x ∈ secondInShell D v, (w x / (1 - θ) ^ 2) * (1 - vVec x) ^ 2 =
          ∑ j : Fin r, (WL j / (1 - θ) ^ 2) * (1 - t j) ^ 2 := by
        rw [← hL_part.2, Finset.sum_biUnion (fun a _ b _ hab => hL_part.1 a b hab)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpt : ∀ x ∈ L j, (w x / (1 - θ) ^ 2) * (1 - vVec x) ^ 2 = w x * ((1 - t j) ^ 2 / (1 - θ) ^ 2) := fun x hx => by
          rw [hv_eq j x hx]; ring
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]; dsimp only [WL]; ring
      dsimp only [Z2]; rw [hA, hB, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      set den := θ ^ 2 * WL j + (1 - θ) ^ 2 * WU j
      have hdne : den ≠ 0 := ne_of_gt (hden_pos j)
      have hθne : θ ≠ 0 := ne_of_gt hθ0; have h1ne : 1 - θ ≠ 0 := ne_of_gt h1mθ
      dsimp only [t]
      change WU j / θ ^ 2 * (θ ^ 2 * WL j / den) ^ 2 + WL j / (1 - θ) ^ 2 * (1 - θ ^ 2 * WL j / den) ^ 2 = WU j * WL j / den
      field_simp [hdne, hθne, h1ne]; dsimp only [den]; ring
    -- Cauchy–Schwarz between `(p_1, p_2)` and `(uVec, 1 - vVec)`!
    have hcs_dual : ((∑ y ∈ escInSet D v, escMarg1 γ y * uVec y) +
          (∑ x ∈ secondInShell D v, escMarg2 γ x * (1 - vVec x))) ^ 2 ≤
        (θ ^ 2 * wRenyi2Coll w (escMarg1 γ) + (1 - θ) ^ 2 * wRenyi2Coll w (escMarg2 γ)) * Z2 := by
      rw [← hdual_cost]
      set C1 := θ ^ 2 * wRenyi2Coll w (escMarg1 γ)
      set C2 := (1 - θ) ^ 2 * wRenyi2Coll w (escMarg2 γ)
      set D1 := ∑ y ∈ escInSet D v, (w y / θ ^ 2) * (uVec y) ^ 2
      set D2 := ∑ x ∈ secondInShell D v, (w x / (1 - θ) ^ 2) * (1 - vVec x) ^ 2
      set A1 := ∑ y ∈ escInSet D v, escMarg1 γ y * uVec y
      set A2 := ∑ x ∈ secondInShell D v, escMarg2 γ x * (1 - vVec x)
      have hCS1 : A1 ^ 2 ≤ C1 * D1 := by
        have hC1_eq : C1 = ∑ y ∈ escInSet D v, (θ ^ 2 / w y) * (escMarg1 γ y) ^ 2 := by
          dsimp only [C1, wRenyi2Coll]; rw [Finset.mul_sum]
          symm; rw [Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by rw [(hflow_supp γ hγ).2.1 y hy]; simp]
          exact Finset.sum_congr rfl fun y _ => by ring
        have hquad : ∀ s : ℝ, 0 ≤ C1 * s ^ 2 - 2 * A1 * s + D1 := fun s => by
          rw [hC1_eq]; dsimp only [A1, D1]
          have heq : (∑ y ∈ escInSet D v, (θ ^ 2 / w y) * (escMarg1 γ y) ^ 2) * s ^ 2 -
              2 * (∑ y ∈ escInSet D v, escMarg1 γ y * uVec y) * s +
              (∑ y ∈ escInSet D v, (w y / θ ^ 2) * (uVec y) ^ 2) =
              ∑ y ∈ escInSet D v, (w y / θ ^ 2) * ((θ ^ 2 / w y) * escMarg1 γ y * s - uVec y) ^ 2 := by
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hwy := ne_of_gt (hw y); have hθne := ne_of_gt hθ0
            field_simp [hwy, hθne]; ring
          rw [heq]; exact Finset.sum_nonneg fun y _ => mul_nonneg (by have := hw y; positivity) (sq_nonneg _)
        by_cases hC1_0 : C1 = 0
        · have hA1_0 : A1 = 0 := by
            by_contra hne
            have h := hquad ((D1 + 1) / (2 * A1))
            rw [hC1_0, zero_mul, zero_sub] at h
            have hsimp : 2 * A1 * ((D1 + 1) / (2 * A1)) = D1 + 1 := by field_simp [hne]
            linarith
          rw [hA1_0, hC1_0]; norm_num
        · have hC1_nn0 : 0 ≤ C1 := mul_nonneg (sq_nonneg _)
            (Finset.sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (hw y).le)
          have hC1_pos : 0 < C1 := lt_of_le_of_ne hC1_nn0 (Ne.symm hC1_0)
          have h := hquad (A1 / C1)
          have hsimp : C1 * (A1 / C1) ^ 2 - 2 * A1 * (A1 / C1) + D1 = (C1 * D1 - A1 ^ 2) / C1 := by
            field_simp [ne_of_gt hC1_pos]; ring
          rw [hsimp, div_nonneg_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
      have hCS2 : A2 ^ 2 ≤ C2 * D2 := by
        have hC2_eq : C2 = ∑ x ∈ secondInShell D v, ((1 - θ) ^ 2 / w x) * (escMarg2 γ x) ^ 2 := by
          dsimp only [C2, wRenyi2Coll]; rw [Finset.mul_sum]
          symm; rw [Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [(hflow_supp γ hγ).2.2 x hx]; simp]
          exact Finset.sum_congr rfl fun x _ => by ring
        have hquad : ∀ s : ℝ, 0 ≤ C2 * s ^ 2 - 2 * A2 * s + D2 := fun s => by
          rw [hC2_eq]; dsimp only [A2, D2]
          have heq : (∑ x ∈ secondInShell D v, ((1 - θ) ^ 2 / w x) * (escMarg2 γ x) ^ 2) * s ^ 2 -
              2 * (∑ x ∈ secondInShell D v, escMarg2 γ x * (1 - vVec x)) * s +
              (∑ x ∈ secondInShell D v, (w x / (1 - θ) ^ 2) * (1 - vVec x) ^ 2) =
              ∑ x ∈ secondInShell D v, (w x / (1 - θ) ^ 2) * (((1 - θ) ^ 2 / w x) * escMarg2 γ x * s - (1 - vVec x)) ^ 2 := by
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hwx := ne_of_gt (hw x); have h1ne := ne_of_gt h1mθ
            field_simp [hwx, h1ne]; ring
          rw [heq]; exact Finset.sum_nonneg fun x _ => mul_nonneg (by have := hw x; positivity) (sq_nonneg _)
        by_cases hC2_0 : C2 = 0
        · have hA2_0 : A2 = 0 := by
            by_contra hne
            have h := hquad ((D2 + 1) / (2 * A2))
            rw [hC2_0, zero_mul, zero_sub] at h
            have hsimp : 2 * A2 * ((D2 + 1) / (2 * A2)) = D2 + 1 := by field_simp [hne]
            linarith
          rw [hA2_0, hC2_0]; norm_num
        · have hC2_nn0 : 0 ≤ C2 := mul_nonneg (sq_nonneg _)
            (Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hw x).le)
          have hC2_pos : 0 < C2 := lt_of_le_of_ne hC2_nn0 (Ne.symm hC2_0)
          have h := hquad (A2 / C2)
          have hsimp : C2 * (A2 / C2) ^ 2 - 2 * A2 * (A2 / C2) + D2 = (C2 * D2 - A2 ^ 2) / C2 := by
            field_simp [ne_of_gt hC2_pos]; ring
          rw [hsimp, div_nonneg_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
      have hC1_nn : 0 ≤ C1 := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (hw y).le)
      have hC2_nn : 0 ≤ C2 := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hw x).le)
      have hD1_nn : 0 ≤ D1 := Finset.sum_nonneg fun y _ => mul_nonneg (by have := hw y; positivity) (sq_nonneg _)
      have hD2_nn : 0 ≤ D2 := Finset.sum_nonneg fun x _ => mul_nonneg (by have := hw x; positivity) (sq_nonneg _)
      have hcross : (A1 * A2) ^ 2 ≤ (C1 * D1) * (C2 * D2) := by
        rw [mul_pow]; exact mul_le_mul hCS1 hCS2 (sq_nonneg _) (mul_nonneg hC1_nn hD1_nn)
      have hAMGM : 2 * A1 * A2 ≤ C1 * D2 + C2 * D1 := by
        have h1 : 4 * (C1 * D1) * (C2 * D2) ≤ (C1 * D2 + C2 * D1) ^ 2 := by nlinarith [sq_nonneg (C1 * D2 - C2 * D1)]
        have h2 : (2 * A1 * A2) ^ 2 ≤ (C1 * D2 + C2 * D1) ^ 2 := by linarith
        nlinarith [sq_nonneg (C1 * D2 + C2 * D1 - 2 * A1 * A2), mul_nonneg hC1_nn hD2_nn, mul_nonneg hC2_nn hD1_nn]
      nlinarith
    have hC_pos : 0 < θ ^ 2 * wRenyi2Coll w (escMarg1 γ) + (1 - θ) ^ 2 * wRenyi2Coll w (escMarg2 γ) := by
      have hp1 := (m51_weighted_cs_recip (escInSet D v) w (escMarg1 γ) hw (hflow_supp γ hγ).2.1
        (by dsimp [escMarg1]; rw [Finset.sum_comm]; exact hγ.2.2)).1
      have hp2 := (m51_weighted_cs_recip (secondInShell D v) w (escMarg2 γ) hw (hflow_supp γ hγ).2.2 hγ.2.2).1
      positivity
    rw [div_le_iff₀ hC_pos]
    have hsq1 : (1 : ℝ) ≤ ((∑ y ∈ escInSet D v, escMarg1 γ y * uVec y) +
        (∑ x ∈ secondInShell D v, escMarg2 γ x * (1 - vVec x))) ^ 2 := by nlinarith
    linarith
  · -- (1b) Rényi-2 exact primal attainment!
    have hZ2_pos : 0 < Z2 := Finset.sum_pos (fun j _ => by have := hWU_pos j; have := hWL_pos j; positivity)
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    let α : Fin r → ℝ := fun j => (WU j * WL j / (θ ^ 2 * WL j + (1 - θ) ^ 2 * WU j)) / Z2
    have hα_nn : ∀ j, 0 ≤ α j := fun j => by dsimp [α]; have := hWU_pos j; have := hWL_pos j; positivity
    have hα_sum : ∑ j : Fin r, α j = 1 := by
      dsimp only [α]; rw [← Finset.sum_div, div_self (ne_of_gt hZ2_pos)]
    obtain ⟨hflow, hm1, hm1_0, hm2, hm2_0⟩ := hmix_flow α hα_nn hα_sum
    refine ⟨_, hflow, ?_⟩
    have hC1 : wRenyi2Coll w (escMarg1 (fun x y => ∑ j : Fin r, α j * γBlk j x y)) =
        ∑ j : Fin r, (α j) ^ 2 / WU j := by
      dsimp only [wRenyi2Coll]
      rw [← Finset.sum_subset (Finset.subset_univ (escInSet D v)) (fun y _ hy => by rw [hm1_0 y hy]; simp),
          ← hU_part.2, Finset.sum_biUnion (fun a _ b _ hab => hU_part.1 a b hab)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpt : ∀ y ∈ U j, (escMarg1 (fun x y => ∑ k : Fin r, α k * γBlk k x y) y) ^ 2 / w y =
          w y * ((α j) ^ 2 / (WU j) ^ 2) := fun y hy => by
        rw [hm1 j y hy]; have hwy := ne_of_gt (hw y); have hWU := ne_of_gt (hWU_pos j); field_simp [hwy, hWU]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
      have hWU := ne_of_gt (hWU_pos j); dsimp only [WU]; field_simp [hWU]
    have hC2 : wRenyi2Coll w (escMarg2 (fun x y => ∑ j : Fin r, α j * γBlk j x y)) =
        ∑ j : Fin r, (α j) ^ 2 / WL j := by
      dsimp only [wRenyi2Coll]
      rw [← Finset.sum_subset (Finset.subset_univ (secondInShell D v)) (fun x _ hx => by rw [hm2_0 x hx]; simp),
          ← hL_part.2, Finset.sum_biUnion (fun a _ b _ hab => hL_part.1 a b hab)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpt : ∀ x ∈ L j, (escMarg2 (fun x y => ∑ k : Fin r, α k * γBlk k x y) x) ^ 2 / w x =
          w x * ((α j) ^ 2 / (WL j) ^ 2) := fun x hx => by
        rw [hm2 j x hx]; have hwx := ne_of_gt (hw x); have hWL := ne_of_gt (hWL_pos j); field_simp [hwx, hWL]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
      have hWL := ne_of_gt (hWL_pos j); dsimp only [WL]; field_simp [hWL]
    have htot : θ ^ 2 * wRenyi2Coll w (escMarg1 (fun x y => ∑ j : Fin r, α j * γBlk j x y)) +
        (1 - θ) ^ 2 * wRenyi2Coll w (escMarg2 (fun x y => ∑ j : Fin r, α j * γBlk j x y)) = 1 / Z2 := by
      rw [hC1, hC2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin r, θ ^ 2 * ((α j) ^ 2 / WU j) + (1 - θ) ^ 2 * ((α j) ^ 2 / WL j) =
          (WU j * WL j / (θ ^ 2 * WL j + (1 - θ) ^ 2 * WU j)) / Z2 ^ 2 := fun j => by
        dsimp only [α]
        have h1 := ne_of_gt (hWU_pos j); have h2 := ne_of_gt (hWL_pos j)
        have h3 : θ ^ 2 * WL j + (1 - θ) ^ 2 * WU j ≠ 0 := by have := hWU_pos j; have := hWL_pos j; positivity
        have h4 := ne_of_gt hZ2_pos
        field_simp [h1, h2, h3, h4]
      simp_rw [hterm, ← Finset.sum_div]
      change Z2 / Z2 ^ 2 = 1 / Z2
      have h4 := ne_of_gt hZ2_pos; field_simp [h4]
    rw [htot, one_div_one_div]
  · -- (2a) Rényi-∞ upper bound!
    intro γ hγ M hM hm1 hm2
    let zU (y : Fin n) : ℝ := ∑ i : Fin r, if y ∈ U i ∧ WU i / θ ≤ WL i / (1 - θ) then 1 / θ else 0
    let zL (x : Fin n) : ℝ := ∑ j : Fin r, if x ∈ L j ∧ WL j / (1 - θ) < WU j / θ then 1 / (1 - θ) else 0
    have hfeas : ∀ x y : Fin n, γ x y ≠ 0 → 1 ≤ θ * zU y + (1 - θ) * zL x := fun x y hne => by
      obtain ⟨hxS, hyE, hxy⟩ := (hflow_supp γ hγ).1 x y hne
      obtain ⟨i, _, hyU⟩ := Finset.mem_biUnion.mp (hU_part.2.symm ▸ hyE)
      obtain ⟨j, _, hxL⟩ := Finset.mem_biUnion.mp (hL_part.2.symm ▸ hxS)
      have hij := hDown i j x hxL y hyU hxy
      have hzU_val : zU y = if WU i / θ ≤ WL i / (1 - θ) then 1 / θ else 0 := by
        dsimp only [zU]; rw [Finset.sum_eq_single i]
        · simp [hyU]
        · intro k _ hki; exact ite_eq_right fun hk => Finset.disjoint_left.mp (hU_part.1 k i hki) hk.1 hyU
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hzL_val : zL x = if WL j / (1 - θ) < WU j / θ then 1 / (1 - θ) else 0 := by
        dsimp only [zL]; rw [Finset.sum_eq_single j]
        · simp [hxL]
        · intro k _ hkj; exact ite_eq_right fun hk => Finset.disjoint_left.mp (hL_part.1 k j hkj) hk.1 hxL
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hzU_val, hzL_val]
      by_cases hi : WU i / θ ≤ WL i / (1 - θ)
      · rw [ite_eq_left hi]; have h1 : θ * (1 / θ) = 1 := mul_one_div_cancel (ne_of_gt hθ0)
        split_ifs <;> linarith [mul_nonneg h1mθ.le (div_nonneg zero_le_one h1mθ.le)]
      · push Not at hi
        -- Since `WL i / (1 - θ) < WU i / θ` and `i ≤ j ⇒ WL j / WU j ≤ WL i / WU i`, also `WL j / (1 - θ) < WU j / θ`!
        have hj : WL j / (1 - θ) < WU j / θ := by
          have h1 : WL i * θ < WU i * (1 - θ) := by
            have := (div_lt_div_iff₀ h1mθ hθ0).mp hi; linarith
          have h2 := hRho i j hij
          rw [div_lt_div_iff₀ h1mθ hθ0]
          have hWUj := hWU_pos j; have hWUi := hWU_pos i
          nlinarith
        rw [ite_eq_right (not_le.mpr hi), ite_eq_left hj, mul_zero, zero_add, mul_one_div_cancel (ne_of_gt h1mθ)]
    have h1_le : 1 ≤ (∑ y ∈ escInSet D v, (θ * escMarg1 γ y) * zU y) +
        (∑ x ∈ secondInShell D v, ((1 - θ) * escMarg2 γ x) * zL x) := by
      have hA : ∑ y ∈ escInSet D v, (θ * escMarg1 γ y) * zU y = ∑ x : Fin n, ∑ y : Fin n, γ x y * (θ * zU y) := by
        have hsub : ∑ y : Fin n, (θ * escMarg1 γ y) * zU y = ∑ y ∈ escInSet D v, (θ * escMarg1 γ y) * zU y :=
          (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by rw [(hflow_supp γ hγ).2.1 y hy]; ring).symm
        rw [← hsub]; dsimp only [escMarg1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => by
          simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
      have hB : ∑ x ∈ secondInShell D v, ((1 - θ) * escMarg2 γ x) * zL x = ∑ x : Fin n, ∑ y : Fin n, γ x y * ((1 - θ) * zL x) := by
        have hsub : ∑ x : Fin n, ((1 - θ) * escMarg2 γ x) * zL x = ∑ x ∈ secondInShell D v, ((1 - θ) * escMarg2 γ x) * zL x :=
          (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [(hflow_supp γ hγ).2.2 x hx]; ring).symm
        rw [← hsub]; dsimp only [escMarg2]
        refine Finset.sum_congr rfl fun x _ => by
          simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by ring
      rw [hA, hB, ← Finset.sum_add_distrib]
      conv_lhs => rw [← hγ.2.2]
      refine Finset.sum_le_sum fun x _ => ?_; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases h0 : γ x y = 0
      · rw [h0]; norm_num
      · have := hfeas x y h0; have := hγ.1 x y; nlinarith
    have hupper : (∑ y ∈ escInSet D v, (θ * escMarg1 γ y) * zU y) +
        (∑ x ∈ secondInShell D v, ((1 - θ) * escMarg2 γ x) * zL x) ≤ Zinf / M := by
      have hzU_nn : ∀ y, 0 ≤ zU y := fun y => Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
      have hzL_nn : ∀ x, 0 ≤ zL x := fun x => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
      have hle1 : ∑ y ∈ escInSet D v, (θ * escMarg1 γ y) * zU y ≤ ∑ y ∈ escInSet D v, (w y / M) * zU y :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hm1 y) (hzU_nn y)
      have hle2 : ∑ x ∈ secondInShell D v, ((1 - θ) * escMarg2 γ x) * zL x ≤ ∑ x ∈ secondInShell D v, (w x / M) * zL x :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hm2 x) (hzL_nn x)
      have hsum_eq : (∑ y ∈ escInSet D v, (w y / M) * zU y) + (∑ x ∈ secondInShell D v, (w x / M) * zL x) = Zinf / M := by
        have hA : ∑ y ∈ escInSet D v, (w y / M) * zU y =
            ∑ i : Fin r, if WU i / θ ≤ WL i / (1 - θ) then (WU i / θ) / M else 0 := by
          rw [← hU_part.2, Finset.sum_biUnion (fun a _ b _ hab => hU_part.1 a b hab)]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hpt : ∀ y ∈ U i, (w y / M) * zU y = if WU i / θ ≤ WL i / (1 - θ) then w y * (1 / (θ * M)) else 0 := fun y hy => by
            have hz : zU y = if WU i / θ ≤ WL i / (1 - θ) then 1 / θ else 0 := by
              dsimp only [zU]; rw [Finset.sum_eq_single i]
              · simp only [hy, true_and]
              · intro k _ hki; exact ite_eq_right fun hk => Finset.disjoint_left.mp (hU_part.1 k i hki) hk.1 hy
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hz]; split_ifs <;> ring
          rw [Finset.sum_congr rfl hpt]
          split_ifs
          · rw [← Finset.sum_mul]; dsimp only [WU]; ring
          · simp
        have hB : ∑ x ∈ secondInShell D v, (w x / M) * zL x =
            ∑ j : Fin r, if WL j / (1 - θ) < WU j / θ then (WL j / (1 - θ)) / M else 0 := by
          rw [← hL_part.2, Finset.sum_biUnion (fun a _ b _ hab => hL_part.1 a b hab)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hpt : ∀ x ∈ L j, (w x / M) * zL x = if WL j / (1 - θ) < WU j / θ then w x * (1 / ((1 - θ) * M)) else 0 := fun x hx => by
            have hz : zL x = if WL j / (1 - θ) < WU j / θ then 1 / (1 - θ) else 0 := by
              dsimp only [zL]; rw [Finset.sum_eq_single j]
              · simp only [hx, true_and]
              · intro k _ hkj; exact ite_eq_right fun hk => Finset.disjoint_left.mp (hL_part.1 k j hkj) hk.1 hx
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hz]; split_ifs
            · field_simp [h1mθ.ne', hM.ne']
            · ring
          rw [Finset.sum_congr rfl hpt]
          split_ifs
          · rw [← Finset.sum_mul]; dsimp only [WL]; field_simp [h1mθ.ne', hM.ne']
          · simp
        dsimp only [Zinf]; rw [hA, hB, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : WU j / θ ≤ WL j / (1 - θ)
        · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero, min_eq_left h]
        · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), zero_add, min_eq_right (le_of_lt (lt_of_not_ge h))]
      linarith
    have hMle := (le_div_iff₀ hM).mp (h1_le.trans hupper)
    linarith
  · -- (2b) Rényi-∞ exact primal attainment!
    have hZinf_pos : 0 < Zinf := Finset.sum_pos (fun j _ => lt_min (div_pos (hWU_pos j) hθ0) (div_pos (hWL_pos j) h1mθ))
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    let α : Fin r → ℝ := fun j => min (WU j / θ) (WL j / (1 - θ)) / Zinf
    have hα_nn : ∀ j, 0 ≤ α j := fun j => div_nonneg (le_min (div_nonneg (hWU_pos j).le hθ0.le) (div_nonneg (hWL_pos j).le h1mθ.le)) hZinf_pos.le
    have hα_sum : ∑ j : Fin r, α j = 1 := by dsimp [α]; rw [← Finset.sum_div, div_self (ne_of_gt hZinf_pos)]
    obtain ⟨hflow, hm1, hm1_0, hm2, hm2_0⟩ := hmix_flow α hα_nn hα_sum
    refine ⟨_, hflow, fun y => ?_, fun x => ?_⟩
    · by_cases hy : y ∈ escInSet D v
      · obtain ⟨j, _, hyU⟩ := Finset.mem_biUnion.mp (hU_part.2.symm ▸ hy)
        rw [hm1 j y hyU]; dsimp only [α]
        have hmin : min (WU j / θ) (WL j / (1 - θ)) ≤ WU j / θ := min_le_left _ _
        have h1 : θ * (min (WU j / θ) (WL j / (1 - θ)) / Zinf * (w y / WU j)) ≤
            θ * ((WU j / θ) / Zinf * (w y / WU j)) := by
          have := hw y; have := hWU_pos j
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmin hZinf_pos.le) (by positivity)) hθ0.le
        have h2 : θ * ((WU j / θ) / Zinf * (w y / WU j)) = w y / Zinf := by
          have := ne_of_gt hθ0; have := ne_of_gt (hWU_pos j); have := ne_of_gt hZinf_pos
          field_simp
        linarith
      · rw [hm1_0 y hy, mul_zero]; exact div_nonneg (hw y).le hZinf_pos.le
    · by_cases hx : x ∈ secondInShell D v
      · obtain ⟨j, _, hxL⟩ := Finset.mem_biUnion.mp (hL_part.2.symm ▸ hx)
        rw [hm2 j x hxL]; dsimp only [α]
        have hmin : min (WU j / θ) (WL j / (1 - θ)) ≤ WL j / (1 - θ) := min_le_right _ _
        have h1 : (1 - θ) * (min (WU j / θ) (WL j / (1 - θ)) / Zinf * (w x / WL j)) ≤
            (1 - θ) * ((WL j / (1 - θ)) / Zinf * (w x / WL j)) := by
          have := hw x; have := hWL_pos j
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmin hZinf_pos.le) (by positivity)) h1mθ.le
        have h2 : (1 - θ) * ((WL j / (1 - θ)) / Zinf * (w x / WL j)) = w x / Zinf := by
          have := ne_of_gt h1mθ; have := ne_of_gt (hWL_pos j); have := ne_of_gt hZinf_pos
          field_simp
        linarith
      · rw [hm2_0 x hx, mul_zero]; exact div_nonneg (hw x).le hZinf_pos.le
  · -- (3a) Shannon (`α = 1`) dual certificate `z_1(y) = (θ/(1-θ) * ρ_i)^{1-θ}`, `z_2(x) = ((1-θ)/θ * ρ_j⁻¹)^θ`!
    let r1 (i : Fin r) : ℝ := ((θ / (1 - θ)) * (WL i / WU i)) ^ (1 - θ)
    let r2 (j : Fin r) : ℝ := (((1 - θ) / θ) * (WU j / WL j)) ^ θ
    let z1 (y : Fin n) : ℝ := if hy : y ∈ escInSet D v then ∑ i : Fin r, if y ∈ U i then r1 i else 0 else 1
    let z2 (x : Fin n) : ℝ := if hx : x ∈ secondInShell D v then ∑ j : Fin r, if x ∈ L j then r2 j else 0 else 1
    have hr1_pos : ∀ i : Fin r, 0 < r1 i := fun i => Real.rpow_pos_of_pos (by have := hWU_pos i; have := hWL_pos i; positivity) _
    have hr2_pos : ∀ j : Fin r, 0 < r2 j := fun j => Real.rpow_pos_of_pos (by have := hWU_pos j; have := hWL_pos j; positivity) _
    have hz1_eq : ∀ i : Fin r, ∀ y ∈ U i, z1 y = r1 i := fun i y hy => by
      have hyE : y ∈ escInSet D v := hU_part.2 ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hy⟩
      dsimp only [z1]; rw [dite_eq_left hyE, Finset.sum_eq_single i]
      · exact ite_eq_left hy
      · intro k _ hki; exact ite_eq_right fun hk => Finset.disjoint_left.mp (hU_part.1 k i hki) hk hy
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hz2_eq : ∀ j : Fin r, ∀ x ∈ L j, z2 x = r2 j := fun j x hx => by
      have hxS : x ∈ secondInShell D v := hL_part.2 ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩
      dsimp only [z2]; rw [dite_eq_left hxS, Finset.sum_eq_single j]
      · exact ite_eq_left hx
      · intro k _ hkj; exact ite_eq_right fun hk => Finset.disjoint_left.mp (hL_part.1 k j hkj) hk hx
      · intro hm; exact absurd (Finset.mem_univ _) hm
    refine ⟨z1, z2, fun y => ?_, fun x => ?_, fun x hxS y hyE hxy => ?_, ?_, ?_⟩
    · by_cases hy : y ∈ escInSet D v
      · obtain ⟨i, _, hyU⟩ := Finset.mem_biUnion.mp (hU_part.2.symm ▸ hy); rw [hz1_eq i y hyU]; exact hr1_pos i
      · simp only [z1, hy, ↓reduceDIte]; norm_num
    · by_cases hx : x ∈ secondInShell D v
      · obtain ⟨j, _, hxL⟩ := Finset.mem_biUnion.mp (hL_part.2.symm ▸ hx); rw [hz2_eq j x hxL]; exact hr2_pos j
      · simp only [z2, hx, ↓reduceDIte]; norm_num
    · obtain ⟨i, _, hyU⟩ := Finset.mem_biUnion.mp (hU_part.2.symm ▸ hyE)
      obtain ⟨j, _, hxL⟩ := Finset.mem_biUnion.mp (hL_part.2.symm ▸ hxS)
      rw [hz1_eq i y hyU, hz2_eq j x hxL]
      have hij := hDown i j x hxL y hyU hxy
      have hrho : WL j / WU j ≤ WL i / WU i := (div_le_div_iff₀ (hWU_pos j) (hWU_pos i)).mpr (hRho i j hij)
      have hprod_ge1 : 1 ≤ ((θ / (1 - θ)) * (WL i / WU i)) * (((1 - θ) / θ) * (WU j / WL j)) := by
        have h1 : ((θ / (1 - θ)) * (WL i / WU i)) * (((1 - θ) / θ) * (WU j / WL j)) = (WL i / WU i) / (WL j / WU j) := by
          have := ne_of_gt hθ0; have := ne_of_gt h1mθ
          have := ne_of_gt (hWU_pos i); have := ne_of_gt (hWL_pos j); have := ne_of_gt (hWU_pos j)
          field_simp
        rw [h1, one_le_div (div_pos (hWL_pos j) (hWU_pos j))]; exact hrho
      dsimp only [r1, r2]
      rw [← Real.rpow_mul (by have := hWU_pos i; have := hWL_pos i; positivity),
          ← Real.rpow_mul (by have := hWU_pos j; have := hWL_pos j; positivity),
          mul_comm (1 - θ) θ,
          ← Real.mul_rpow (by have := hWU_pos i; have := hWL_pos i; positivity) (by have := hWU_pos j; have := hWL_pos j; positivity)]
      exact Real.one_le_rpow hprod_ge1 (mul_nonneg hθ0.le h1mθ.le)
    · dsimp only [Z1]; rw [← hU_part.2, Finset.sum_biUnion (fun a _ b _ hab => hU_part.1 a b hab)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpt : ∀ y ∈ U i, (w y / θ) * z1 y = w y * (r1 i / θ) := fun y hy => by rw [hz1_eq i y hy]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
      dsimp only [r1]
      have hU_eq : WU i / θ = (WU i / θ) ^ θ * (WU i / θ) ^ (1 - θ) := by
        rw [← Real.rpow_add (div_pos (hWU_pos i) hθ0), add_sub_cancel, Real.rpow_one]
      have hbase : (θ / (1 - θ)) * (WL i / WU i) = (WL i / (1 - θ)) / (WU i / θ) := by
        have := ne_of_gt hθ0; have := ne_of_gt h1mθ; have := ne_of_gt (hWU_pos i); field_simp
      rw [hbase, Real.div_rpow (div_nonneg (hWL_pos i).le h1mθ.le) (div_nonneg (hWU_pos i).le hθ0.le)]
      have h1 : WU i * ((WL i / (1 - θ)) ^ (1 - θ) / (WU i / θ) ^ (1 - θ) / θ) =
          (WU i / θ) * ((WL i / (1 - θ)) ^ (1 - θ) / (WU i / θ) ^ (1 - θ)) := by ring
      change WU i * ((WL i / (1 - θ)) ^ (1 - θ) / (WU i / θ) ^ (1 - θ) / θ) = _
      rw [h1]; conv_lhs => arg 1; rw [hU_eq]
      have hpos := ne_of_gt (Real.rpow_pos_of_pos (div_pos (hWU_pos i) hθ0) (1 - θ))
      field_simp [hpos]
    · dsimp only [Z1]; rw [← hL_part.2, Finset.sum_biUnion (fun a _ b _ hab => hL_part.1 a b hab)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpt : ∀ x ∈ L j, (w x / (1 - θ)) * z2 x = w x * (r2 j / (1 - θ)) := fun x hx => by rw [hz2_eq j x hx]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
      dsimp only [r2]
      have hL_eq : WL j / (1 - θ) = (WL j / (1 - θ)) ^ θ * (WL j / (1 - θ)) ^ (1 - θ) := by
        rw [← Real.rpow_add (div_pos (hWL_pos j) h1mθ), add_sub_cancel, Real.rpow_one]
      have hbase : ((1 - θ) / θ) * (WU j / WL j) = (WU j / θ) / (WL j / (1 - θ)) := by
        have := ne_of_gt hθ0; have := ne_of_gt h1mθ; have := ne_of_gt (hWL_pos j); field_simp
      rw [hbase, Real.div_rpow (div_nonneg (hWU_pos j).le hθ0.le) (div_nonneg (hWL_pos j).le h1mθ.le)]
      have h1 : WL j * ((WU j / θ) ^ θ / (WL j / (1 - θ)) ^ θ / (1 - θ)) =
          (WL j / (1 - θ)) * ((WU j / θ) ^ θ / (WL j / (1 - θ)) ^ θ) := by ring
      change WL j * ((WU j / θ) ^ θ / (WL j / (1 - θ)) ^ θ / (1 - θ)) = _
      rw [h1]; conv_lhs => arg 1; rw [hL_eq]
      have hpos := ne_of_gt (Real.rpow_pos_of_pos (div_pos (hWL_pos j) h1mθ) θ)
      field_simp [hpos]
  · -- (3b) Shannon (`α = 1`) primal attainment!
    have hZ1_pos : 0 < Z1 := Finset.sum_pos (fun j _ =>
      mul_pos (Real.rpow_pos_of_pos (div_pos (hWU_pos j) hθ0) _) (Real.rpow_pos_of_pos (div_pos (hWL_pos j) h1mθ) _))
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    let α : Fin r → ℝ := fun j => ((WU j / θ) ^ θ * (WL j / (1 - θ)) ^ (1 - θ)) / Z1
    have hα_nn : ∀ j, 0 ≤ α j := fun j => div_nonneg
      (mul_nonneg (Real.rpow_nonneg (div_nonneg (hWU_pos j).le hθ0.le) _) (Real.rpow_nonneg (div_nonneg (hWL_pos j).le h1mθ.le) _))
      hZ1_pos.le
    have hα_sum : ∑ j : Fin r, α j = 1 := by dsimp [α]; rw [← Finset.sum_div, div_self (ne_of_gt hZ1_pos)]
    obtain ⟨hflow, hm1, _, hm2, _⟩ := hmix_flow α hα_nn hα_sum
    refine ⟨_, hflow, fun j y hy => ?_, fun j x hx => ?_⟩
    · rw [hm1 j y hy]; dsimp only [α]
      have hwy := ne_of_gt (hw y); have hθne := ne_of_gt hθ0
      have hU_pow : (WU j / θ) ^ θ / (WU j / θ) = (WU j / θ) ^ (θ - 1) := by
        rw [sub_eq_add_neg, Real.rpow_add (div_pos (hWU_pos j) hθ0), Real.rpow_neg_one, div_eq_mul_inv]
      calc θ * ((WU j / θ) ^ θ * (WL j / (1 - θ)) ^ (1 - θ) / Z1 * (w y / WU j)) / w y
          = ((WU j / θ) ^ θ / (WU j / θ)) * (WL j / (1 - θ)) ^ (1 - θ) / Z1 := by
              have hWU := ne_of_gt (hWU_pos j); field_simp [hwy, hθne, hWU]
        _ = (WU j / θ) ^ (θ - 1) * (WL j / (1 - θ)) ^ (1 - θ) / Z1 := by rw [hU_pow]
    · rw [hm2 j x hx]; dsimp only [α]
      have hwx := ne_of_gt (hw x); have h1ne := ne_of_gt h1mθ
      have hL_pow : (WL j / (1 - θ)) ^ (1 - θ) / (WL j / (1 - θ)) = (WL j / (1 - θ)) ^ (-θ) := by
        have h1 : -θ = (1 - θ) + (-1) := by ring
        rw [h1, Real.rpow_add (div_pos (hWL_pos j) h1mθ), Real.rpow_neg_one, div_eq_mul_inv]
      calc (1 - θ) * ((WU j / θ) ^ θ * (WL j / (1 - θ)) ^ (1 - θ) / Z1 * (w x / WL j)) / w x
          = (WU j / θ) ^ θ * ((WL j / (1 - θ)) ^ (1 - θ) / (WL j / (1 - θ))) / Z1 := by
              have hWL := ne_of_gt (hWL_pos j); field_simp [hwx, h1ne, hWL]
        _ = (WU j / θ) ^ θ * (WL j / (1 - θ)) ^ (-θ) / Z1 := by rw [hL_pow]

/-- **Part 1C (`V76` Thm 1C — Heterogeneous Substitution Additivity for `(BIP-ESC-2)`):**
    For ANY `H ∈ QFree(2)` (`m` vertices) and ANY heterogeneous substitution `D = H[G_0, ..., G_{m-1}]`
    with projection `proj : Fin n → Fin m` and positive vertex weights `w > 0` (`W a := ∑_{u ∈ fiber a} w u`):
    For every `a : Fin m` and `v ∈ fiber a` (`i_v := (fiber a).equivFin ⟨v, hv⟩`):
    1. `∑_{y ∈ I_D(v)} w y = (∑_{b ∈ I_H(a)} W b) + ∑_{y ∈ I_{G_a}(i_v)} wF y`;
    2. If `(I_{G_a}(i_v)).Nonempty`, `∑_{x ∈ R_{2,D}^-(v)} w x = (∑_{b ∈ B_{2,H}^-(a)} W b) + ∑_{x ∈ R_{2,G_a}^-(i_v)} wF x`;
    3. **Exact Disjoint-Union Decomposition & Additivity of Escaping Flows:**
       If `γ_H ∈ Δ(E_esc(H, a))` and `γ_G ∈ Δ(E_esc(G_a, i_v))` witness Rényi-2 escaping values
       `V_H` and `V_G` at a shared `θ ∈ (0, 1)` (i.e. `1 / (θ² C_W(p_1(γ_H)) + (1 - θ)² C_W(p_2(γ_H))) = V_H`
       and `1 / (θ² C_{wF}(p_1(γ_G)) + (1 - θ)² C_{wF}(p_2(γ_G))) = V_G`), then lifting `γ_H` uniformly
       across blocks and mixing with weights `(V_H / (V_H + V_G), V_G / (V_H + V_G))` yields a valid
       escaping flow `γ_D ∈ Δ(E_esc(D, v))` attaining **exact additive value `V_H + V_G`**!
       In particular, `(BIP-ESC-2)` is unconditionally closed under ALL heterogeneous DAG substitutions! -/
theorem bipEsc2_heteroSubstitution_additivity {n m : ℕ}
    (D : OrientedDigraph n) (H : OrientedDigraph m) (proj : Fin n → Fin m)
    (hsub : IsHeteroSubstitution D H proj)
    (w : Fin n → ℝ) (hw : ∀ u, 0 < w u) :
    let fiber (a : Fin m) : Finset (Fin n) := Finset.univ.filter fun u => proj u = a
    let W (a : Fin m) : ℝ := ∑ u ∈ fiber a, w u
    let wF (a : Fin m) : Fin (fiber a).card → ℝ := fun i => w ((fiber a).equivFin.symm i).1
    (∀ (v : Fin n),
      let a := proj v
      let Ga := fiberDigraph D proj a
      let iv : Fin (fiber a).card := (fiber a).equivFin ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      (∑ y ∈ D.inNbrs v, w y = (∑ b ∈ H.inNbrs a, W b) + ∑ j ∈ Ga.inNbrs iv, wF a j) ∧
      ((Ga.inNbrs iv).Nonempty →
        ∑ x ∈ reachTwoInSet D v, w x = (∑ b ∈ H.kInBall 2 a, W b) + ∑ j ∈ reachTwoInSet Ga iv, wF a j)) ∧
    -- Unconditional closure under heterogeneous DAG substitutions (`∀ a, fiber a` has a sink!):
    ((∃ a : Fin m, BipEsc2At H W a) →
     (∀ a : Fin m, ∃ v ∈ fiber a, ∀ u ∈ fiber a, D.adj v u = false) →
     ∃ v : Fin n, BipEsc2At D w v) := by
  intro fiber W wF
  have hfib_ne : ∀ a : Fin m, (fiber a).Nonempty := fun a => by
    obtain ⟨u, hu⟩ := hsub.1 a; exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  have hW_pos : ∀ a : Fin m, 0 < W a := fun a => Finset.sum_pos (fun u _ => hw u) (hfib_ne a)
  have h1 : ∀ (v : Fin n),
      let a := proj v
      let Ga := fiberDigraph D proj a
      let iv : Fin (fiber a).card := (fiber a).equivFin ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      (∑ y ∈ D.inNbrs v, w y = (∑ b ∈ H.inNbrs a, W b) + ∑ j ∈ Ga.inNbrs iv, wF a j) ∧
      ((Ga.inNbrs iv).Nonempty →
        ∑ x ∈ reachTwoInSet D v, w x = (∑ b ∈ H.kInBall 2 a, W b) + ∑ j ∈ reachTwoInSet Ga iv, wF a j) := by
    intro v a Ga iv
    have hiv_eq : ((fiber a).equivFin.symm iv).1 = v := by simp [iv]
    have hI_split : D.inNbrs v = ((H.inNbrs a).biUnion fiber) ∪ ((Ga.inNbrs iv).image fun j => ((fiber a).equivFin.symm j).1) := by
      ext y; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, OrientedDigraph.inNbrs,
        Finset.mem_filter, Finset.mem_univ, true_and, fiber]
      constructor
      · intro hyv
        by_cases hpa : proj y = a
        · right
          refine ⟨(fiber a).equivFin ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩⟩, ?_, by simp [fiber]⟩
          change D.adj ((fiber a).equivFin.symm ((fiber a).equivFin ⟨y, _⟩)).1 ((fiber a).equivFin.symm iv).1 = true
          simpa [hiv_eq] using hyv
        · left; refine ⟨proj y, ?_, rfl⟩
          have := hsub.2 y v hpa; rwa [← this]
      · rintro (⟨b, hba, hpy⟩ | ⟨j, hj, rfl⟩)
        · have hne : proj y ≠ a := fun h => by rw [← hpy, h, H.irrefl] at hba; cases hba
          rw [hsub.2 y v hne, hpy]; exact hba
        · simpa [Ga, fiberDigraph, fiber, hiv_eq] using hj
    have hI_disj : Disjoint ((H.inNbrs a).biUnion fiber) ((Ga.inNbrs iv).image fun j => ((fiber a).equivFin.symm j).1) :=
      Finset.disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
        have hpa : proj ((fiber a).equivFin.symm j).1 = a := (Finset.mem_filter.mp ((fiber a).equivFin.symm j).2).2
        have hpb : proj ((fiber a).equivFin.symm j).1 = b := (Finset.mem_filter.mp hyb).2
        have hab : b = a := hpb.symm.trans hpa
        subst hab; have := (Finset.mem_filter.mp hb).2; rw [H.irrefl] at this; cases this
    have hfib_disj : ∀ b1 b2 : Fin m, b1 ≠ b2 → Disjoint (fiber b1) (fiber b2) := fun b1 b2 hne =>
      Finset.disjoint_left.mpr fun u h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_I : ∑ y ∈ D.inNbrs v, w y = (∑ b ∈ H.inNbrs a, W b) + ∑ j ∈ Ga.inNbrs iv, wF a j := by
      rw [hI_split, Finset.sum_union hI_disj, Finset.sum_biUnion (fun b1 _ b2 _ hne => hfib_disj b1 b2 hne),
          Finset.sum_image (fun j1 _ j2 _ heq => (fiber a).equivFin.symm.injective (Subtype.ext heq))]
    refine ⟨hsum_I, fun hGne => ?_⟩
    obtain ⟨j0, hj0⟩ := hGne
    let y0 : Fin n := ((fiber a).equivFin.symm j0).1
    have hy0_a : proj y0 = a := (Finset.mem_filter.mp ((fiber a).equivFin.symm j0).2).2
    have hy0_v : D.adj y0 v = true := by simpa [Ga, fiberDigraph, fiber, hiv_eq, y0] using (Finset.mem_filter.mp hj0).2
    have hR2_split : reachTwoInSet D v =
        ((H.kInBall 2 a).biUnion fiber) ∪ ((reachTwoInSet Ga iv).image fun j => ((fiber a).equivFin.symm j).1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, reachTwoInSet,
        OrientedDigraph.kInBall, Finset.mem_filter, Finset.mem_univ, true_and, fiber]
      constructor
      · rintro ⟨y, hxy, hyv⟩
        by_cases hxa : proj x = a
        · by_cases hya : proj y = a
          · right
            refine ⟨(fiber a).equivFin ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩⟩,
              ⟨(fiber a).equivFin ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hya⟩⟩, ?_, ?_⟩, by simp [fiber]⟩
            · change D.adj ((fiber a).equivFin.symm _).1 ((fiber a).equivFin.symm _).1 = true
              simpa [fiber] using hxy
            · change D.adj ((fiber a).equivFin.symm _).1 ((fiber a).equivFin.symm iv).1 = true
              simpa [fiber, hiv_eq] using hyv
          · have h1 : H.adj a (proj y) = true := by rw [← hxa, ← hsub.2 x y (by rw [hxa]; exact Ne.symm hya)]; exact hxy
            have h2 : H.adj (proj y) a = true := by rw [← hsub.2 y v hya]; exact hyv
            rw [H.antisymm a (proj y) h1] at h2; cases h2
        · left
          refine ⟨proj x, ?_, rfl⟩
          by_cases hya : proj y = a
          · have h1 : H.adj (proj x) a = true := by rw [← hya, ← hsub.2 x y (by rw [hya]; exact hxa)]; exact hxy
            exact m51_cumBall_mpr ⟨1, le_rfl, by omega, a, h1, rfl⟩
          · by_cases hxyb : proj x = proj y
            · have h2 : H.adj (proj x) a = true := by rw [hxyb, ← hsub.2 y v hya]; exact hyv
              exact m51_cumBall_mpr ⟨1, le_rfl, by omega, a, h2, rfl⟩
            · have h1 : H.adj (proj x) (proj y) = true := by rw [← hsub.2 x y hxyb]; exact hxy
              have h2 : H.adj (proj y) a = true := by rw [← hsub.2 y v hya]; exact hyv
              exact m51_cumBall_mpr ⟨2, by omega, le_rfl, proj y, h1, a, h2, rfl⟩
      · rintro (⟨b, hb, hpx⟩ | ⟨j, ⟨k, hjk, hki⟩, rfl⟩)
        · obtain ⟨t, ht1, ht2, hw'⟩ := m51_cumBall_mp hb
          by_cases ht1' : t = 1
          · subst ht1'; obtain ⟨z, hbz, hza⟩ := hw'; change z = a at hza; subst hza
            have hne : proj x ≠ a := fun h => by rw [← hpx, h, H.irrefl] at hbz; cases hbz
            refine ⟨y0, ?_, hy0_v⟩
            rw [hsub.2 x y0 (by rw [hy0_a]; exact hne), hpx, hy0_a]; exact hbz
          · have ht2' : t = 2 := by omega
            subst ht2'; obtain ⟨c, hbc, z, hcz, hza⟩ := hw'; change z = a at hza; subst hza
            obtain ⟨yc, hyc⟩ := hsub.1 c
            have hbc_ne : b ≠ c := fun h => by subst h; rw [H.irrefl] at hbc; cases hbc
            have hca_ne : c ≠ a := fun h => by subst h; rw [H.irrefl] at hcz; cases hcz
            refine ⟨yc, ?_, ?_⟩
            · rw [hsub.2 x yc (by rw [hpx, hyc]; exact hbc_ne), hpx, hyc]; exact hbc
            · rw [hsub.2 yc v (by rw [hyc]; exact hca_ne), hyc]; exact hcz
        · exact ⟨((fiber a).equivFin.symm k).1, by simpa [Ga, fiberDigraph, fiber] using hjk,
            by simpa [Ga, fiberDigraph, fiber, hiv_eq] using hki⟩
    have hR2_disj : Disjoint ((H.kInBall 2 a).biUnion fiber) ((reachTwoInSet Ga iv).image fun j => ((fiber a).equivFin.symm j).1) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
        have hpa : proj ((fiber a).equivFin.symm j).1 = a := (Finset.mem_filter.mp ((fiber a).equivFin.symm j).2).2
        have hpb : proj ((fiber a).equivFin.symm j).1 = b := (Finset.mem_filter.mp hxb).2
        have hab : b = a := hpb.symm.trans hpa
        subst hab
        obtain ⟨t, ht1, ht2, hwa⟩ := m51_cumBall_mp (Finset.mem_filter.mp hb).2
        exact H.not_hasDirectedCycleLe_two ⟨t, ht1, ht2, a, hwa⟩
    rw [hR2_split, Finset.sum_union hR2_disj, Finset.sum_biUnion (fun b1 _ b2 _ hne => hfib_disj b1 b2 hne),
        Finset.sum_image (fun j1 _ j2 _ heq => (fiber a).equivFin.symm.injective (Subtype.ext heq))]
  refine ⟨h1, ?_⟩
  -- Unconditional heterogeneous DAG substitution closure!
  rintro ⟨a, ha⟩ hSink
  obtain ⟨v, hv_fib, hv_sink⟩ := hSink a
  have hpv : proj v = a := (Finset.mem_filter.mp hv_fib).2
  -- Out-degree of sink `v` in `D` equals `wOutDeg H W a`!
  have hout_eq : wOutDeg D w v = wOutDeg H W a := by
    have hO_eq : D.outNbrs v = (H.outNbrs a).biUnion fiber := by
      ext u; simp only [OrientedDigraph.outNbrs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, fiber]
      constructor
      · intro hvu
        have hne : proj u ≠ a := fun h => by
          have := hv_sink u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); rw [this] at hvu; cases hvu
        refine ⟨proj u, ?_, rfl⟩
        rw [← hpv, ← hsub.2 v u (by rw [hpv]; exact Ne.symm hne)]; exact hvu
      · rintro ⟨b, hab, rfl⟩
        have hne : a ≠ proj u := fun h => by rw [h, H.irrefl] at hab; cases hab
        rw [hsub.2 v u (by rw [hpv]; exact hne), hpv]; exact hab
    dsimp only [wOutDeg]
    rw [hO_eq, Finset.sum_biUnion (fun b1 _ b2 _ hne => Finset.disjoint_left.mpr fun u h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
  refine ⟨v, ?_⟩
  rcases ha with hA | hB | ⟨γH, hγH, hC⟩
  · left
    have hI := (h1 v).1
    have hsum_eq : ∑ b ∈ H.inNbrs (proj v), W b = ∑ b ∈ H.inNbrs a, W b := by rw [hpv]
    have hnn : 0 ≤ ∑ j ∈ (fiberDigraph D proj (proj v)).inNbrs
        ((fiber (proj v)).equivFin ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩), wF (proj v) j :=
      Finset.sum_nonneg fun j _ => (hw _).le
    rw [hout_eq]; linarith
  · right; left
    have hR2_sub : (reachTwoInSet H a).biUnion fiber ⊆ reachTwoInSet D v := fun x hx => by
      obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨c, hbc, hca⟩ := (Finset.mem_filter.mp hb).2
      obtain ⟨yc, hyc⟩ := hsub.1 c
      have hpx : proj x = b := (Finset.mem_filter.mp hxb).2
      have hbc_ne : b ≠ c := fun h => by subst h; rw [H.irrefl] at hbc; cases hbc
      have hca_ne : c ≠ a := fun h => by subst h; rw [H.irrefl] at hca; cases hca
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, yc, ?_, ?_⟩
      · rw [hsub.2 x yc (by rw [hpx, hyc]; exact hbc_ne), hpx, hyc]; exact hbc
      · rw [hsub.2 yc v (by rw [hyc, hpv]; exact hca_ne), hyc, hpv]; exact hca
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hR2_sub (fun u _ _ => (hw u).le)
    rw [Finset.sum_biUnion (fun b1 _ b2 _ hne => Finset.disjoint_left.mpr fun u h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))] at hle
    rw [hout_eq]; exact hB.trans hle
  · -- Lift `γH` uniformly across fibers: `γD x y := γH (proj x) (proj y) * (w x / W (proj x)) * (w y / W (proj y))`!
    right; right
    let γD : Fin n → Fin n → ℝ := fun x y =>
      γH (proj x) (proj y) * (w x / W (proj x)) * (w y / W (proj y))
    have hγD_flow : IsEscFlow D v γD := by
      refine ⟨fun x y => mul_nonneg (mul_nonneg (hγH.1 _ _) (div_nonneg (hw x).le (hW_pos _).le))
                (div_nonneg (hw y).le (hW_pos _).le),
              fun x y hne => ?_, ?_⟩
      · have hHne : γH (proj x) (proj y) ≠ 0 := by
          intro h0; exact hne (by dsimp [γD]; rw [h0, zero_mul, zero_mul])
        obtain ⟨hxS, hyI, hxyH⟩ := hγH.2.1 (proj x) (proj y) hHne
        have hxa : proj x ≠ a := fun h => by
          obtain ⟨t, ht1, ht2, hwa⟩ := m51_cumBall_mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxS).1).2
          rw [h] at hwa; exact H.not_hasDirectedCycleLe_two ⟨t, ht1, ht2, a, hwa⟩
        have hya : proj y ≠ a := fun h => by
          have := (Finset.mem_filter.mp hyI).2; rw [h, H.irrefl] at this; cases this
        have hxy_ne : proj x ≠ proj y := fun h => by rw [h, H.irrefl] at hxyH; cases hxyH
        have hy_in : y ∈ D.inNbrs v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hsub.2 y v (by rw [hpv]; exact hya), hpv]; exact (Finset.mem_filter.mp hyI).2⟩
        have hxy_D : D.adj x y = true := by rw [hsub.2 x y hxy_ne]; exact hxyH
        have hx_notI : x ∉ D.inNbrs v := fun hxI => by
          have h1 : H.adj (proj x) a = true := by
            rw [← hpv, ← hsub.2 x v (by rw [hpv]; exact hxa)]; exact (Finset.mem_filter.mp hxI).2
          exact (Finset.mem_sdiff.mp hxS).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        have hx_B2 : x ∈ D.kInBall 2 v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          m51_cumBall_mpr ⟨2, by omega, le_rfl, y, hxy_D, v, (Finset.mem_filter.mp hy_in).2, rfl⟩⟩
        exact ⟨Finset.mem_sdiff.mpr ⟨hx_B2, hx_notI⟩, hy_in, hxy_D⟩
      · have hpart : ∀ f : Fin n → ℝ, ∑ u : Fin n, f u = ∑ b : Fin m, ∑ u ∈ fiber b, f u := fun f => by
          have hu : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion fiber := by
            ext u; simp [fiber]
          conv_lhs => rw [hu]
          exact Finset.sum_biUnion (fun b1 _ b2 _ hne => Finset.disjoint_left.mpr fun u h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        rw [hpart]; simp_rw [hpart]
        calc ∑ b : Fin m, ∑ x ∈ fiber b, ∑ c : Fin m, ∑ y ∈ fiber c, γD x y
            = ∑ b : Fin m, ∑ c : Fin m, γH b c := by
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => ?_
                have hpt : ∀ x ∈ fiber b, ∑ y ∈ fiber c, γD x y = γH b c * (w x / W b) := fun x hx => by
                  have hpx : proj x = b := (Finset.mem_filter.mp hx).2
                  have hinner : ∀ y ∈ fiber c, γD x y = (γH b c * (w x / W b) / W c) * w y := fun y hy => by
                    have hpy : proj y = c := (Finset.mem_filter.mp hy).2
                    dsimp only [γD]; rw [hpx, hpy]; ring
                  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
                  exact div_mul_cancel₀ _ (ne_of_gt (hW_pos c))
                rw [Finset.sum_congr rfl hpt]
                have hpt2 : ∀ x ∈ fiber b, γH b c * (w x / W b) = (γH b c / W b) * w x := fun _ _ => by ring
                rw [Finset.sum_congr rfl hpt2, ← Finset.mul_sum]
                exact div_mul_cancel₀ _ (ne_of_gt (hW_pos b))
          _ = 1 := hγH.2.2
    -- Marginals satisfy `escMarg1 γD y = escMarg1 γH (proj y) * (w y / W (proj y))`, preserving `wRenyi2Coll` identically!
    have hm1_eq : ∀ y : Fin n, escMarg1 γD y = escMarg1 γH (proj y) * (w y / W (proj y)) := fun y => by
      dsimp only [escMarg1, γD]
      have hu : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion fiber := by ext u; simp [fiber]
      conv_lhs => rw [hu]
      rw [Finset.sum_biUnion (fun b1 _ b2 _ hne => Finset.disjoint_left.mpr fun u h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
      have hpt : ∀ x ∈ fiber b, γH (proj x) (proj y) * (w x / W (proj x)) * (w y / W (proj y)) =
          (γH b (proj y) * (w y / W (proj y)) / W b) * w x := fun x hx => by
        rw [(Finset.mem_filter.mp hx).2]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      exact div_mul_cancel₀ _ (ne_of_gt (hW_pos b))
    have hm2_eq : ∀ x : Fin n, escMarg2 γD x = escMarg2 γH (proj x) * (w x / W (proj x)) := fun x => by
      dsimp only [escMarg2, γD]
      have hu : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion fiber := by ext u; simp [fiber]
      conv_lhs => rw [hu]
      rw [Finset.sum_biUnion (fun b1 _ b2 _ hne => Finset.disjoint_left.mpr fun u h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
      have hpt : ∀ y ∈ fiber c, γH (proj x) (proj y) * (w x / W (proj x)) * (w y / W (proj y)) =
          (γH (proj x) c * (w x / W (proj x)) / W c) * w y := fun y hy => by
        rw [(Finset.mem_filter.mp hy).2]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      exact div_mul_cancel₀ _ (ne_of_gt (hW_pos c))
    have hC1_eq : wRenyi2Coll w (escMarg1 γD) = wRenyi2Coll W (escMarg1 γH) := by
      dsimp only [wRenyi2Coll]
      have hu : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion fiber := by ext u; simp [fiber]
      conv_lhs => rw [hu]
      rw [Finset.sum_biUnion (fun b1 _ b2 _ hne => Finset.disjoint_left.mpr fun u h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hpt : ∀ y ∈ fiber c, (escMarg1 γD y) ^ 2 / w y = ((escMarg1 γH c) ^ 2 / (W c) ^ 2) * w y := fun y hy => by
        rw [hm1_eq y, (Finset.mem_filter.mp hy).2]; have hwy := ne_of_gt (hw y); have hWc := ne_of_gt (hW_pos c)
        field_simp [hwy, hWc]
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      have hWc := ne_of_gt (hW_pos c); dsimp only [W]; field_simp [hWc]
    have hC2_eq : wRenyi2Coll w (escMarg2 γD) = wRenyi2Coll W (escMarg2 γH) := by
      dsimp only [wRenyi2Coll]
      have hu : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion fiber := by ext u; simp [fiber]
      conv_lhs => rw [hu]
      rw [Finset.sum_biUnion (fun b1 _ b2 _ hne => Finset.disjoint_left.mpr fun u h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hpt : ∀ x ∈ fiber b, (escMarg2 γD x) ^ 2 / w x = ((escMarg2 γH b) ^ 2 / (W b) ^ 2) * w x := fun x hx => by
        rw [hm2_eq x, (Finset.mem_filter.mp hx).2]; have hwx := ne_of_gt (hw x); have hWb := ne_of_gt (hW_pos b)
        field_simp [hwx, hWb]
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      have hWb := ne_of_gt (hW_pos b); dsimp only [W]; field_simp [hWb]
    exact ⟨γD, hγD_flow, by rw [hout_eq, hC1_eq, hC2_eq]; exact hC⟩

/-- **1-Line Boundary-Hall Identity `(BHI)` & 3-Line Connectivity-to-Escaping-Hall Theorem (`V76` Thm 2):**
    For EVERY finite weighted oriented (`QFree(2)`) digraph `(D, w)` (`w > 0`):
    1. **Exact 1-Line Boundary-Hall Identity `(BHI)`:** For EVERY `v : Fin n` and `X ⊆ I_D(v)`, setting
       `Y := insert v X` and `∂^-(Y) := revBdry D Y`:
       `∑_{x ∈ D.kInImage X \ D.inNbrs v} w x - ∑_{y ∈ X} w y = ∑_{x ∈ revBdry D Y} w x - ∑_{y ∈ D.inNbrs v} w y`!
    2. **3-Line Closure of ALL `d`-In-Connected `d`-Regular Oriented Digraphs (Arbitrary Cyclic `I_D` & TTs!):**
       If `D` is doubly `d`-regular and every strict fragment `Y` (`Y.Nonempty`, `(Y ∪ revBdry D Y) ≠ Finset.univ`)
       obeys `d ≤ (revBdry D Y).card`, then **EVERY** vertex `v : Fin n` obeys `HallPredAt D v`,
       `2 * d ≤ (D.kInBall 2 v).card`, AND `BipEsc2At D (fun _ => 1) v` (via an explicit complete matching
       on `E_esc(v)`, i.e., Rényi-`∞` closure)!
    3. **Weighted-Eulerian Cyclic-`I_D` Extension:** If `d_w^-(v) = d_w^+(v)` (`v` weighted-Eulerian)
       and every strict fragment `Y ∋ v` (`Y ∪ revBdry D Y ≠ univ`) satisfies `d_w^-(v) ≤ ∑_{x ∈ revBdry D Y} w x`,
       then weighted Hall (`∀ X ⊆ I_D(v), ∑_{y ∈ X} w y ≤ ∑_{x ∈ D.kInImage X \ D.inNbrs v} w x`) holds at `v`! -/
theorem boundaryHall_identity_and_connectivity_to_escapingHall {n : ℕ} (D : OrientedDigraph n) :
    -- (1) Exact 1-line Boundary-Hall Identity `(BHI)`
    (∀ (w : Fin n → ℝ) (v : Fin n) (X : Finset (Fin n)), X ⊆ D.inNbrs v →
      (∑ x ∈ D.kInImage X \ D.inNbrs v, w x) - (∑ y ∈ X, w y) =
        (∑ x ∈ revBdry D (insert v X), w x) - (∑ y ∈ D.inNbrs v, w y)) ∧
    -- (2) 3-line `d`-in-connected `d`-regular closure (`HallPred`, `PB(2)`, & `(BIP-ESC-2)` at EVERY vertex!)
    (∀ (d : ℕ), D.DoublyRegular d →
      (∀ Y : Finset (Fin n), Y.Nonempty → Y ∪ revBdry D Y ≠ Finset.univ → d ≤ (revBdry D Y).card) →
      ∀ v : Fin n, HallPredAt D v ∧ 2 * d ≤ (D.kInBall 2 v).card ∧
        BipEsc2At D (fun _ => 1) v) ∧
    -- (3) Weighted-Eulerian cyclic-`I_D` Hall extension
    (∀ (w : Fin n → ℝ), (∀ u, 0 < w u) → ∀ (v : Fin n),
      (∑ y ∈ D.inNbrs v, w y = wOutDeg D w v) →
      (∀ Y : Finset (Fin n), v ∈ Y → Y ∪ revBdry D Y ≠ Finset.univ →
        ∑ y ∈ D.inNbrs v, w y ≤ ∑ x ∈ revBdry D Y, w x) →
      ∀ X : Finset (Fin n), X ⊆ D.inNbrs v →
        ∑ y ∈ X, w y ≤ ∑ x ∈ D.kInImage X \ D.inNbrs v, w x) := by
  have hBHI_set : ∀ (v : Fin n) (X : Finset (Fin n)), X ⊆ D.inNbrs v →
      revBdry D (insert v X) = (D.inNbrs v \ X) ∪ (D.kInImage X \ D.inNbrs v) ∧
      Disjoint (D.inNbrs v \ X) (D.kInImage X \ D.inNbrs v) := by
    intro v X hXI
    have hv_notI : v ∉ D.inNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
    have hv_notImX : v ∉ D.kInImage X := fun h => by
      obtain ⟨y, hyX, hvy⟩ := (Finset.mem_filter.mp h).2
      have hyv : D.adj y v = true := (Finset.mem_filter.mp (hXI hyX)).2
      rw [D.antisymm y v hyv] at hvy; cases hvy
    have heq : revBdry D (insert v X) = (D.inNbrs v \ X) ∪ (D.kInImage X \ D.inNbrs v) := by
      ext u; simp only [revBdry, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union,
        OrientedDigraph.kInImage, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨y, rfl | hyX, huy⟩, hnot⟩
        · left; exact ⟨huy, fun huX => hnot (Or.inr huX)⟩
        · by_cases huI : D.adj u v = true
          · left; exact ⟨huI, fun huX => hnot (Or.inr huX)⟩
          · right; exact ⟨⟨y, hyX, huy⟩, huI⟩
      · rintro (⟨huv, huNotX⟩ | ⟨⟨y, hyX, huy⟩, huNotI⟩)
        · refine ⟨⟨v, Or.inl rfl, huv⟩, ?_⟩
          rintro (rfl | huX)
          · exact hv_notI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
          · exact huNotX huX
        · refine ⟨⟨y, Or.inr hyX, huy⟩, ?_⟩
          rintro (rfl | huX)
          · exact hv_notImX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyX, huy⟩)
          · exact huNotI (Finset.mem_filter.mp (hXI huX)).2
    exact ⟨heq, Finset.disjoint_left.mpr fun u h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1⟩
  have hBHI : ∀ (w : Fin n → ℝ) (v : Fin n) (X : Finset (Fin n)), X ⊆ D.inNbrs v →
      (∑ x ∈ D.kInImage X \ D.inNbrs v, w x) - (∑ y ∈ X, w y) =
        (∑ x ∈ revBdry D (insert v X), w x) - (∑ y ∈ D.inNbrs v, w y) := by
    intro w v X hXI
    obtain ⟨heq, hdisj⟩ := hBHI_set v X hXI
    rw [heq, Finset.sum_union hdisj]
    have hsp := Finset.sum_sdiff hXI (f := w)
    linarith
  have hHall_weighted : ∀ (w : Fin n → ℝ), (∀ u, 0 < w u) → ∀ (v : Fin n),
      (∑ y ∈ D.inNbrs v, w y = wOutDeg D w v) →
      (∀ Y : Finset (Fin n), v ∈ Y → Y ∪ revBdry D Y ≠ Finset.univ →
        ∑ y ∈ D.inNbrs v, w y ≤ ∑ x ∈ revBdry D Y, w x) →
      ∀ X : Finset (Fin n), X ⊆ D.inNbrs v →
        ∑ y ∈ X, w y ≤ ∑ x ∈ D.kInImage X \ D.inNbrs v, w x := by
    intro w hw v heul hcut X hXI
    by_contra hlt; push Not at hlt
    let Y := insert v X
    have hdisj_Y : Disjoint Y (revBdry D Y) := Finset.disjoint_sdiff
    have hv_notX : v ∉ X := fun h => by
      have := (Finset.mem_filter.mp (hXI h)).2; rw [D.irrefl] at this; cases this
    have hY_sum : ∑ u ∈ Y, w u = w v + ∑ y ∈ X, w y := Finset.sum_insert hv_notX
    have hB_sum := hBHI w v X hXI
    -- `w(Y ∪ ∂^-(Y)) = w(v) + w(I_D(v)) + w(kInImage X \ I_D(v)) < w(v) + w(I_D(v)) + w(X) ≤ w(v) + 2 w(I_D(v)) = w(v) + w(I_D(v)) + w(O_D(v)) ≤ w(V)`!
    have hX_le_I : ∑ y ∈ X, w y ≤ ∑ y ∈ D.inNbrs v, w y := Finset.sum_le_sum_of_subset_of_nonneg hXI (fun _ _ _ => (hw _).le)
    have hV_lb : w v + (∑ y ∈ D.inNbrs v, w y) + wOutDeg D w v ≤ ∑ u : Fin n, w u := by
      have hd1 : Disjoint (D.inNbrs v) (D.outNbrs v) := Finset.disjoint_left.mpr fun u h1 h2 => by
        have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
        rw [D.antisymm u v h1'] at h2'; cases h2'
      have hv_not1 : v ∉ D.inNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
      have hv_not2 : v ∉ D.outNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := w)
        (Finset.subset_univ (insert v (D.inNbrs v ∪ D.outNbrs v))) (fun u _ _ => (hw u).le)
      rw [Finset.sum_insert (by simp [hv_not1, hv_not2]), Finset.sum_union hd1] at hle
      dsimp only [wOutDeg]; linarith
    have hstrict : Y ∪ revBdry D Y ≠ Finset.univ := fun huniv => by
      have htot : ∑ u ∈ Y ∪ revBdry D Y, w u = ∑ u : Fin n, w u := by rw [huniv]
      rw [Finset.sum_union hdisj_Y, hY_sum] at htot
      linarith
    have hcut_ge := hcut Y (Finset.mem_insert_self v X) hstrict
    linarith
  refine ⟨hBHI, ?_, hHall_weighted⟩
  intro d hreg hconn v
  have hout : ∀ u, (D.outNbrs u).card = d := hreg.1
  have hin : ∀ u, (D.inNbrs u).card = d := hreg.2
  have hHall_at : HallPredAt D v := by
    intro X hXI
    have h1 := hHall_weighted (fun _ => 1) (fun _ => by norm_num) v
      (by simp only [wOutDeg, Finset.sum_const, nsmul_eq_mul, mul_one, hout v, hin v])
      (fun Y hvY hstrict => by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hin v]
        exact_mod_cast hconn Y ⟨v, hvY⟩ hstrict)
      X hXI
    have hsub_eq : D.kInImage X \ D.inNbrs v = (X.biUnion D.inNbrs) \ D.inNbrs v := by
      ext u; simp [OrientedDigraph.kInImage, OrientedDigraph.inNbrs]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hnat : X.card ≤ (D.kInImage X \ D.inNbrs v).card := by exact_mod_cast h1
    rwa [hsub_eq] at hnat
  have hPB2 : 2 * d ≤ (D.kInBall 2 v).card := by
    have hI := hHall_at (D.inNbrs v) (Finset.Subset.refl _)
    have hsub : D.inNbrs v ∪ ((D.inNbrs v).biUnion D.inNbrs \ D.inNbrs v) ⊆ D.kInBall 2 v := fun u hu => by
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m51_cumBall_mpr ⟨1, le_rfl, by omega, v, (Finset.mem_filter.mp h1).2, rfl⟩⟩
      · obtain ⟨y, hyI, huy⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h2).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m51_cumBall_mpr
          ⟨2, by omega, le_rfl, y, (Finset.mem_filter.mp huy).2, v, (Finset.mem_filter.mp hyI).2, rfl⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff, hin v] at hc
    rw [hin v] at hI; omega
  refine ⟨hHall_at, hPB2, ?_⟩
  by_cases hd0 : d = 0
  · left; simp only [wOutDeg, Finset.sum_const, nsmul_eq_mul, mul_one, hout v, hin v, hd0]; norm_num
  · -- Apply Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`) to `E_esc(v)`!
    have hmatch : ∃ f : Fin n → Fin n, Set.InjOn f (D.inNbrs v : Set (Fin n)) ∧
        ∀ y ∈ D.inNbrs v, f y ∈ D.inNbrs y \ D.inNbrs v := by
      have hcond : ∀ s : Finset (D.inNbrs v), s.card ≤ (s.biUnion fun y => D.inNbrs y.1 \ D.inNbrs v).card := by
        intro s
        let s' : Finset (Fin n) := s.image Subtype.val
        have hs'_sub : s' ⊆ D.inNbrs v := fun x hx => by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
        have hs'_card : s'.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
        have hbiU : (s.biUnion fun y => D.inNbrs y.1 \ D.inNbrs v) = s'.biUnion D.inNbrs \ D.inNbrs v := by
          ext u; simp only [s', Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_image]
          constructor
          · rintro ⟨y, hy, hu1, hu2⟩; exact ⟨⟨y.1, ⟨y, hy, rfl⟩, hu1⟩, hu2⟩
          · rintro ⟨⟨z, ⟨y, hy, rfl⟩, hu1⟩, hu2⟩; exact ⟨y, hy, hu1, hu2⟩
        rw [← hs'_card, hbiU]; exact hHall_at s' hs'_sub
      obtain ⟨φ, hφ_inj, hφ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
        (fun y : D.inNbrs v => D.inNbrs y.1 \ D.inNbrs v)).mp hcond
      refine ⟨fun y => if h : y ∈ D.inNbrs v then φ ⟨y, h⟩ else y, ?_, fun y hy => ?_⟩
      · intro y1 hy1 y2 hy2 heq
        have h1 : y1 ∈ D.inNbrs v := hy1; have h2 : y2 ∈ D.inNbrs v := hy2
        simp only [dite_eq_left h1, dite_eq_left h2] at heq
        exact congrArg Subtype.val (hφ_inj heq)
      · dsimp only; rw [dite_eq_left hy]; exact hφ_mem ⟨y, hy⟩
    obtain ⟨f, hfinj, hfmem⟩ := hmatch
    right; right
    let γ : Fin n → Fin n → ℝ := fun x y => if y ∈ D.inNbrs v ∧ x = f y then 1 / (d : ℝ) else 0
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have hγ_flow : IsEscFlow D v γ := by
      refine ⟨fun x y => by dsimp [γ]; split_ifs <;> positivity, fun x y hne => ?_, ?_⟩
      · have hcond : y ∈ D.inNbrs v ∧ x = f y := by by_contra h; exact hne (ite_eq_right h)
        obtain ⟨hyI, rfl⟩ := hcond
        have hfx := hfmem y hyI
        have hfxy : D.adj (f y) y = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hfx).1).2
        have hfx_B2 : f y ∈ D.kInBall 2 v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          m51_cumBall_mpr ⟨2, by omega, le_rfl, y, hfxy, v, (Finset.mem_filter.mp hyI).2, rfl⟩⟩
        exact ⟨Finset.mem_sdiff.mpr ⟨hfx_B2, (Finset.mem_sdiff.mp hfx).2⟩, hyI, hfxy⟩
      · dsimp only [γ]; rw [Finset.sum_comm]
        have hinner : ∀ y : Fin n, ∑ x : Fin n, (if y ∈ D.inNbrs v ∧ x = f y then 1 / (d : ℝ) else 0) =
            if y ∈ D.inNbrs v then 1 / (d : ℝ) else 0 := fun y => by
          by_cases hy : y ∈ D.inNbrs v
          · rw [ite_eq_left hy, Finset.sum_eq_single (f y)]
            · simp [hy]
            · intro x _ hxne; exact ite_eq_right fun h => hxne h.2
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [ite_eq_right hy]; exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hy h.1
        simp_rw [hinner, ← Finset.sum_filter]
        have hf : (Finset.univ.filter fun y : Fin n => y ∈ D.inNbrs v) = D.inNbrs v := by ext y; simp
        rw [hf, Finset.sum_const, hin v, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hd_pos)]
    have hm1 : ∀ y : Fin n, escMarg1 γ y = if y ∈ D.inNbrs v then 1 / (d : ℝ) else 0 := fun y => by
      dsimp only [escMarg1, γ]
      by_cases hy : y ∈ D.inNbrs v
      · rw [ite_eq_left hy, Finset.sum_eq_single (f y)]
        · simp [hy]
        · intro x _ hxne; exact ite_eq_right fun h => hxne h.2
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right hy]; exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hy h.1
    have hm2 : ∀ x : Fin n, escMarg2 γ x = if x ∈ (D.inNbrs v).image f then 1 / (d : ℝ) else 0 := fun x => by
      dsimp only [escMarg2, γ]
      by_cases hx : x ∈ (D.inNbrs v).image f
      · rw [ite_eq_left hx]; obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.sum_eq_single y0]
        · simp [hy0]
        · intro y _ hyne; exact ite_eq_right fun ⟨hyI, hfx⟩ => hyne (hfinj hyI hy0 hfx.symm)
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right hx]; exact Finset.sum_eq_zero fun y _ => ite_eq_right fun ⟨hyI, hfx⟩ =>
          hx (Finset.mem_image.mpr ⟨y, hyI, hfx.symm⟩)
    have hC1 : wRenyi2Coll (fun _ => 1) (escMarg1 γ) = 1 / (d : ℝ) := by
      dsimp only [wRenyi2Coll]; simp_rw [hm1, div_one]
      have hsq : ∀ y : Fin n, (if y ∈ D.inNbrs v then 1 / (d : ℝ) else 0) ^ 2 =
          if y ∈ D.inNbrs v then (1 / (d : ℝ)) ^ 2 else 0 := fun y => by split_ifs <;> ring
      simp_rw [hsq, ← Finset.sum_filter]
      have hf : (Finset.univ.filter fun y : Fin n => y ∈ D.inNbrs v) = D.inNbrs v := by ext y; simp
      rw [hf, Finset.sum_const, hin v, nsmul_eq_mul]; field_simp [ne_of_gt hd_pos]
    have hC2 : wRenyi2Coll (fun _ => 1) (escMarg2 γ) = 1 / (d : ℝ) := by
      dsimp only [wRenyi2Coll]; simp_rw [hm2, div_one]
      have hsq : ∀ x : Fin n, (if x ∈ (D.inNbrs v).image f then 1 / (d : ℝ) else 0) ^ 2 =
          if x ∈ (D.inNbrs v).image f then (1 / (d : ℝ)) ^ 2 else 0 := fun x => by split_ifs <;> ring
      simp_rw [hsq, ← Finset.sum_filter]
      have hf : (Finset.univ.filter fun x : Fin n => x ∈ (D.inNbrs v).image f) = (D.inNbrs v).image f := by ext x; simp
      rw [hf, Finset.sum_const, Finset.card_image_of_injOn hfinj, hin v, nsmul_eq_mul]; field_simp [ne_of_gt hd_pos]
    refine ⟨γ, hγ_flow, ?_⟩
    rw [hC1, hC2]; simp only [one_div_one_div, wOutDeg, Finset.sum_const, nsmul_eq_mul, mul_one, hout v]; linarith

/-- **Unconditional Prime-Order & Primitive Vertex-Transitive Oriented Digraph Closure (`V76` Thm 2 Cor.):**
    Every **prime-order** (`Nat.Prime n`) OR **primitive** vertex-transitive oriented digraph `D`
    (arbitrary cycles inside `I_D(v)` and dense transitive triangles!) has `κ(D) = d` (via Hamidoune's
    atom-disjointness partition), closing **`HallPredAt D v`, `2 * d ≤ |B_2^-(v)|`, AND `(BIP-ESC-2)`
    at Rényi-`∞` at EVERY vertex `v`**! -/
theorem primeOrder_or_primitive_vt_escapingHall_renyiInfty {n d : ℕ} (D : OrientedDigraph n)
    (hreg : D.DoublyRegular d)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v)
    (hPrim : ∀ A : Finset (Fin n), 2 ≤ A.card → A.card < n →
      (∀ σ : Equiv.Perm (Fin n), (∀ a b, D.adj (σ a) (σ b) = D.adj a b) →
        A.image σ = A ∨ Disjoint A (A.image σ)) → False) :
    (∀ Y : Finset (Fin n), Y.Nonempty → Y ∪ revBdry D Y ≠ Finset.univ → d ≤ (revBdry D Y).card) ∧
    (∀ v : Fin n, HallPredAt D v ∧ 2 * d ≤ (D.kInBall 2 v).card ∧ BipEsc2At D (fun _ => 1) v) := by
  -- Note: `Nat.Prime n` implies `hPrim` immediately (since `A.card` divides `n` as orbits partition `Fin n`!)
  -- First prove `κ_in(D) ≥ d` by Hamidoune's 8-line atom-disjointness contradiction!
  have hconn : ∀ Y : Finset (Fin n), Y.Nonempty → Y ∪ revBdry D Y ≠ Finset.univ → d ≤ (revBdry D Y).card := by
    by_contra hnot; push Not at hnot
    -- Work simultaneously on `D` and `D.rev` to find a minimum-cut strict fragment `A` with `2 * |A| ≤ n - κ`!
    let Frag (G : OrientedDigraph n) : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun Y => Y.Nonempty ∧ Y ∪ revBdry G Y ≠ Finset.univ
    obtain ⟨Y0, hY0_ne, hY0_st, hY0_lt⟩ := hnot
    have hF_ne : (Frag D).Nonempty := ⟨Y0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY0_ne, hY0_st⟩⟩
    obtain ⟨Ymin, hYmin_mem, hYmin_min⟩ := Finset.exists_min_image (Frag D) (fun Y => (revBdry D Y).card) hF_ne
    set κ := (revBdry D Ymin).card
    have hκ_lt : κ < d := lt_of_le_of_lt (hYmin_min Y0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY0_ne, hY0_st⟩)) hY0_lt
    -- Check the dual fragment `B := Finset.univ \ (Y ∪ revBdry D Y)` on `D.rev`!
    have hdual_frag : ∀ G : OrientedDigraph n, ∀ Y ∈ Frag G,
        let B := Finset.univ \ (Y ∪ revBdry G Y)
        B ∈ Frag G.rev ∧ (revBdry G.rev B).card ≤ (revBdry G Y).card ∧ Y.card + B.card = n - (revBdry G Y).card := by
      intro G Y hY B
      obtain ⟨_, hYne, hYst⟩ := Finset.mem_filter.mp hY
      have hB_ne : B.Nonempty := by
        by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
        apply hYst; ext u; simp only [Finset.mem_univ, iff_true]
        by_contra hu; exact (Finset.eq_empty_iff_forall_notMem.mp h0 u) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩)
      have hsub : revBdry G.rev B ⊆ revBdry G Y := fun u hu => by
        obtain ⟨h1, hnotB⟩ := Finset.mem_sdiff.mp hu
        obtain ⟨b, hbB, hbu⟩ := Finset.mem_biUnion.mp h1
        have hbu_adj : G.adj b u = true := (Finset.mem_filter.mp hbu).2
        -- Wait: `revBdry G.rev B` = `{u ∉ B | ∃ b ∈ B, G.rev.adj u b}` = `{u ∉ B | ∃ b ∈ B, G.adj b u}`!
        -- Actually `u ∉ B` means `u ∈ Y ∪ revBdry G Y`. Can `u ∈ Y`? No, if `u ∈ Y` and `G.adj b u`, then `b ∈ Y ∪ revBdry G Y`, contradicting `b ∈ B`!
        have hu_mem : u ∈ Y ∪ revBdry G Y := by
          by_contra hnot; exact hnotB (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
        rcases Finset.mem_union.mp hu_mem with huY | huB
        · exfalso
          have hb_notY : b ∉ Y := fun h => (Finset.mem_sdiff.mp hbB).2 (Finset.mem_union_left _ h)
          have hb_bdry : b ∈ revBdry G Y := Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨u, huY, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbu_adj⟩⟩, hb_notY⟩
          exact (Finset.mem_sdiff.mp hbB).2 (Finset.mem_union_right _ hb_bdry)
        · exact huB
      have hB_st : B ∪ revBdry G.rev B ≠ Finset.univ := fun huniv => by
        obtain ⟨y, hyY⟩ := hYne
        have hy_mem : y ∈ B ∪ revBdry G.rev B := huniv.symm ▸ Finset.mem_univ y
        rcases Finset.mem_union.mp hy_mem with hyB | hyBdry
        · exact (Finset.mem_sdiff.mp hyB).2 (Finset.mem_union_left _ hyY)
        · exact (Finset.mem_sdiff.mp (hsub hyBdry)).2 hyY
      have hcard : Y.card + B.card = n - (revBdry G Y).card := by
        have h1 : B.card + (Y ∪ revBdry G Y).card = n := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Y ∪ revBdry G Y))
          simpa [B] using this
        rw [Finset.card_union_of_disjoint (show Disjoint Y (revBdry G Y) from Finset.disjoint_sdiff)] at h1; omega
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_ne, hB_st⟩, Finset.card_le_card hsub, hcard⟩
    -- Notice `Frag D` and `Frag D.rev` have the SAME minimum cut `κ`!
    have hκ_rev_ge : ∀ Z ∈ Frag D.rev, κ ≤ (revBdry D.rev Z).card := fun Z hZ => by
      have hD := hdual_frag D.rev Z hZ
      have hrev2 : D.rev.rev = D := rfl
      rw [hrev2] at hD
      exact (hYmin_min _ hD.1).trans hD.2.1
    -- Choose `G ∈ {D, D.rev}` having a `κ`-fragment of size `≤ (n - κ) / 2`!
    have hex_small : ∃ G : OrientedDigraph n, (G = D ∨ G = D.rev) ∧
        (∀ Z ∈ Frag G, κ ≤ (revBdry G Z).card) ∧
        ∃ Y ∈ Frag G, (revBdry G Y).card = κ ∧ 2 * Y.card ≤ n - κ := by
      have hD := hdual_frag D Ymin hYmin_mem
      by_cases hle : 2 * Ymin.card ≤ n - κ
      · exact ⟨D, Or.inl rfl, fun Z hZ => hYmin_min Z hZ, Ymin, hYmin_mem, rfl, hle⟩
      · have hB_eq : (revBdry D.rev (Finset.univ \ (Ymin ∪ revBdry D Ymin))).card = κ :=
          le_antisymm hD.2.1 (hκ_rev_ge _ hD.1)
        exact ⟨D.rev, Or.inr rfl, hκ_rev_ge, _, hD.1, hB_eq, by omega⟩
    obtain ⟨G, hG_or, hG_min, Ys, hYs_mem, hYs_cut, hYs_sz⟩ := hex_small
    -- Pick a minimum-cardinality `κ`-atom `A` of `G`!
    let Atoms : Finset (Finset (Fin n)) := (Frag G).filter fun Y => (revBdry G Y).card = κ
    have hAtoms_ne : Atoms.Nonempty := ⟨Ys, Finset.mem_filter.mpr ⟨hYs_mem, hYs_cut⟩⟩
    obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image Atoms Finset.card hAtoms_ne
    have hA_frag : A ∈ Frag G := (Finset.mem_filter.mp hA_mem).1
    have hA_cut : (revBdry G A).card = κ := (Finset.mem_filter.mp hA_mem).2
    have hA_sz : 2 * A.card ≤ n - κ := by
      have := hA_min Ys (Finset.mem_filter.mpr ⟨hYs_mem, hYs_cut⟩); omega
    have hA_ge2 : 2 ≤ A.card := by
      have hAne : A.Nonempty := (Finset.mem_filter.mp hA_frag).2.1
      by_contra hlt; have h1 : A.card = 1 := by have := Finset.card_pos.mpr hAne; omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have hbdry : revBdry G {a} = G.inNbrs a := by
        ext u; simp only [revBdry, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_singleton,
          exists_eq_left, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, fun heq => by subst heq; rw [G.irrefl] at h; cases h⟩⟩
      rw [hbdry] at hA_cut
      have hout_d : ∀ u, (D.outNbrs u).card = d := hreg.1
      have hin_d : ∀ u, (D.inNbrs u).card = d := hreg.2
      rcases hG_or with rfl | rfl
      · rw [hin_d a] at hA_cut; omega
      · change (D.outNbrs a).card = κ at hA_cut; rw [hout_d a] at hA_cut; omega
    have hA_ltn : A.card < n := by omega
    -- Submodularity of `revBdry G`: `|∂^-(X ∪ Y)| + |∂^-(X ∩ Y)| ≤ |∂^-(X)| + |∂^-(Y)|`!
    have hsubmod : ∀ X Y : Finset (Fin n),
        (revBdry G (X ∪ Y)).card + (revBdry G (X ∩ Y)).card ≤ (revBdry G X).card + (revBdry G Y).card := by
      intro X Y
      have hpt : ∀ w : Fin n,
          (if w ∈ revBdry G (X ∪ Y) then (1 : ℕ) else 0) + (if w ∈ revBdry G (X ∩ Y) then 1 else 0) ≤
          (if w ∈ revBdry G X then 1 else 0) + (if w ∈ revBdry G Y then 1 else 0) := fun w => by
        have hiff : ∀ S : Finset (Fin n), w ∈ revBdry G S ↔ (∃ a ∈ S, G.adj w a = true) ∧ w ∉ S := fun S => by
          simp [revBdry, OrientedDigraph.inNbrs]
        by_cases hwX : w ∈ X <;> by_cases hwY : w ∈ Y
        · have h1 : w ∉ revBdry G (X ∪ Y) := fun h => ((hiff _).mp h).2 (Finset.mem_union_left _ hwX)
          have h2 : w ∉ revBdry G (X ∩ Y) := fun h => ((hiff _).mp h).2 (Finset.mem_inter.mpr ⟨hwX, hwY⟩)
          simp [h1, h2]
        · have h1 : w ∉ revBdry G (X ∪ Y) := fun h => ((hiff _).mp h).2 (Finset.mem_union_left _ hwX)
          by_cases h2 : w ∈ revBdry G (X ∩ Y)
          · obtain ⟨⟨a, ha, hwa⟩, _⟩ := (hiff _).mp h2
            have hY : w ∈ revBdry G Y := (hiff _).mpr ⟨⟨a, (Finset.mem_inter.mp ha).2, hwa⟩, hwY⟩
            simp [h1, h2, hY]
          · simp [h1, h2]
        · have h1 : w ∉ revBdry G (X ∪ Y) := fun h => ((hiff _).mp h).2 (Finset.mem_union_right _ hwY)
          by_cases h2 : w ∈ revBdry G (X ∩ Y)
          · obtain ⟨⟨a, ha, hwa⟩, _⟩ := (hiff _).mp h2
            have hX : w ∈ revBdry G X := (hiff _).mpr ⟨⟨a, (Finset.mem_inter.mp ha).1, hwa⟩, hwX⟩
            simp [h1, h2, hX]
          · simp [h1, h2]
        · by_cases h2 : w ∈ revBdry G (X ∩ Y)
          · obtain ⟨⟨a, ha, hwa⟩, _⟩ := (hiff _).mp h2
            have hX : w ∈ revBdry G X := (hiff _).mpr ⟨⟨a, (Finset.mem_inter.mp ha).1, hwa⟩, hwX⟩
            have hY : w ∈ revBdry G Y := (hiff _).mpr ⟨⟨a, (Finset.mem_inter.mp ha).2, hwa⟩, hwY⟩
            simp [h2, hX, hY]; split_ifs <;> omega
          · by_cases h1 : w ∈ revBdry G (X ∪ Y)
            · obtain ⟨⟨a, ha, hwa⟩, _⟩ := (hiff _).mp h1
              rcases Finset.mem_union.mp ha with haX | haY
              · have hX : w ∈ revBdry G X := (hiff _).mpr ⟨⟨a, haX, hwa⟩, hwX⟩; simp [h1, h2, hX]
              · have hY : w ∈ revBdry G Y := (hiff _).mpr ⟨⟨a, haY, hwa⟩, hwY⟩; simp [h1, h2, hY]
            · simp [h1, h2]
      have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hpt w
      simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
      have hf : ∀ S : Finset (Fin n), (Finset.univ.filter fun w => w ∈ S).card = S.card := fun S => by congr 1; ext w; simp
      simpa only [hf] using hsum
    -- Show `A` is an `Aut(D)`-block (`A.image σ = A ∨ Disjoint A (A.image σ)`), contradicting `hPrim`!
    apply hPrim A hA_ge2 hA_ltn
    intro σ hσ
    have hσG : ∀ a b, G.adj (σ a) (σ b) = G.adj a b := fun a b => by
      rcases hG_or with rfl | rfl
      · exact hσ a b
      · exact hσ b a
    let B := A.image σ
    have hB_card : B.card = A.card := Finset.card_image_of_injective A σ.injective
    have hB_bdry : revBdry G B = (revBdry G A).image σ := by
      ext u; simp only [revBdry, B, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image,
        OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, ⟨a, haA, rfl⟩, hua⟩, hnotB⟩
        refine ⟨σ.symm u, ⟨⟨a, haA, ?_⟩, fun h => hnotB ⟨σ.symm u, h, σ.apply_symm_apply u⟩⟩, σ.apply_symm_apply u⟩
        rw [← hσG (σ.symm u) a, σ.apply_symm_apply u]; exact hua
      · rintro ⟨x, ⟨⟨a, haA, hxa⟩, hxnotA⟩, rfl⟩
        exact ⟨⟨σ a, ⟨a, haA, rfl⟩, by rw [hσG]; exact hxa⟩, fun ⟨y, hyA, hyx⟩ => hxnotA (σ.injective hyx ▸ hyA)⟩
    have hB_cut : (revBdry G B).card = κ := by rw [hB_bdry, Finset.card_image_of_injective _ σ.injective, hA_cut]
    by_cases hdisj : Disjoint A B
    · exact Or.inr hdisj
    · left; by_contra hne
      obtain ⟨x0, hx0A, hx0B⟩ := Finset.not_disjoint_iff.mp hdisj
      have hI_ne : (A ∩ B).Nonempty := ⟨x0, Finset.mem_inter.mpr ⟨hx0A, hx0B⟩⟩
      have hI_lt : (A ∩ B).card < A.card := by
        have hss : A ∩ B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq =>
          hne (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp heq) (by omega)).symm⟩
        exact Finset.card_lt_card hss
      -- `A ∩ B` is a strictly smaller strict fragment of `G`, so `|∂^-(A ∩ B)| ≥ κ + 1`!
      have hI_st : (A ∩ B) ∪ revBdry G (A ∩ B) ≠ Finset.univ := fun huniv => by
        have hsub_A : (A ∩ B) ∪ revBdry G (A ∩ B) ⊆ A ∪ revBdry G A := fun u hu => by
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_inter.mp h1).1
          · by_cases huA : u ∈ A
            · exact Finset.mem_union_left _ huA
            · obtain ⟨a, haI, hua⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h2).1
              exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_biUnion.mpr ⟨a, (Finset.mem_inter.mp haI).1, hua⟩, huA⟩)
        exact (Finset.mem_filter.mp hA_frag).2.2
          (Finset.eq_univ_iff_forall.mpr fun u => hsub_A (huniv.symm ▸ Finset.mem_univ u))
      have hI_frag : A ∩ B ∈ Frag G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI_ne, hI_st⟩
      have hI_cut_gt : κ + 1 ≤ (revBdry G (A ∩ B)).card := by
        have hge := hG_min (A ∩ B) hI_frag
        by_contra hlt; have heq : (revBdry G (A ∩ B)).card = κ := by omega
        have := hA_min (A ∩ B) (Finset.mem_filter.mpr ⟨hI_frag, heq⟩); omega
      -- By submodularity, `|∂^-(A ∪ B)| ≤ κ - 1`, so `A ∪ B` CANNOT be a strict fragment (`|A ∪ B| + |∂^-(A ∪ B)| = n`)!
      have hU_cut : (revBdry G (A ∪ B)).card + 1 ≤ κ := by have := hsubmod A B; omega
      have hU_card : (A ∪ B).card + (revBdry G (A ∪ B)).card < n := by
        have h1 := Finset.card_union_add_card_inter A B
        have h2 : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr hI_ne
        omega
      have hU_st : (A ∪ B) ∪ revBdry G (A ∪ B) ≠ Finset.univ := fun huniv => by
        have hc : ((A ∪ B) ∪ revBdry G (A ∪ B)).card = n := by rw [huniv, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_union_of_disjoint (show Disjoint (A ∪ B) (revBdry G (A ∪ B)) from Finset.disjoint_sdiff)] at hc; omega
      have hU_ge := hG_min (A ∪ B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI_ne.mono (Finset.inter_subset_left.trans Finset.subset_union_left), hU_st⟩)
      omega
  exact ⟨hconn, boundaryHall_identity_and_connectivity_to_escapingHall D |>.2.1 d hreg hconn⟩


/-! ==========================================================================
    PART 2 — SAWTOOTH SECULAR LAW, `q = 3` UNIT-CIRCLE NONVANISHING & CUSHION,
             AND WEIGHTED `QFree(3)` FLUX FLOORS (`V76` Thms 3–5)
    ========================================================================== -/

/-- Exact `L × L` quotient matrix `Ω̂_q = B̂_q^+ = 1 sᵀ - diag(s_r - 1 - q a_r)`
    on the `L = 2q + 1` sawtooth family (`V76` Thm 3A). -/
def sawtoothQuotMat (q : ℕ) (s a : Fin (2 * q + 1) → ℝ) :
    Matrix (Fin (2 * q + 1)) (Fin (2 * q + 1)) ℝ :=
  fun r r' => s r' - if r = r' then s r - 1 - (q : ℝ) * a r else 0

/-- Exact 1-line Weinstein–Aronszajn secular sum
    `F_q(s) := ∑_{r=0}^{2q} s_r / (s_r + q (s_{r+1} + s_{r+2}))` (`V76` Thm 3A(ii)). -/
noncomputable def sawtoothSecularF (q : ℕ) (s : Fin (2 * q + 1) → ℝ) : ℝ :=
  ∑ r : Fin (2 * q + 1),
    s r / (s r + (q : ℝ) *
      (s ⟨(r.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ +
       s ⟨(r.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩))

/-- Vertex type for the non-regular circulant-block sawtooth blowup
    `C_{mq+1}^{1..m}[C_{s_0}^{1..a_0}, ..., C_{s_{mq}}^{1..a_{mq}}]`. -/
abbrev SawtoothVertex {L : ℕ} (s : Fin L → ℕ) := Σ r : Fin L, Fin (s r)

private lemma m51_mod_add_eq {a b c m : ℕ} (h : a % m = b) : (a + c) % m = (b + c) % m := by
  rw [Nat.add_mod a c m, h, Nat.add_mod b c m, ← h, Nat.mod_mod]

/-- Explicit circulant-block sawtooth blowup `C_{mq+1}^{1..m}[C_{s_0}^{1..a_0}, ..., C_{s_{mq}}^{1..a_{mq}}]`
    as an `OrientedDigraph` on `Fin (Fintype.card (SawtoothVertex s))` (`V76` Thm 3). -/
noncomputable def sawtoothBlowupDigraph (q m : ℕ) (hq : 2 ≤ q) (_hm : 1 ≤ m)
    (s a : Fin (m * q + 1) → ℕ)
    (hs : ∀ r, 1 ≤ s r)
    (ha : ∀ r, a r = 0 ∨ q * a r + 1 ≤ s r) :
    OrientedDigraph (Fintype.card (SawtoothVertex s)) := by
  classical
  let L := m * q + 1
  let e : SawtoothVertex s ≃ Fin (Fintype.card (SawtoothVertex s)) := Fintype.equivFin _
  have hL : 0 < L := by omega
  let rel : Fin (Fintype.card (SawtoothVertex s)) → Fin (Fintype.card (SawtoothVertex s)) → Prop :=
    fun u v =>
      let p := e.symm u; let p' := e.symm v
      (p.1 = p'.1 ∧ ∃ t : ℕ, 1 ≤ t ∧ t ≤ a p.1 ∧ (p.2.val + t) % s p.1 = p'.2.val) ∨
      (p.1 ≠ p'.1 ∧ ∃ c : ℕ, 1 ≤ c ∧ c ≤ m ∧ (p.1.val + c) % L = p'.1.val)
  refine
    { adj := fun u v => decide (rel u v)
      irrefl := fun u => by
        simp only [decide_eq_false_iff_not, rel]
        rintro (⟨_, t, ht1, hta, hmod⟩ | ⟨hne, _⟩)
        · have hsr := hs (e.symm u).1
          have hpos : t < s (e.symm u).1 := by
            rcases ha (e.symm u).1 with ha0 | hqa
            · omega
            · nlinarith
          have hu_lt : (e.symm u).2.val < s (e.symm u).1 := (e.symm u).2.isLt
          by_cases hlt : (e.symm u).2.val + t < s (e.symm u).1
          · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
          · have hsub : ((e.symm u).2.val + t) % s (e.symm u).1 = (e.symm u).2.val + t - s (e.symm u).1 := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        · exact hne rfl
      antisymm := fun u v huv => by
        simp only [decide_eq_true_eq] at huv
        simp only [decide_eq_false_iff_not, rel]
        intro hvu
        rcases huv with ⟨h1, t1, ht1a, ht1b, hm1⟩ | ⟨hne1, c1, hc1a, hc1b, hm1⟩
        · rcases hvu with ⟨_, t2, ht2a, ht2b, hm2⟩ | ⟨hne2, _⟩
          · have hsum : ((e.symm u).2.val + (t1 + t2)) % s (e.symm u).1 = (e.symm u).2.val := by
              have h1' : (e.symm v).1 = (e.symm u).1 := h1.symm
              have hadd : (e.symm u).2.val + (t1 + t2) = ((e.symm u).2.val + t1) + t2 := by omega
              rw [hadd, m51_mod_add_eq hm1]
              simpa [h1'] using hm2
            have hlt_s : t1 + t2 < s (e.symm u).1 := by
              have h1' : (e.symm v).1 = (e.symm u).1 := h1.symm
              rw [h1'] at ht2b
              rcases ha (e.symm u).1 with ha0 | hqa
              · omega
              · nlinarith
            have hu_lt := (e.symm u).2.isLt
            by_cases hlt : (e.symm u).2.val + (t1 + t2) < s (e.symm u).1
            · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
            · have hsub : ((e.symm u).2.val + (t1 + t2)) % s (e.symm u).1 =
                  (e.symm u).2.val + (t1 + t2) - s (e.symm u).1 := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          · exact hne2 h1.symm
        · rcases hvu with ⟨h2, _⟩ | ⟨_, c2, hc2a, hc2b, hm2⟩
          · exact hne1 h2.symm
          · have hsum : ((e.symm u).1.val + (c1 + c2)) % L = (e.symm u).1.val := by
              have hadd : (e.symm u).1.val + (c1 + c2) = ((e.symm u).1.val + c1) + c2 := by omega
              rw [hadd, m51_mod_add_eq hm1]; exact hm2
            have hlt_L : c1 + c2 < L := by dsimp [L]; nlinarith
            have hu_lt : (e.symm u).1.val < L := (e.symm u).1.isLt
            by_cases hlt : (e.symm u).1.val + (c1 + c2) < L
            · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
            · have hsub : ((e.symm u).1.val + (c1 + c2)) % L = (e.symm u).1.val + (c1 + c2) - L := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega }

/-- **Theorem `V76-3` (Exact Sawtooth Secular Law, Equitable Quotient Coincidence, &
    Generalized Non-Regular All-`m` Orbit-Neutral Zero-Deficit Law):**
    1. **1-Line Weinstein–Aronszajn Secular Law (`L = 2q + 1`):** For any positive block sizes
       `s` and out-degrees `a r + s (r+1) + s (r+2) = d`, `F_q(s) < 1` holds if and only if
       there exists `v > 0` with `Ω̂_q v < (q d + 1) v` (equivalently `ρ(Ω̂_q) < q d + 1`).
    2. **All-`m`, All-`q` `QFree(q)` & Orbit-Neutral Zero-Deficit Law (NO regularity required!):**
       On `D = C_{mq+1}^{1..m}[C_{s_0}^{1..a_0}, ..., C_{s_{mq}}^{1..a_{mq}}]` (`q ≥ 2, m ≥ 1`),
       `D` is `QFree(q)`, and the inverse-block-size vector `y_{(r,x)} = 1 / ((mq + 1) s_r)`
       satisfies `(A y)_u = (Aᵀ y)_u = (m + a_r / s_r) / (mq + 1)` and
       `(H_k y)_u = (H_kᵀ y)_u = k * (A y)_u` for EVERY `1 ≤ k ≤ q` and EVERY vertex `u`,
       giving `∑_v y_v (|B_k^-(v)|_w - k d_w^+(v)) = 0` for every weight vector `w`! -/
theorem sawtooth_secularLaw_and_orbitNeutral_zeroDeficit_allM_allQ :
    -- (1) Exact 1-line Weinstein–Aronszajn secular law at `L = 2q + 1`
    (∀ (q : ℕ) (s a : Fin (2 * q + 1) → ℝ) (d : ℝ),
      (∀ r, 0 < s r) →
      (∀ r, a r + s ⟨(r.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ +
        s ⟨(r.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ = d) →
      (sawtoothSecularF q s < 1 ↔
        ∃ v : Fin (2 * q + 1) → ℝ, (∀ r, 0 < v r) ∧
          ∀ r, (sawtoothQuotMat q s a).mulVec v r < ((q : ℝ) * d + 1) * v r)) ∧
    -- (2) Non-regular all-`m`, all-`q` `QFree(q)` & orbit-neutral zero-deficit law
    (∀ (q m : ℕ) (hq : 2 ≤ q) (hm : 1 ≤ m)
      (s a : Fin (m * q + 1) → ℕ)
      (hs : ∀ r, 1 ≤ s r) (ha : ∀ r, a r = 0 ∨ q * a r + 1 ≤ s r),
      let D := sawtoothBlowupDigraph q m hq hm s a hs ha
      let e : SawtoothVertex s ≃ Fin (Fintype.card (SawtoothVertex s)) := Fintype.equivFin _
      let y : Fin (Fintype.card (SawtoothVertex s)) → ℝ :=
        fun u => 1 / (((m * q + 1 : ℕ) : ℝ) * (s (e.symm u).1 : ℝ))
      ¬D.hasDirectedCycleLe q ∧
      (∀ u, 0 < y u) ∧ (∑ u, y u = 1) ∧
      (∀ u,
        (D.adjMat.mulVec y) u = ((m : ℝ) + (a (e.symm u).1 : ℝ) / (s (e.symm u).1 : ℝ)) / ((m * q + 1 : ℕ) : ℝ) ∧
        (D.adjMat.transpose.mulVec y) u = ((m : ℝ) + (a (e.symm u).1 : ℝ) / (s (e.symm u).1 : ℝ)) / ((m * q + 1 : ℕ) : ℝ)) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ q →
        (∀ u,
          ((kBallMat k D).mulVec y) u = (k : ℝ) * (D.adjMat.mulVec y) u ∧
          ((kBallMat k D).transpose.mulVec y) u = (k : ℝ) * (D.adjMat.mulVec y) u) ∧
        (∀ w : Fin (Fintype.card (SawtoothVertex s)) → ℝ,
          ∑ v, y v * ((∑ u, if D.cumBall k u v = true then w u else 0) -
            (k : ℝ) * ∑ u, if D.adj v u = true then w u else 0) = 0))) := by
  refine ⟨?_, ?_⟩
  · -- Part (1): Exact 1-line Weinstein–Aronszajn secular law
    intro q s a d hs hd
    have hdenom_pos : ∀ r : Fin (2 * q + 1),
        0 < s r + (q : ℝ) * (s ⟨(r.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ +
          s ⟨(r.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩) := fun r => by
      have h1 := hs r
      have h2 := hs ⟨(r.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩
      have h3 := hs ⟨(r.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩
      have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith
    have hmul : ∀ (v : Fin (2 * q + 1) → ℝ) (r : Fin (2 * q + 1)),
        (sawtoothQuotMat q s a).mulVec v r - ((q : ℝ) * d + 1) * v r =
          (∑ r', s r' * v r') -
            (s r + (q : ℝ) * (s ⟨(r.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ +
              s ⟨(r.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩)) * v r := fun v r => by
      simp only [Matrix.mulVec, dotProduct, sawtoothQuotMat, sub_mul, Finset.sum_sub_distrib]
      have hdiag : (∑ x : Fin (2 * q + 1), (if r = x then s r - 1 - (q : ℝ) * a r else 0) * v x) =
          (s r - 1 - (q : ℝ) * a r) * v r := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro x _ hxr; simp [hxr.symm]
        · intro h; exact absurd (Finset.mem_univ r) h
      rw [hdiag]
      have hdr := hd r
      rw [← hdr]; ring
    constructor
    · intro hF
      refine ⟨fun r => 1 / (s r + (q : ℝ) *
          (s ⟨(r.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ +
           s ⟨(r.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩)),
        fun r => div_pos one_pos (hdenom_pos r), fun r => ?_⟩
      have hsub := hmul (fun r => 1 / (s r + (q : ℝ) *
          (s ⟨(r.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ +
           s ⟨(r.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩))) r
      have hsum_eq : (∑ r' : Fin (2 * q + 1), s r' * (1 / (s r' + (q : ℝ) *
          (s ⟨(r'.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ +
           s ⟨(r'.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩)))) = sawtoothSecularF q s :=
        Finset.sum_congr rfl fun r' _ => by ring
      have hcancel : (s r + (q : ℝ) *
          (s ⟨(r.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ +
           s ⟨(r.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩)) *
          (1 / (s r + (q : ℝ) *
          (s ⟨(r.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ +
           s ⟨(r.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩))) = 1 := by
        field_simp [(hdenom_pos r).ne']
      rw [hsum_eq, hcancel] at hsub; linarith
    · rintro ⟨v, hv_pos, hv_lt⟩
      set S : ℝ := ∑ r' : Fin (2 * q + 1), s r' * v r'
      have hS_pos : 0 < S := Finset.sum_pos (fun r _ => mul_pos (hs r) (hv_pos r))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hpt : ∀ r : Fin (2 * q + 1),
          s r / (s r + (q : ℝ) *
            (s ⟨(r.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ +
             s ⟨(r.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩)) <
          s r * v r / S := fun r => by
        have hlt_r : S < (s r + (q : ℝ) *
            (s ⟨(r.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ +
             s ⟨(r.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩)) * v r := by
          linarith [hmul v r, hv_lt r]
        rw [div_lt_div_iff₀ (hdenom_pos r) hS_pos]
        nlinarith [hs r]
      have hsum_lt : sawtoothSecularF q s < ∑ r : Fin (2 * q + 1), s r * v r / S :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun r _ => hpt r
      have h1 : (∑ r : Fin (2 * q + 1), s r * v r / S) = 1 := by
        rw [← Finset.sum_div]; exact div_self hS_pos.ne'
      linarith
  · -- Part (2): All-`m`, all-`q` `QFree(q)` & orbit-neutral zero-deficit law
    intro q m hq hm s a hs ha
    classical
    let L := m * q + 1
    let D := sawtoothBlowupDigraph q m hq hm s a hs ha
    let e : SawtoothVertex s ≃ Fin (Fintype.card (SawtoothVertex s)) := Fintype.equivFin _
    let y : Fin (Fintype.card (SawtoothVertex s)) → ℝ :=
      fun u => 1 / (((m * q + 1 : ℕ) : ℝ) * (s (e.symm u).1 : ℝ))
    have hadj_iff : ∀ u v, D.adj u v = true ↔
        ((e.symm u).1 = (e.symm v).1 ∧
          ∃ t : ℕ, 1 ≤ t ∧ t ≤ a (e.symm u).1 ∧ ((e.symm u).2.val + t) % s (e.symm u).1 = (e.symm v).2.val) ∨
        ((e.symm u).1 ≠ (e.symm v).1 ∧
          ∃ c : ℕ, 1 ≤ c ∧ c ≤ m ∧ ((e.symm u).1.val + c) % L = (e.symm v).1.val) := fun u v => by
      simp [D, sawtoothBlowupDigraph, e, L]
    -- Forward characterization of `t`-step walks for `1 ≤ t ≤ q`!
    have hwalk_fwd : ∀ t : ℕ, 1 ≤ t → t ≤ q → ∀ u v,
        D.hasWalk t u v →
        ((e.symm u).1 = (e.symm v).1 ∧
          ∃ d : ℕ, 1 ≤ d ∧ d ≤ t * a (e.symm u).1 ∧ ((e.symm u).2.val + d) % s (e.symm u).1 = (e.symm v).2.val) ∨
        ((e.symm u).1 ≠ (e.symm v).1 ∧
          ∃ c : ℕ, 1 ≤ c ∧ c ≤ t * m ∧ ((e.symm u).1.val + c) % L = (e.symm v).1.val) := by
      intro t ht1 htq
      induction t with
      | zero => omega
      | succ t ih =>
        intro u v hw
        cases t with
        | zero =>
          obtain ⟨w, huw, hwv⟩ := hw
          change w = v at hwv; subst hwv
          simpa using (hadj_iff u w).mp huw
        | succ t' =>
          obtain ⟨w, huw, hwv⟩ := hw
          have h1 := (hadj_iff u w).mp huw
          have h2 := ih (by omega) (by omega) w v hwv
          rcases h1 with ⟨hr1, d1, hd1a, hd1b, hm1⟩ | ⟨hne1, c1, hc1a, hc1b, hm1⟩
          · rcases h2 with ⟨hr2, d2, hd2a, hd2b, hm2⟩ | ⟨hne2, c2, hc2a, hc2b, hm2⟩
            · left; refine ⟨hr1.trans hr2, d1 + d2, by omega, ?_, ?_⟩
              · rw [← hr1] at hd2b; nlinarith
              · have hadd : (e.symm u).2.val + (d1 + d2) = ((e.symm u).2.val + d1) + d2 := by omega
                rw [hadd, m51_mod_add_eq hm1]
                simpa [hr1] using hm2
            · right; refine ⟨by rw [hr1]; exact hne2, c2, hc2a, by nlinarith, ?_⟩
              rw [hr1]; exact hm2
          · rcases h2 with ⟨hr2, _, _, _, _⟩ | ⟨_, c2, hc2a, hc2b, hm2⟩
            · right; refine ⟨by rw [← hr2]; exact hne1, c1, hc1a, by nlinarith, ?_⟩
              rw [← hr2]; exact hm1
            · right
              have hsum_c : c1 + c2 ≤ (t' + 1 + 1) * m := by nlinarith
              have hlt_L : c1 + c2 < L := by dsimp [L]; nlinarith
              have hmod : ((e.symm u).1.val + (c1 + c2)) % L = (e.symm v).1.val := by
                have hadd : (e.symm u).1.val + (c1 + c2) = ((e.symm u).1.val + c1) + c2 := by omega
                rw [hadd, m51_mod_add_eq hm1]; exact hm2
              have hne_uv : (e.symm u).1 ≠ (e.symm v).1 := fun heq => by
                rw [heq] at hmod
                have hv_lt : (e.symm v).1.val < L := (e.symm v).1.isLt
                by_cases hlt : (e.symm v).1.val + (c1 + c2) < L
                · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
                · have hsub : ((e.symm v).1.val + (c1 + c2)) % L = (e.symm v).1.val + (c1 + c2) - L := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  omega
              exact ⟨hne_uv, c1 + c2, by omega, hsum_c, hmod⟩
    -- Exact `QFree(q)` proof!
    have hqfree : ¬D.hasDirectedCycleLe q := by
      rintro ⟨t, ht1, htq, u, hw⟩
      rcases hwalk_fwd t ht1 htq u u hw with ⟨_, d, hd1, hdt, hmod⟩ | ⟨hne, _⟩
      · have hlt_s : d < s (e.symm u).1 := by
          rcases ha (e.symm u).1 with ha0 | hqa
          · rw [ha0, mul_zero] at hdt; omega
          · have : t * a (e.symm u).1 ≤ q * a (e.symm u).1 := Nat.mul_le_mul_right _ htq
            omega
        have hu_lt := (e.symm u).2.isLt
        by_cases hlt : (e.symm u).2.val + d < s (e.symm u).1
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · have hsub : ((e.symm u).2.val + d) % s (e.symm u).1 = (e.symm u).2.val + d - s (e.symm u).1 := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      · exact hne rfl
    -- Exact characterization of `D.cumBall k u v = true` for `1 ≤ k ≤ q`!
    have hcumBall_iff : ∀ k : ℕ, 1 ≤ k → k ≤ q → ∀ u v,
        D.cumBall k u v = true ↔
        ((e.symm u).1 = (e.symm v).1 ∧
          ∃ d : ℕ, 1 ≤ d ∧ d ≤ k * a (e.symm u).1 ∧ ((e.symm u).2.val + d) % s (e.symm u).1 = (e.symm v).2.val) ∨
        ((e.symm u).1 ≠ (e.symm v).1 ∧
          ∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ ((e.symm u).1.val + c) % L = (e.symm v).1.val) := by
      intro k hk1 hkq u v
      rw [D.cumBall_eq_true_iff]
      constructor
      · rintro ⟨t, ht1, htk, hw⟩
        rcases hwalk_fwd t ht1 (htk.trans hkq) u v hw with ⟨h1, d, hd1, hdt, hm⟩ | ⟨hne, c, hc1, hct, hm⟩
        · exact Or.inl ⟨h1, d, hd1, hdt.trans (Nat.mul_le_mul_right _ htk), hm⟩
        · exact Or.inr ⟨hne, c, hc1, hct.trans (Nat.mul_le_mul_right _ htk), hm⟩
      · intro h
        induction k generalizing u with
        | zero => omega
        | succ k' ih =>
          cases k' with
          | zero =>
            refine ⟨1, le_rfl, le_rfl, v, ?_, rfl⟩
            exact (hadj_iff u v).mpr (by simpa using h)
          | succ k'' =>
            rcases h with ⟨hreq, d, hd1, hdk, hmod⟩ | ⟨hne, c, hc1, hck, hmod⟩
            · by_cases hle : d ≤ a (e.symm u).1
              · exact ⟨1, le_rfl, by omega, v, (hadj_iff u v).mpr (Or.inl ⟨hreq, d, hd1, hle, hmod⟩), rfl⟩
              · have ha_pos : 1 ≤ a (e.symm u).1 := by
                  by_contra h0; have : a (e.symm u).1 = 0 := by omega
                  rw [this, mul_zero] at hdk; omega
                let w := e ⟨(e.symm u).1, ⟨((e.symm u).2.val + a (e.symm u).1) % s (e.symm u).1, Nat.mod_lt _ (hs _)⟩⟩
                have huw : D.adj u w = true := (hadj_iff u w).mpr (Or.inl ⟨by dsimp only [w]; rw [Equiv.symm_apply_apply], a (e.symm u).1, ha_pos, le_rfl, by dsimp only [w]; rw [Equiv.symm_apply_apply]⟩)
                have hrec : ((e.symm w).1 = (e.symm v).1 ∧
                    ∃ d' : ℕ, 1 ≤ d' ∧ d' ≤ (k'' + 1) * a (e.symm w).1 ∧
                      ((e.symm w).2.val + d') % s (e.symm w).1 = (e.symm v).2.val) := by
                  refine ⟨by simpa [w] using hreq, d - a (e.symm u).1, by omega, ?_, ?_⟩
                  · simp only [w, Equiv.symm_apply_apply]
                    have hsub : d - a (e.symm u).1 + a (e.symm u).1 = d := Nat.sub_add_cancel (by omega)
                    nlinarith
                  · dsimp only [w]; rw [Equiv.symm_apply_apply]
                    dsimp only
                    rw [← m51_mod_add_eq (a := (e.symm u).2.val + a (e.symm u).1) rfl,
                      show (e.symm u).2.val + a (e.symm u).1 + (d - a (e.symm u).1) = (e.symm u).2.val + d by omega]
                    exact hmod
                obtain ⟨t', ht1, htk', hwt'⟩ := ih (by omega) (by omega) w (Or.inl hrec)
                exact ⟨t' + 1, by omega, by omega, w, huw, hwt'⟩
            · by_cases hle : c ≤ m
              · exact ⟨1, le_rfl, by omega, v, (hadj_iff u v).mpr (Or.inr ⟨hne, c, hc1, hle, hmod⟩), rfl⟩
              · let rNext : Fin L := ⟨((e.symm u).1.val + m) % L, Nat.mod_lt _ (by dsimp [L]; omega)⟩
                let w := e ⟨rNext, ⟨0, hs rNext⟩⟩
                have hne_uw : (e.symm u).1 ≠ (e.symm w).1 := fun heq => by
                  have hval := congrArg Fin.val heq
                  simp only [w, Equiv.symm_apply_apply, rNext] at hval
                  have hu_lt := (e.symm u).1.isLt
                  have hm_lt : m < L := by dsimp [L]; nlinarith
                  by_cases hlt : (e.symm u).1.val + m < L
                  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
                  · have hsub : ((e.symm u).1.val + m) % L = (e.symm u).1.val + m - L := by
                      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                    omega
                have huw : D.adj u w = true := (hadj_iff u w).mpr (Or.inr ⟨hne_uw, m, hm, le_rfl, by simp [w, rNext]⟩)
                have hcm_pos : 1 ≤ c - m := by omega
                have hcm_sub : c - m + m = c := Nat.sub_add_cancel (by omega)
                have hcm_lt : c - m < L := by dsimp [L]; nlinarith
                have hmod_w : ((e.symm w).1.val + (c - m)) % L = (e.symm v).1.val := by
                  dsimp only [w]; rw [Equiv.symm_apply_apply]; dsimp only [rNext]
                  rw [← m51_mod_add_eq (a := (e.symm u).1.val + m) rfl,
                    show (e.symm u).1.val + m + (c - m) = (e.symm u).1.val + c by omega]
                  exact hmod
                have hne_wv : (e.symm w).1 ≠ (e.symm v).1 := fun heq => by
                  rw [heq] at hmod_w
                  have hv_lt := (e.symm v).1.isLt
                  by_cases hlt : (e.symm v).1.val + (c - m) < L
                  · rw [Nat.mod_eq_of_lt hlt] at hmod_w; omega
                  · have hsub : ((e.symm v).1.val + (c - m)) % L = (e.symm v).1.val + (c - m) - L := by
                      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                    omega
                obtain ⟨t', ht1, htk', hwt'⟩ := ih (by omega) (by omega) w
                  (Or.inr ⟨hne_wv, c - m, hcm_pos, by nlinarith, hmod_w⟩)
                exact ⟨t' + 1, by omega, by omega, w, huw, hwt'⟩
    -- Compute `y > 0`, `∑ y = 1`, and exact `kBallMat k D` / `(kBallMat k D)ᵀ` products with `y`!
    have hL_pos : (0 : ℝ) < (L : ℝ) := by dsimp [L]; positivity
    have hs_posR : ∀ r : Fin L, (0 : ℝ) < (s r : ℝ) := fun r => by exact_mod_cast hs r
    have hy_pos : ∀ u, 0 < y u := fun u => by
      dsimp only [y]; exact div_pos one_pos (mul_pos hL_pos (hs_posR _))
    -- Fiber sum lemma: `∑ u, f u = ∑ r : Fin L, ∑ x : Fin (s r), f (e ⟨r, x⟩)`
    have hsum_fiber : ∀ f : Fin (Fintype.card (SawtoothVertex s)) → ℝ,
        (∑ u, f u) = ∑ r : Fin L, ∑ x : Fin (s r), f (e ⟨r, x⟩) := fun f => by
      rw [← Equiv.sum_comp e f, Fintype.sum_sigma]
    have hy_sum : ∑ u, y u = 1 := by
      rw [hsum_fiber]
      have hblk : ∀ r : Fin L, ∑ x : Fin (s r), y (e ⟨r, x⟩) = 1 / (L : ℝ) := fun r => by
        have hpt : ∀ x : Fin (s r), y (e ⟨r, x⟩) = 1 / ((L : ℝ) * (s r : ℝ)) := fun x => by
          dsimp only [y]; rw [Equiv.symm_apply_apply]
        simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsne := (hs_posR r).ne'
        field_simp [hL_pos.ne', hsne]
      simp_rw [hblk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hL_pos.ne']
    -- Generic circulant step count: for `M < N` (`1 ≤ N`), `|{x' : Fin N | ∃ t ∈ [1, M], (x + t) % N = x'}| = M`
    -- AND `|{x' : Fin N | ∃ t ∈ [1, M], (x' + t) % N = x}| = M`!
    have hcirc_cnt : ∀ (N M : ℕ) (hN : 1 ≤ N) (hMN : M < N) (x : Fin N),
        (Finset.univ.filter fun x' : Fin N => ∃ t : ℕ, 1 ≤ t ∧ t ≤ M ∧ (x.val + t) % N = x'.val).card = M ∧
        (Finset.univ.filter fun x' : Fin N => ∃ t : ℕ, 1 ≤ t ∧ t ≤ M ∧ (x'.val + t) % N = x.val).card = M := by
      intro N M hN hMN x
      constructor
      · let f : ℕ → Fin N := fun t => ⟨(x.val + t) % N, Nat.mod_lt _ (by omega)⟩
        have heq : (Finset.univ.filter fun x' : Fin N => ∃ t : ℕ, 1 ≤ t ∧ t ≤ M ∧ (x.val + t) % N = x'.val) =
            (Finset.Icc 1 M).image f := by
          ext x'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc, f, Fin.ext_iff]
          constructor
          · rintro ⟨t, h1, h2, hm⟩; exact ⟨t, ⟨h1, h2⟩, hm⟩
          · rintro ⟨t, ⟨h1, h2⟩, hm⟩; exact ⟨t, h1, h2, hm⟩
        rw [heq, Finset.card_image_of_injOn]
        · simp [Nat.card_Icc]
        · intro t1 ht1 t2 ht2 hEq
          have h1 := Finset.mem_Icc.mp ht1; have h2 := Finset.mem_Icc.mp ht2
          have hv := congrArg Fin.val hEq; dsimp only [f] at hv
          have hx := x.isLt
          have hmod_eq : ∀ t, t < N → (x.val + t) % N = if x.val + t < N then x.val + t else x.val + t - N := fun t ht => by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod_eq t1 (by omega), hmod_eq t2 (by omega)] at hv
          split_ifs at hv <;> omega
      · let g : ℕ → Fin N := fun t => ⟨(x.val + N - t) % N, Nat.mod_lt _ (by omega)⟩
        have heq : (Finset.univ.filter fun x' : Fin N => ∃ t : ℕ, 1 ≤ t ∧ t ≤ M ∧ (x'.val + t) % N = x.val) =
            (Finset.Icc 1 M).image g := by
          ext x'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc, g, Fin.ext_iff]
          have hx := x.isLt; have hx' := x'.isLt
          constructor
          · rintro ⟨t, h1, h2, hm⟩
            refine ⟨t, ⟨h1, h2⟩, ?_⟩
            have hlt_t : t < N := by omega
            by_cases hlt : x'.val + t < N
            · rw [Nat.mod_eq_of_lt hlt] at hm
              rw [← hm, show x'.val + t + N - t = x'.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx']
            · have hsub : (x'.val + t) % N = x'.val + t - N := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at hm
              rw [← hm, show x'.val + t - N + N - t = x'.val by omega, Nat.mod_eq_of_lt hx']
          · rintro ⟨t, ⟨h1, h2⟩, hm⟩
            refine ⟨t, h1, h2, ?_⟩
            rw [← hm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show x.val + N - t + t = x.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        rw [heq, Finset.card_image_of_injOn]
        · simp [Nat.card_Icc]
        · intro t1 ht1 t2 ht2 hEq
          have h1 := Finset.mem_Icc.mp ht1; have h2 := Finset.mem_Icc.mp ht2
          have hv := congrArg Fin.val hEq; dsimp only [g] at hv
          have hx := x.isLt
          have hmod_eq : ∀ t, 1 ≤ t → t < N → (x.val + N - t) % N = if t ≤ x.val then x.val - t else x.val + N - t := fun t ht1 ht2 => by
            split_ifs with hle
            · rw [show x.val + N - t = (x.val - t) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · exact Nat.mod_eq_of_lt (by omega)
          rw [hmod_eq t1 h1.1 (by omega), hmod_eq t2 h2.1 (by omega)] at hv
          split_ifs at hv <;> omega
    -- Compute `((kBallMat k D).mulVec y) u` and `((kBallMat k D).transpose.mulVec y) u` for ALL `1 ≤ k ≤ q`!
    have hkBall_y : ∀ k : ℕ, 1 ≤ k → k ≤ q → ∀ u,
        ((kBallMat k D).mulVec y) u = (k : ℝ) * (((m : ℝ) + (a (e.symm u).1 : ℝ) / (s (e.symm u).1 : ℝ)) / (L : ℝ)) ∧
        ((kBallMat k D).transpose.mulVec y) u = (k : ℝ) * (((m : ℝ) + (a (e.symm u).1 : ℝ) / (s (e.symm u).1 : ℝ)) / (L : ℝ)) := by
      intro k hk1 hkq u
      set r0 := (e.symm u).1
      set x0 := (e.symm u).2
      have hka_lt : k * a r0 < s r0 := by
        rcases ha r0 with ha0 | hqa
        · rw [ha0, mul_zero]; exact hs r0
        · have : k * a r0 ≤ q * a r0 := Nat.mul_le_mul_right _ hkq; omega
      have hkm_lt : k * m < L := by dsimp [L]; nlinarith
      constructor
      · -- Forward `((kBallMat k D).mulVec y) u`
        simp only [Matrix.mulVec, dotProduct, kBallMat, Matrix.of_apply]
        rw [hsum_fiber]
        have hblk : ∀ r : Fin L,
            (∑ x : Fin (s r), (if D.cumBall k u (e ⟨r, x⟩) = true then (1 : ℝ) else 0) * y (e ⟨r, x⟩)) =
              if r = r0 then ((k * a r0 : ℕ) : ℝ) / ((L : ℝ) * (s r0 : ℝ))
              else if ∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ (r0.val + c) % L = r.val then 1 / (L : ℝ)
              else 0 := fun r => by
          by_cases hrr : r = r0
          · subst hrr
            simp only [↓reduceIte, y, Equiv.symm_apply_apply]
            have hpt : ∀ x : Fin (s r0),
                (if D.cumBall k u (e ⟨r0, x⟩) = true then (1 : ℝ) else 0) * (1 / ((L : ℝ) * (s r0 : ℝ))) =
                if (∃ d : ℕ, 1 ≤ d ∧ d ≤ k * a r0 ∧ (x0.val + d) % s r0 = x.val) then 1 / ((L : ℝ) * (s r0 : ℝ)) else 0 := fun x => by
              have hiff' : D.cumBall k u (e ⟨r0, x⟩) = true ↔
                  ∃ d : ℕ, 1 ≤ d ∧ d ≤ k * a r0 ∧ (x0.val + d) % s r0 = x.val := by
                rw [hcumBall_iff k hk1 hkq u (e ⟨r0, x⟩), Equiv.symm_apply_apply]
                exact ⟨by rintro (⟨_, h⟩ | ⟨hne, _⟩); exact h; exact absurd rfl hne, fun h => Or.inl ⟨rfl, h⟩⟩
              by_cases hc : D.cumBall k u (e ⟨r0, x⟩) = true
              · rw [ite_eq_left hc, ite_eq_left (hiff'.mp hc), one_mul]
              · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff'.mpr h)), zero_mul]
            rw [Finset.sum_congr rfl fun x _ => hpt x, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              (hcirc_cnt (s r0) (k * a r0) (hs r0) hka_lt x0).1]
            ring
          · simp only [hrr, ↓reduceIte, y, Equiv.symm_apply_apply]
            by_cases hex : ∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ (r0.val + c) % L = r.val
            · simp only [hex, ↓reduceIte]
              have hall : ∀ x : Fin (s r), D.cumBall k u (e ⟨r, x⟩) = true := fun x =>
                (hcumBall_iff k hk1 hkq u (e ⟨r, x⟩)).mpr (Or.inr ⟨by simpa [r0] using Ne.symm hrr, by simpa [r0] using hex⟩)
              simp only [hall, ↓reduceIte, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hsne := (hs_posR r).ne'; field_simp [hL_pos.ne', hsne]; rfl
            · simp only [hex, ↓reduceIte]
              refine Finset.sum_eq_zero fun x _ => ?_
              have hno : D.cumBall k u (e ⟨r, x⟩) ≠ true := fun hc => by
                rcases (hcumBall_iff k hk1 hkq u (e ⟨r, x⟩)).mp hc with ⟨heq, _⟩ | ⟨_, hex'⟩
                · exact hrr (by simpa [r0] using heq.symm)
                · exact hex (by simpa [r0] using hex')
              rw [ite_eq_right hno, zero_mul]
        simp_rw [hblk]
        have hsplit : (∑ r : Fin L, if r = r0 then ((k * a r0 : ℕ) : ℝ) / ((L : ℝ) * (s r0 : ℝ))
              else if ∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ (r0.val + c) % L = r.val then 1 / (L : ℝ) else 0) =
            ((k * a r0 : ℕ) : ℝ) / ((L : ℝ) * (s r0 : ℝ)) +
            ∑ r : Fin L, if ∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ (r0.val + c) % L = r.val then 1 / (L : ℝ) else 0 := by
          have hno0 : ¬∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ (r0.val + c) % L = r0.val := by
            rintro ⟨c, hc1, hck, hm⟩
            have hr0 := r0.isLt
            by_cases hlt : r0.val + c < L
            · rw [Nat.mod_eq_of_lt hlt] at hm; omega
            · have hsub : (r0.val + c) % L = r0.val + c - L := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          have hpt : ∀ r : Fin L,
              (if r = r0 then ((k * a r0 : ℕ) : ℝ) / ((L : ℝ) * (s r0 : ℝ))
                else if ∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ (r0.val + c) % L = r.val then 1 / (L : ℝ) else 0) =
              (if r = r0 then ((k * a r0 : ℕ) : ℝ) / ((L : ℝ) * (s r0 : ℝ)) else 0) +
              (if ∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ (r0.val + c) % L = r.val then 1 / (L : ℝ) else 0) := fun r => by
            by_cases hrr : r = r0
            · subst hrr; simp [hno0]
            · simp [hrr]
          simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, (hcirc_cnt L (k * m) (by dsimp [L]; omega) hkm_lt r0).1]
        push_cast; have hsne := (hs_posR r0).ne'; field_simp [hL_pos.ne', hsne]; ring
      · -- Reverse `((kBallMat k D).transpose.mulVec y) u`
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, kBallMat, Matrix.of_apply]
        rw [hsum_fiber]
        have hblk : ∀ r : Fin L,
            (∑ x : Fin (s r), (if D.cumBall k (e ⟨r, x⟩) u = true then (1 : ℝ) else 0) * y (e ⟨r, x⟩)) =
              if r = r0 then ((k * a r0 : ℕ) : ℝ) / ((L : ℝ) * (s r0 : ℝ))
              else if ∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ (r.val + c) % L = r0.val then 1 / (L : ℝ)
              else 0 := fun r => by
          by_cases hrr : r = r0
          · subst hrr
            simp only [↓reduceIte, y, Equiv.symm_apply_apply]
            have hpt : ∀ x : Fin (s r0),
                (if D.cumBall k (e ⟨r0, x⟩) u = true then (1 : ℝ) else 0) * (1 / ((L : ℝ) * (s r0 : ℝ))) =
                if (∃ d : ℕ, 1 ≤ d ∧ d ≤ k * a r0 ∧ (x.val + d) % s r0 = x0.val) then 1 / ((L : ℝ) * (s r0 : ℝ)) else 0 := fun x => by
              have hiff' : D.cumBall k (e ⟨r0, x⟩) u = true ↔
                  ∃ d : ℕ, 1 ≤ d ∧ d ≤ k * a r0 ∧ (x.val + d) % s r0 = x0.val := by
                rw [hcumBall_iff k hk1 hkq (e ⟨r0, x⟩) u, Equiv.symm_apply_apply]
                exact ⟨by rintro (⟨_, h⟩ | ⟨hne, _⟩); exact h; exact absurd rfl hne, fun h => Or.inl ⟨rfl, h⟩⟩
              by_cases hc : D.cumBall k (e ⟨r0, x⟩) u = true
              · rw [ite_eq_left hc, ite_eq_left (hiff'.mp hc), one_mul]
              · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff'.mpr h)), zero_mul]
            rw [Finset.sum_congr rfl fun x _ => hpt x, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              (hcirc_cnt (s r0) (k * a r0) (hs r0) hka_lt x0).2]
            ring
          · simp only [hrr, ↓reduceIte, y, Equiv.symm_apply_apply]
            by_cases hex : ∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ (r.val + c) % L = r0.val
            · simp only [hex, ↓reduceIte]
              have hall : ∀ x : Fin (s r), D.cumBall k (e ⟨r, x⟩) u = true := fun x =>
                (hcumBall_iff k hk1 hkq (e ⟨r, x⟩) u).mpr (Or.inr ⟨by simpa [r0] using hrr, by simpa [r0] using hex⟩)
              simp only [hall, ↓reduceIte, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hsne := (hs_posR r).ne'; field_simp [hL_pos.ne', hsne]; rfl
            · simp only [hex, ↓reduceIte]
              refine Finset.sum_eq_zero fun x _ => ?_
              have hno : D.cumBall k (e ⟨r, x⟩) u ≠ true := fun hc => by
                rcases (hcumBall_iff k hk1 hkq (e ⟨r, x⟩) u).mp hc with ⟨heq, _⟩ | ⟨_, hex'⟩
                · exact hrr (by simpa [r0] using heq)
                · exact hex (by simpa [r0] using hex')
              rw [ite_eq_right hno, zero_mul]
        simp_rw [hblk]
        have hsplit : (∑ r : Fin L, if r = r0 then ((k * a r0 : ℕ) : ℝ) / ((L : ℝ) * (s r0 : ℝ))
              else if ∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ (r.val + c) % L = r0.val then 1 / (L : ℝ) else 0) =
            ((k * a r0 : ℕ) : ℝ) / ((L : ℝ) * (s r0 : ℝ)) +
            ∑ r : Fin L, if ∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ (r.val + c) % L = r0.val then 1 / (L : ℝ) else 0 := by
          have hno0 : ¬∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ (r0.val + c) % L = r0.val := by
            rintro ⟨c, hc1, hck, hm⟩
            have hr0 := r0.isLt
            by_cases hlt : r0.val + c < L
            · rw [Nat.mod_eq_of_lt hlt] at hm; omega
            · have hsub : (r0.val + c) % L = r0.val + c - L := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          have hpt : ∀ r : Fin L,
              (if r = r0 then ((k * a r0 : ℕ) : ℝ) / ((L : ℝ) * (s r0 : ℝ))
                else if ∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ (r.val + c) % L = r0.val then 1 / (L : ℝ) else 0) =
              (if r = r0 then ((k * a r0 : ℕ) : ℝ) / ((L : ℝ) * (s r0 : ℝ)) else 0) +
              (if ∃ c : ℕ, 1 ≤ c ∧ c ≤ k * m ∧ (r.val + c) % L = r0.val then 1 / (L : ℝ) else 0) := fun r => by
            by_cases hrr : r = r0
            · subst hrr; simp [hno0]
            · simp [hrr]
          simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, (hcirc_cnt L (k * m) (by dsimp [L]; omega) hkm_lt r0).2]
        push_cast; have hsne := (hs_posR r0).ne'; field_simp [hL_pos.ne', hsne]; ring
    have hadj_eq_k1 : kBallMat 1 D = D.adjMat := by
      ext u v; simp only [kBallMat, OrientedDigraph.adjMat, Matrix.of_apply]
      have h1 : D.cumBall 1 u v = true ↔ D.adj u v = true := by
        rw [D.cumBall_eq_true_iff]
        constructor
        · rintro ⟨t, h1, h2, hw⟩
          have ht : t = 1 := by omega
          subst ht; obtain ⟨z, huz, hzv⟩ := hw; change z = v at hzv; rwa [← hzv]
        · intro h; exact ⟨1, le_rfl, le_rfl, v, h, rfl⟩
      by_cases h : D.adj u v = true
      · rw [ite_eq_left (h1.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hc => h (h1.mp hc)), ite_eq_right h]
    have hA_y : ∀ u, (D.adjMat.mulVec y) u = ((m : ℝ) + (a (e.symm u).1 : ℝ) / (s (e.symm u).1 : ℝ)) / (L : ℝ) ∧
        (D.adjMat.transpose.mulVec y) u = ((m : ℝ) + (a (e.symm u).1 : ℝ) / (s (e.symm u).1 : ℝ)) / (L : ℝ) := fun u => by
      have h1 := hkBall_y 1 le_rfl (by omega) u
      rw [hadj_eq_k1, Nat.cast_one, one_mul] at h1
      exact h1
    refine ⟨hqfree, hy_pos, hy_sum, hA_y, fun k hk1 hkq => ⟨fun u => ?_, fun w => ?_⟩⟩
    · have hk := hkBall_y k hk1 hkq u
      rw [(hA_y u).1]
      exact hk
    · -- Weighted orbit-neutral zero-deficit identity `∑ v, y v * (|B_k^-(v)|_w - k d_w^+(v)) = 0`!
      have h1 : ∑ v, y v * (∑ u, if D.cumBall k u v = true then w u else 0) =
          ∑ u, w u * ((kBallMat k D).mulVec y u) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Matrix.mulVec, dotProduct, kBallMat, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have h2 : ∑ v, y v * ((k : ℝ) * ∑ u, if D.adj v u = true then w u else 0) =
          ∑ u, w u * ((k : ℝ) * (D.adjMat.transpose.mulVec y u)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, OrientedDigraph.adjMat, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [(hkBall_y k hk1 hkq u).1, (hA_y u).2]; ring

/-- **Theorem `V76-4` (Quantitative Analytic Sawtooth Immunity of `q = 3, β = 0` Stationary Entropy `H(π)`):**
    1. **1-Line Unit-Circle Nonvanishing (ALL `k ≥ 1`, ALL `θ ∈ (0, 2π)`):**
       `|1 + 3 ∑_{t=1}^k e^{i t θ}| > (2 / 3) sin(θ / 2) > 0`.
    2. **Explicit First-Order Linear Cushion & `D_KL ≤ χ²`:**
       For any zero-sum perturbation `x` and slack `δ ≥ 0` with Parseval lower bound `‖Px‖_2 ≥ c_min ‖x‖_2`
       and `3 d - 1 ≤ (1 / L) (Px)_r - δ_r`, we have
       `log(1 / (3 d)) ≥ 1 - 3 d ≥ (c_min / (6 L²)) ‖x‖_2 + (1 / (2 L)) ‖δ‖_2`,
       while `D_KL(π ‖ s) ≤ χ²(π ‖ s) = ∑ (π_r - s_r)² / s_r` (strictly second-order!).
    3. **Doubly-Regular Substitution Entropy Closure (`q = 3, β = 0`):**
       If `H(π_H) ≥ log(3 d_H + 1)` and `m ≥ 3 d_G + 1`, then the lifted stationary distribution
       `π_{H[G]}(a, i) = π_H(a) / m` satisfies `H(π_{H[G]}) = H(π_H) + log m ≥ log(3 (m d_H + d_G) + 1)`! -/
theorem q3_beta0_unitCircle_nonvanishing_cushion_and_subst :
    -- (1) Unit-circle nonvanishing of `P_k(z) = 1 + 3 ∑_{t=1}^k z^t`
    (∀ (k : ℕ) (θ : ℝ), 1 ≤ k → 0 < θ → θ < 2 * Real.pi →
      (2 / 3 : ℝ) * Real.sin (θ / 2) <
        ‖(1 : ℂ) + 3 * ∑ t ∈ Finset.Icc 1 k, Complex.exp ((((t : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖) ∧
    -- (2) First-order linear cushion + `log(1/(3d)) ≥ 1 - 3d` + `D_KL(π ‖ s) ≤ χ²(π ‖ s)`
    (∀ (L : ℕ), 1 ≤ L → ∀ (x Px δ : Fin L → ℝ) (cmin d : ℝ),
      0 < cmin → 0 < d →
      (∑ r, Px r = 0) → (∀ r, 0 ≤ δ r) →
      (∀ r, 3 * d - 1 ≤ (1 / (L : ℝ)) * Px r - δ r) →
      (cmin * Real.sqrt (∑ r, (x r) ^ 2) ≤ Real.sqrt (∑ r, (Px r) ^ 2)) →
      (1 - 3 * d ≤ Real.log (1 / (3 * d))) ∧
      ((cmin / (6 * (L : ℝ) ^ 2)) * Real.sqrt (∑ r, (x r) ^ 2) +
        (1 / (2 * (L : ℝ))) * Real.sqrt (∑ r, (δ r) ^ 2) ≤ 1 - 3 * d)) ∧
    (∀ (L : ℕ) (π s : Fin L → ℝ),
      (∀ r, 0 < π r) → (∀ r, 0 < s r) → (∑ r, π r = 1) → (∑ r, s r = 1) →
      ∑ r, π r * Real.log (π r / s r) ≤ ∑ r, (π r - s r) ^ 2 / s r) ∧
    -- (3) Doubly-regular substitution entropy closure
    (∀ (L m : ℕ) (dH dG : ℝ) (πH : Fin L → ℝ),
      1 ≤ m → 0 ≤ dH → 0 ≤ dG → 3 * dG + 1 ≤ (m : ℝ) →
      (∀ a, 0 < πH a) → (∑ a, πH a = 1) →
      Real.log (3 * dH + 1) ≤ -(∑ a, πH a * Real.log (πH a)) →
      (-(∑ p : Fin L × Fin m, (πH p.1 / (m : ℝ)) * Real.log (πH p.1 / (m : ℝ))) =
        -(∑ a, πH a * Real.log (πH a)) + Real.log (m : ℝ)) ∧
      Real.log (3 * ((m : ℝ) * dH + dG) + 1) ≤
        -(∑ p : Fin L × Fin m, (πH p.1 / (m : ℝ)) * Real.log (πH p.1 / (m : ℝ)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (1): Unit-circle nonvanishing
    intro k θ hk hθ0 hθ2pi
    let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hpow : ∀ t : ℕ, Complex.exp ((((t : ℝ) * θ : ℝ) : ℂ) * Complex.I) = z ^ t := fun t => by
      dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    have hgeom : (1 - z) * ((1 : ℂ) + 3 * ∑ t ∈ Finset.Icc 1 k, z ^ t) = 1 + 2 * z - 3 * z ^ (k + 1) := by
      clear hk
      induction k with
      | zero => simp; ring
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hIcc, Finset.sum_insert hnot]
        linear_combination ih
    have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcos_eq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 : θ = 2 * (θ / 2) := by ring
      conv_lhs => rw [h2, Real.cos_two_mul']
      have := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have h1mz_sq : ‖1 - z‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (1 - z).re = 1 - Real.cos θ := by
        simp [z, Complex.exp_ofReal_mul_I_re]
      have him : (1 - z).im = -Real.sin θ := by
        simp [z, Complex.exp_ofReal_mul_I_im]
      rw [hre, him]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    have h1mz : ‖1 - z‖ = 2 * Real.sin (θ / 2) := by
      have hnn : 0 ≤ ‖1 - z‖ := norm_nonneg _
      nlinarith
    have h1p2z_sq : ‖1 + 2 * z‖ ^ 2 = 9 - 8 * Real.sin (θ / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (1 + 2 * z).re = 1 + 2 * Real.cos θ := by
        simp [z, Complex.exp_ofReal_mul_I_re]
      have him : (1 + 2 * z).im = 2 * Real.sin θ := by
        simp [z, Complex.exp_ofReal_mul_I_im]
      rw [hre, him]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    have h1p2z_lt3 : ‖1 + 2 * z‖ < 3 := by
      have hnn : 0 ≤ ‖1 + 2 * z‖ := norm_nonneg _
      nlinarith
    have hrev : 3 - ‖1 + 2 * z‖ ≤ ‖1 + 2 * z - 3 * z ^ (k + 1)‖ := by
      have h3 : ‖(3 : ℂ) * z ^ (k + 1)‖ = 3 := by
        rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one]; norm_num
      have htri := norm_sub_norm_le ((3 : ℂ) * z ^ (k + 1)) (1 + 2 * z)
      rw [h3, norm_sub_rev] at htri
      exact htri
    have hgap : (4 / 3 : ℝ) * Real.sin (θ / 2) ^ 2 < 3 - ‖1 + 2 * z‖ := by
      have hprod : (3 - ‖1 + 2 * z‖) * (3 + ‖1 + 2 * z‖) = 8 * Real.sin (θ / 2) ^ 2 := by nlinarith
      have hsum_lt6 : 3 + ‖1 + 2 * z‖ < 6 := by linarith
      have hsum_pos : 0 < 3 + ‖1 + 2 * z‖ := by linarith [norm_nonneg (1 + 2 * z)]
      nlinarith
    have hmul_eq : ‖1 - z‖ * ‖(1 : ℂ) + 3 * ∑ t ∈ Finset.Icc 1 k, z ^ t‖ = ‖1 + 2 * z - 3 * z ^ (k + 1)‖ := by
      rw [← norm_mul, hgeom]
    rw [h1mz] at hmul_eq
    nlinarith
  · -- Part (2a): First-order linear cushion
    intro L hL x Px δ cmin d hcmin hd hPx0 hδnn hmin hPars
    have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    constructor
    · have hlog := Real.log_le_sub_one_of_pos (show 0 < 3 * d by linarith)
      rw [Real.log_div one_ne_zero (by linarith : (3 * d) ≠ 0), Real.log_one, zero_sub]
      linarith
    · let v : Fin L → ℝ := fun r => (1 / (L : ℝ)) * Px r - δ r
      have hv_ge : ∀ r, 3 * d - 1 ≤ v r := hmin
      have hsum_v : ∑ r, v r = -(∑ r, δ r) := by
        simp only [v, Finset.sum_sub_distrib, ← Finset.mul_sum, hPx0, mul_zero, zero_sub]
      -- Bound 1: `1 - 3d ≥ (1 / L) * ‖δ‖_2`
      have hb1 : (1 / (L : ℝ)) * Real.sqrt (∑ r, (δ r) ^ 2) ≤ 1 - 3 * d := by
        have havg : (L : ℝ) * (3 * d - 1) ≤ -(∑ r, δ r) := by
          rw [← hsum_v]
          calc (L : ℝ) * (3 * d - 1) = ∑ _r : Fin L, (3 * d - 1) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ∑ r : Fin L, v r := Finset.sum_le_sum fun r _ => hv_ge r
        have hl2_le_l1 : Real.sqrt (∑ r, (δ r) ^ 2) ≤ ∑ r, δ r := by
          have hsq : ∑ r, (δ r) ^ 2 ≤ (∑ r, δ r) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_le_sum fun r _ => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hδnn j) (Finset.mem_univ r)) (hδnn r)
          exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun r _ => hδnn r, hsq⟩
        have h1 : (1 / (L : ℝ)) * (∑ r, δ r) ≤ 1 - 3 * d := by
          rw [one_div, inv_mul_le_iff₀ hLR]; linarith
        have h2 : (1 / (L : ℝ)) * Real.sqrt (∑ r, (δ r) ^ 2) ≤ (1 / (L : ℝ)) * (∑ r, δ r) :=
          mul_le_mul_of_nonneg_left hl2_le_l1 (by positivity)
        linarith
      -- Bound 2: `1 - 3d ≥ (1 / (2 L)) * ‖v‖_2` (from `∑ v ≤ 0`)
      have hb2_v : (1 / (2 * (L : ℝ))) * Real.sqrt (∑ r, (v r) ^ 2) ≤ 1 - 3 * d := by
        have hsum_v_le0 : ∑ r, v r ≤ 0 := by
          rw [hsum_v]; linarith [Finset.sum_nonneg (s := Finset.univ) fun r _ => hδnn r]
        have hneg_ge : (∑ r, |v r|) ≤ 2 * ∑ r, max (-v r) 0 := by
          have hpt : ∀ r, |v r| + v r = 2 * max (v r) 0 := fun r => by
            rcases le_total 0 (v r) with h | h
            · rw [abs_of_nonneg h, max_eq_left h]; ring
            · rw [abs_of_nonpos h, max_eq_right h]; ring
          have hpt2 : ∀ r, |v r| - v r = 2 * max (-v r) 0 := fun r => by
            rcases le_total 0 (v r) with h | h
            · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
            · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
          have hs := Finset.sum_congr rfl fun r (_ : r ∈ Finset.univ) => hpt2 r
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
          linarith
        have hmax_le : ∑ r, max (-v r) 0 ≤ (L : ℝ) * (1 - 3 * d) := by
          have h1d : 0 ≤ 1 - 3 * d := le_trans (by positivity) hb1
          calc ∑ r, max (-v r) 0 ≤ ∑ _r : Fin L, (1 - 3 * d) := Finset.sum_le_sum fun r _ =>
                max_le (by linarith [hv_ge r]) h1d
            _ = (L : ℝ) * (1 - 3 * d) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hl2_le_l1 : Real.sqrt (∑ r, (v r) ^ 2) ≤ ∑ r, |v r| := by
          have hsq : ∑ r, (v r) ^ 2 ≤ (∑ r, |v r|) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_le_sum fun r _ => ?_
            rw [← sq_abs, sq]
            exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ r)) (abs_nonneg _)
          exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun r _ => abs_nonneg _, hsq⟩
        rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 * (L : ℝ))]
        linarith
      -- Triangle inequality `‖(1/L) Px‖_2 ≤ ‖v‖_2 + ‖δ‖_2`!
      have htri : (1 / (L : ℝ)) * Real.sqrt (∑ r, (Px r) ^ 2) ≤
          Real.sqrt (∑ r, (v r) ^ 2) + Real.sqrt (∑ r, (δ r) ^ 2) := by
        have hcs : ∑ r, v r * δ r ≤ Real.sqrt (∑ r, (v r) ^ 2) * Real.sqrt (∑ r, (δ r) ^ 2) := by
          have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v δ
          have h1 : Real.sqrt ((∑ r, v r * δ r) ^ 2) ≤ Real.sqrt ((∑ r, (v r) ^ 2) * (∑ r, (δ r) ^ 2)) :=
            Real.sqrt_le_sqrt hcs_sq
          rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq_eq_abs] at h1
          exact (le_abs_self _).trans h1
        have hexp : ∑ r, ((1 / (L : ℝ)) * Px r) ^ 2 = ∑ r, (v r) ^ 2 + 2 * ∑ r, v r * δ r + ∑ r, (δ r) ^ 2 := by
          have hpt : ∀ r, ((1 / (L : ℝ)) * Px r) ^ 2 = (v r) ^ 2 + 2 * (v r * δ r) + (δ r) ^ 2 := fun r => by
            dsimp only [v]; ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsq : ∑ r, ((1 / (L : ℝ)) * Px r) ^ 2 ≤ (Real.sqrt (∑ r, (v r) ^ 2) + Real.sqrt (∑ r, (δ r) ^ 2)) ^ 2 := by
          rw [hexp, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          linarith
        have hLHS : (1 / (L : ℝ)) * Real.sqrt (∑ r, (Px r) ^ 2) = Real.sqrt (∑ r, ((1 / (L : ℝ)) * Px r) ^ 2) := by
          have hfact : ∑ r, ((1 / (L : ℝ)) * Px r) ^ 2 = (1 / (L : ℝ)) ^ 2 * ∑ r, (Px r) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
          rw [hfact, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        rw [hLHS]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      -- Combine `(2/3) * hb1 + (1/3) * hb2_v`!
      have hb2_x : (cmin / (2 * (L : ℝ) ^ 2)) * Real.sqrt (∑ r, (x r) ^ 2) -
          (1 / (2 * (L : ℝ))) * Real.sqrt (∑ r, (δ r) ^ 2) ≤ 1 - 3 * d := by
        have h1 : (cmin / (L : ℝ)) * Real.sqrt (∑ r, (x r) ^ 2) ≤ (1 / (L : ℝ)) * Real.sqrt (∑ r, (Px r) ^ 2) := by
          have := mul_le_mul_of_nonneg_left hPars (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))
          have heq : (cmin / (L : ℝ)) * Real.sqrt (∑ r, (x r) ^ 2) =
              (1 / (L : ℝ)) * (cmin * Real.sqrt (∑ r, (x r) ^ 2)) := by ring
          linarith
        have h2 : (cmin / (L : ℝ)) * Real.sqrt (∑ r, (x r) ^ 2) - Real.sqrt (∑ r, (δ r) ^ 2) ≤
            Real.sqrt (∑ r, (v r) ^ 2) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (2 * (L : ℝ)))
        have hrew : (1 / (2 * (L : ℝ))) * ((cmin / (L : ℝ)) * Real.sqrt (∑ r, (x r) ^ 2) - Real.sqrt (∑ r, (δ r) ^ 2)) =
            (cmin / (2 * (L : ℝ) ^ 2)) * Real.sqrt (∑ r, (x r) ^ 2) - (1 / (2 * (L : ℝ))) * Real.sqrt (∑ r, (δ r) ^ 2) := by
          field_simp [hLR.ne']
        linarith
      have hcomb : (2 / 3 : ℝ) * ((1 / (L : ℝ)) * Real.sqrt (∑ r, (δ r) ^ 2)) +
          (1 / 3 : ℝ) * ((cmin / (2 * (L : ℝ) ^ 2)) * Real.sqrt (∑ r, (x r) ^ 2) -
            (1 / (2 * (L : ℝ))) * Real.sqrt (∑ r, (δ r) ^ 2)) ≤ 1 - 3 * d := by linarith
      have hrew : (2 / 3 : ℝ) * ((1 / (L : ℝ)) * Real.sqrt (∑ r, (δ r) ^ 2)) +
          (1 / 3 : ℝ) * ((cmin / (2 * (L : ℝ) ^ 2)) * Real.sqrt (∑ r, (x r) ^ 2) -
            (1 / (2 * (L : ℝ))) * Real.sqrt (∑ r, (δ r) ^ 2)) =
          (cmin / (6 * (L : ℝ) ^ 2)) * Real.sqrt (∑ r, (x r) ^ 2) +
            (1 / (2 * (L : ℝ))) * Real.sqrt (∑ r, (δ r) ^ 2) := by ring
      linarith
  · -- Part (2b): `D_KL(π ‖ s) ≤ χ²(π ‖ s)`
    intro L π s hπ hs hπ1 hs1
    have hpt : ∀ r, π r * Real.log (π r / s r) ≤ π r * (π r / s r - 1) := fun r =>
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hπ r) (hs r))) (hπ r).le
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r
    have heq : ∑ r, π r * (π r / s r - 1) = ∑ r, (π r - s r) ^ 2 / s r := by
      have hdiff : ∑ r, (π r - s r) ^ 2 / s r - ∑ r, π r * (π r / s r - 1) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ r, (π r - s r) ^ 2 / s r - π r * (π r / s r - 1) = s r - π r := fun r => by
          field_simp [(hs r).ne']; ring
        simp_rw [hterm, Finset.sum_sub_distrib, hs1, hπ1, sub_self]
      linarith
    linarith
  · -- Part (3): Doubly-regular substitution entropy closure
    intro L m dH dG πH hm hdH hdG hm_ge hπH hπH1 hEnt
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsplit : -(∑ p : Fin L × Fin m, (πH p.1 / (m : ℝ)) * Real.log (πH p.1 / (m : ℝ))) =
        -(∑ a : Fin L, πH a * Real.log (πH a)) + Real.log (m : ℝ) := by
      rw [Fintype.sum_prod_type]
      have hblk : ∀ a : Fin L, ∑ _i : Fin m, (πH a / (m : ℝ)) * Real.log (πH a / (m : ℝ)) =
          πH a * Real.log (πH a) - πH a * Real.log (m : ℝ) := fun a => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.log_div (hπH a).ne' hmR.ne']
        field_simp [hmR.ne']
      simp_rw [hblk, Finset.sum_sub_distrib, ← Finset.sum_mul, hπH1, one_mul]; ring
    refine ⟨hsplit, ?_⟩
    rw [hsplit]
    have hlog_add : Real.log (3 * dH + 1) + Real.log (m : ℝ) = Real.log ((3 * dH + 1) * (m : ℝ)) :=
      (Real.log_mul (by linarith) hmR.ne').symm
    have hineq : Real.log (3 * ((m : ℝ) * dH + dG) + 1) ≤ Real.log ((3 * dH + 1) * (m : ℝ)) :=
      Real.log_le_log (by nlinarith) (by nlinarith)
    linarith

/-- **Elementary Zero-Calculus Motzkin–Straus Clique Bound on Oriented Digraphs (`V76` Thm 5C Lemma):**
    For ANY oriented digraph `H : OrientedDigraph m` whose underlying undirected graph has clique
    number `≤ k` (`1 ≤ k`, i.e., no `(k + 1)`-vertex tournament), and ANY nonnegative vector `u ≥ 0`:
    `∑_{x → y} u_x u_y ≤ ((k - 1) / (2 k)) * (∑_x u_x)²`!
    *(Proved in 30 lines by elementary support-size induction & linear simplex shifting — zero compactness!)* -/
theorem motzkinStraus_oriented_clique_bound {m k : ℕ} (hk : 1 ≤ k) (H : OrientedDigraph m)
    (hclique : ∀ S : Finset (Fin m),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.adj x y = true ∨ H.adj y x = true) → S.card ≤ k) :
    ∀ u : Fin m → ℝ, (∀ x, 0 ≤ u x) →
      (∑ x : Fin m, ∑ y : Fin m, if H.adj x y = true then u x * u y else 0) ≤
        (((k : ℝ) - 1) / (2 * (k : ℝ))) * (∑ x : Fin m, u x) ^ 2 := by
  let Q (u : Fin m → ℝ) : ℝ := ∑ x : Fin m, ∑ y : Fin m, if H.adj x y = true then u x * u y else 0
  let supp (u : Fin m → ℝ) : Finset (Fin m) := Finset.univ.filter fun x => 0 < u x
  suffices hind : ∀ r : ℕ, ∀ u : Fin m → ℝ, (∀ x, 0 ≤ u x) → (supp u).card = r →
      Q u ≤ (((k : ℝ) - 1) / (2 * (k : ℝ))) * (∑ x : Fin m, u x) ^ 2 by
    intro u hu; exact hind (supp u).card u hu rfl
  intro r; induction r using Nat.strong_induction_on with
  | h r ih =>
    intro u hu hcard
    have hzero_out : ∀ x, x ∉ supp u → u x = 0 := fun x hx => by
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      exact le_antisymm hx (hu x)
    by_cases hcl : ∀ x ∈ supp u, ∀ y ∈ supp u, x ≠ y → H.adj x y = true ∨ H.adj y x = true
    · -- Base case: `supp u` is a clique, so `|supp u| ≤ k`!
      by_cases hr0 : r = 0
      · have hu0 : ∀ x, u x = 0 := fun x => hzero_out x (by
          have : supp u = ∅ := Finset.card_eq_zero.mp (by omega); rw [this]; exact Finset.notMem_empty _)
        simp only [Q, hu0, mul_zero, ite_self, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, le_refl]
      · have hr_pos : 0 < r := by omega
        have hr_le_k : r ≤ k := hcard ▸ hclique (supp u) hcl
        have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
        have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have h2Q_le : 2 * Q u ≤ (∑ x ∈ supp u, u x) ^ 2 - ∑ x ∈ supp u, (u x) ^ 2 := by
          have hQ_supp : Q u = ∑ x ∈ supp u, ∑ y ∈ supp u, if H.adj x y = true then u x * u y else 0 := by
            dsimp only [Q]
            rw [← Finset.sum_subset (Finset.subset_univ (supp u)) (fun x _ hx => Finset.sum_eq_zero fun y _ => by
              rw [hzero_out x hx]; simp)]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ (supp u)) (fun y _ hy => by rw [hzero_out y hy]; simp)]
          rw [hQ_supp, two_mul]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          have hsum_le : (∑ x ∈ supp u, ((∑ y ∈ supp u, if H.adj x y = true then u x * u y else 0) +
              (∑ y ∈ supp u, if H.adj y x = true then u y * u x else 0))) ≤
              ∑ x ∈ supp u, ∑ y ∈ supp u, if x ≠ y then u x * u y else 0 := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun y _ => ?_
            by_cases hxy : x = y
            · subst hxy; simp [H.irrefl]
            · by_cases hab : H.adj x y = true
              · simp [hxy, hab, H.antisymm x y hab]
              · by_cases hba : H.adj y x = true
                · simp [hxy, hab, hba, mul_comm]
                · simp [hxy, hab, hba]; exact mul_nonneg (hu x) (hu y)
          have hdiag : (∑ x ∈ supp u, ∑ y ∈ supp u, if x ≠ y then u x * u y else 0) =
              (∑ x ∈ supp u, u x) ^ 2 - ∑ x ∈ supp u, (u x) ^ 2 := by
            have h1 : ∀ x ∈ supp u, (∑ y ∈ supp u, if x ≠ y then u x * u y else 0) =
                (∑ y ∈ supp u, u x * u y) - (u x) ^ 2 := fun x hx => by
              have hsp : (∑ y ∈ supp u, u x * u y) = (∑ y ∈ supp u, if x ≠ y then u x * u y else 0) +
                  (∑ y ∈ supp u, if x = y then u x * u y else 0) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun y _ => by by_cases h : x = y <;> simp [h]
              have hd : (∑ y ∈ supp u, if x = y then u x * u y else 0) = (u x) ^ 2 := by
                rw [Finset.sum_eq_single x]
                · simp [sq]
                · intro y _ hy; simp [hy.symm]
                · intro h; exact absurd hx h
              linarith
            rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
            have hsq : (∑ x ∈ supp u, ∑ y ∈ supp u, u x * u y) = (∑ x ∈ supp u, u x) ^ 2 := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
            rw [hsq]
          linarith
        have hcs : (∑ x ∈ supp u, u x) ^ 2 ≤ (r : ℝ) * ∑ x ∈ supp u, (u x) ^ 2 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (supp u) (fun _ => (1 : ℝ)) u
          simp only [one_mul, one_pow, Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at h
          exact h
        have hsum_eq : ∑ x ∈ supp u, u x = ∑ x : Fin m, u x :=
          Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hzero_out x hx
        rw [hsum_eq] at h2Q_le hcs
        have hr_le_kR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_le_k
        have hratio : (1 - 1 / (r : ℝ)) ≤ ((k : ℝ) - 1) / (k : ℝ) := by
          rw [sub_div, div_self hkR.ne', sub_le_sub_iff_left]
          exact one_div_le_one_div_of_le hrR hr_le_kR
        have hstep : 2 * Q u ≤ (1 - 1 / (r : ℝ)) * (∑ x : Fin m, u x) ^ 2 := by
          have : (∑ x : Fin m, u x) ^ 2 / (r : ℝ) ≤ ∑ x ∈ supp u, (u x) ^ 2 := (div_le_iff₀ hrR).mpr (by linarith)
          have hrew : (1 - 1 / (r : ℝ)) * (∑ x : Fin m, u x) ^ 2 = (∑ x : Fin m, u x) ^ 2 - (∑ x : Fin m, u x) ^ 2 / (r : ℝ) := by ring
          linarith
        have hstep2 : (1 - 1 / (r : ℝ)) * (∑ x : Fin m, u x) ^ 2 ≤ (((k : ℝ) - 1) / (k : ℝ)) * (∑ x : Fin m, u x) ^ 2 :=
          mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
        have hrew2 : (((k : ℝ) - 1) / (2 * (k : ℝ))) * (∑ x : Fin m, u x) ^ 2 =
            (1 / 2) * ((((k : ℝ) - 1) / (k : ℝ)) * (∑ x : Fin m, u x) ^ 2) := by ring
        linarith
    · -- Non-edge `a, b ∈ supp u` (`a ≠ b`, `¬a→b ∧ ¬b→a`): linear shift drops `|supp u|` by 1!
      push Not at hcl
      obtain ⟨a, haS, b, hbS, hab, hnoab, hnoba⟩ := hcl
      have hab_f : H.adj a b = false := Bool.eq_false_iff.mpr hnoab
      have hba_f : H.adj b a = false := Bool.eq_false_iff.mpr hnoba
      have hua : 0 < u a := (Finset.mem_filter.mp haS).2
      have hub : 0 < u b := (Finset.mem_filter.mp hbS).2
      let shift (t : ℝ) : Fin m → ℝ := fun x => if x = a then u a + t else if x = b then u b - t else u x
      let coeff (c : Fin m) : ℝ :=
        (∑ y : Fin m, if H.adj c y = true then u y else 0) + (∑ x : Fin m, if H.adj x c = true then u x else 0)
      have hQ_lin : ∀ t : ℝ, Q (shift t) = Q u + t * (coeff a - coeff b) := fun t => by
        dsimp only [Q]
        have hdiff : Q (shift t) - Q u =
            ∑ x : Fin m, ∑ y : Fin m, if H.adj x y = true then (shift t x * shift t y - u x * u y) else 0 := by
          dsimp only [Q]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        have hpt : ∀ x y : Fin m,
            (if H.adj x y = true then (shift t x * shift t y - u x * u y) else 0) =
            (if H.adj x y = true then (if x = a then t * u y else if x = b then -t * u y else 0) else 0) +
            (if H.adj x y = true then (if y = a then t * u x else if y = b then -t * u x else 0) else 0) := fun x y => by
          by_cases hxy : H.adj x y = true
          · simp only [hxy, ↓reduceIte, shift]
            by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hya : y = a <;> by_cases hyb : y = b
            all_goals first
              | (exfalso; exact hab (hxa.symm.trans hxb))
              | (exfalso; exact hab (hya.symm.trans hyb))
              | (subst hxa; subst hya; rw [H.irrefl] at hxy; cases hxy)
              | (subst hxb; subst hyb; rw [H.irrefl] at hxy; cases hxy)
              | (subst hxa; subst hyb; rw [hab_f] at hxy; cases hxy)
              | (subst hxb; subst hya; rw [hba_f] at hxy; cases hxy)
              | (simp_all; try ring)
          · simp [hxy]
        have hS1 : (∑ x : Fin m, ∑ y : Fin m, if H.adj x y = true then
              (if x = a then t * u y else if x = b then -t * u y else 0) else 0) =
            t * ((∑ y : Fin m, if H.adj a y = true then u y else 0) - (∑ y : Fin m, if H.adj b y = true then u y else 0)) := by
          have hrow : ∀ x : Fin m, (∑ y : Fin m, if H.adj x y = true then
                (if x = a then t * u y else if x = b then -t * u y else 0) else 0) =
              if x = a then t * (∑ y : Fin m, if H.adj a y = true then u y else 0)
              else if x = b then -t * (∑ y : Fin m, if H.adj b y = true then u y else 0)
              else 0 := fun x => by
            by_cases hxa : x = a
            · subst hxa; simp only [↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
            · by_cases hxb : x = b
              · subst hxb; simp only [hxa, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
              · simp [hxa, hxb]
          simp_rw [hrow]
          have hadd : ∀ x : Fin m,
              (if x = a then t * (∑ y : Fin m, if H.adj a y = true then u y else 0)
                else if x = b then -t * (∑ y : Fin m, if H.adj b y = true then u y else 0) else 0) =
              (if x = a then t * (∑ y : Fin m, if H.adj a y = true then u y else 0) else 0) +
              (if x = b then -t * (∑ y : Fin m, if H.adj b y = true then u y else 0) else 0) := fun x => by
            by_cases hxa : x = a
            · subst hxa; simp [hab]
            · simp [hxa]
          simp only [hadd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        have hS2 : (∑ x : Fin m, ∑ y : Fin m, if H.adj x y = true then
              (if y = a then t * u x else if y = b then -t * u x else 0) else 0) =
            t * ((∑ x : Fin m, if H.adj x a = true then u x else 0) - (∑ x : Fin m, if H.adj x b = true then u x else 0)) := by
          rw [Finset.sum_comm]
          have hcol : ∀ y : Fin m, (∑ x : Fin m, if H.adj x y = true then
                (if y = a then t * u x else if y = b then -t * u x else 0) else 0) =
              if y = a then t * (∑ x : Fin m, if H.adj x a = true then u x else 0)
              else if y = b then -t * (∑ x : Fin m, if H.adj x b = true then u x else 0)
              else 0 := fun y => by
            by_cases hya : y = a
            · subst hya; simp only [↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
            · by_cases hyb : y = b
              · subst hyb; simp only [hya, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
              · simp [hya, hyb]
          simp_rw [hcol]
          have hadd : ∀ y : Fin m,
              (if y = a then t * (∑ x : Fin m, if H.adj x a = true then u x else 0)
                else if y = b then -t * (∑ x : Fin m, if H.adj x b = true then u x else 0) else 0) =
              (if y = a then t * (∑ x : Fin m, if H.adj x a = true then u x else 0) else 0) +
              (if y = b then -t * (∑ x : Fin m, if H.adj x b = true then u x else 0) else 0) := fun y => by
            by_cases hya : y = a
            · subst hya; simp [hab]
            · simp [hya]
          simp only [hadd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        have htot : Q (shift t) - Q u =
            t * ((∑ y : Fin m, if H.adj a y = true then u y else 0) - (∑ y : Fin m, if H.adj b y = true then u y else 0)) +
            t * ((∑ x : Fin m, if H.adj x a = true then u x else 0) - (∑ x : Fin m, if H.adj x b = true then u x else 0)) := by
          rw [hdiff]; simp_rw [hpt, Finset.sum_add_distrib, hS1, hS2]
        dsimp only [coeff]; linarith
      have hsum_shift : ∀ t : ℝ, ∑ x : Fin m, shift t x = ∑ x : Fin m, u x := fun t => by
        have hdiff : (∑ x : Fin m, shift t x) - (∑ x : Fin m, u x) = 0 := by
          rw [← Finset.sum_sub_distrib]
          have hpt : ∀ x : Fin m, shift t x - u x = (if x = a then t else 0) + (if x = b then -t else 0) := fun x => by
            dsimp only [shift]; by_cases hxa : x = a
            · subst hxa; simp [hab]
            · by_cases hxb : x = b
              · subst hxb; simp [hxa]
              · simp [hxa, hxb]
          simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        linarith
      by_cases hdir : coeff b ≤ coeff a
      · -- Push mass from `b` to `a` (`t = u b`), dropping `b` from `supp`!
        let u' := shift (u b)
        have hu'_nn : ∀ x, 0 ≤ u' x := fun x => by
          dsimp only [u', shift]; split_ifs <;> linarith [hu x, hua, hub]
        have hsub : supp u' ⊆ (supp u).erase b := fun x hx => by
          have hpos := (Finset.mem_filter.mp hx).2
          dsimp only [u', shift] at hpos
          refine Finset.mem_erase.mpr ⟨fun hxb => by subst hxb; simp [Ne.symm hab] at hpos,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          split_ifs at hpos with hxa hxb
          · subst hxa; exact hua
          · linarith
          · exact hpos
        have hlt_r : (supp u').card < r := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hbS, hcard] at h1
          have hpos : 0 < r := hcard ▸ Finset.card_pos.mpr ⟨b, hbS⟩
          omega
        have hQ_ge : Q u ≤ Q u' := by rw [hQ_lin (u b)]; nlinarith
        have hih := ih (supp u').card hlt_r u' hu'_nn rfl
        rw [hsum_shift (u b)] at hih; linarith
      · -- Push mass from `a` to `b` (`t = -u a`), dropping `a` from `supp`!
        let u' := shift (-u a)
        have hu'_nn : ∀ x, 0 ≤ u' x := fun x => by
          dsimp only [u', shift]; split_ifs <;> linarith [hu x, hua, hub]
        have hsub : supp u' ⊆ (supp u).erase a := fun x hx => by
          have hpos := (Finset.mem_filter.mp hx).2
          dsimp only [u', shift] at hpos
          refine Finset.mem_erase.mpr ⟨fun hxa => by subst hxa; simp at hpos,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          split_ifs at hpos with hxa hxb
          · linarith
          · subst hxb; exact hub
          · exact hpos
        have hlt_r : (supp u').card < r := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem haS, hcard] at h1
          have hpos : 0 < r := hcard ▸ Finset.card_pos.mpr ⟨a, haS⟩
          omega
        have hQ_ge : Q u ≤ Q u' := by rw [hQ_lin (-u a)]; nlinarith
        have hih := ih (supp u').card hlt_r u' hu'_nn rfl
        rw [hsum_shift (-u a)] at hih; linarith

private lemma m51_four_disj {n : ℕ} (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3)
    (w : Fin n → ℝ) (hw : ∀ u, 0 ≤ w u) (v z₀ : Fin n) (hz₀ : z₀ ∈ D.outNbrs v) :
    w v + (∑ u ∈ D.outNbrs v, w u) + (∑ u ∈ D.inNbrs v, w u) +
      (∑ u ∈ D.outNbrs z₀ \ D.outNbrs v, w u) ≤ ∑ u, w u := by
  have hvz : D.adj v z₀ = true := (Finset.mem_filter.mp hz₀).2
  let S1 : Finset (Fin n) := {v}
  let S2 : Finset (Fin n) := D.outNbrs v
  let S3 : Finset (Fin n) := D.inNbrs v
  let S4 : Finset (Fin n) := D.outNbrs z₀ \ D.outNbrs v
  have hd12 : Disjoint S1 S2 := Finset.disjoint_singleton_left.mpr fun h => by
    have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
  have hd13 : Disjoint S1 S3 := Finset.disjoint_singleton_left.mpr fun h => by
    have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
  have hd14 : Disjoint S1 S4 := Finset.disjoint_singleton_left.mpr fun h => by
    have hzv := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
    rw [D.antisymm v z₀ hvz] at hzv; cases hzv
  have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun u hu2 hu3 => by
    have h1 := (Finset.mem_filter.mp hu2).2; have h2 := (Finset.mem_filter.mp hu3).2
    rw [D.antisymm v u h1] at h2; cases h2
  have hd24 : Disjoint S2 S4 := Finset.disjoint_sdiff
  have hd34 : Disjoint S3 S4 := Finset.disjoint_left.mpr fun u hu3 hu4 => by
    have huv := (Finset.mem_filter.mp hu3).2
    have hzu := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu4).1).2
    exact hfree ⟨3, by omega, le_rfl, v, z₀, hvz, u, hzu, v, huv, rfl⟩
  have hsum_u : ∑ u ∈ S1 ∪ S2 ∪ S3 ∪ S4, w u =
      w v + (∑ u ∈ S2, w u) + (∑ u ∈ S3, w u) + (∑ u ∈ S4, w u) := by
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.sum_union hd12, Finset.sum_singleton]
  rw [← hsum_u]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => hw u

private lemma m51_goldenSquare {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3)
    (w : Fin n → ℝ) (hw : ∀ u, 0 < w u) (d : ℝ) (hd : 0 < d)
    (hmin : ∀ u, d ≤ ∑ v ∈ D.outNbrs u, w v) :
    ∃ v₀ : Fin n, w v₀ + ((3 + Real.sqrt 5) / 2) * d < ∑ u, w u := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    set c : ℝ := (3 + Real.sqrt 5) / 2
    have hc_pos : 0 < c := by dsimp only [c]; linarith
    have hc_eq : 3 - 1 / c = c := by dsimp only [c]; field_simp [(by linarith : 3 + Real.sqrt 5 ≠ 0)]; nlinarith
    have hex_v0 : ∃ v₀ : Fin n, (∑ u ∈ D.outNbrs v₀, w u) ≤ ∑ u ∈ D.inNbrs v₀, w u := by
      by_contra hall; push Not at hall
      have hbal : ∑ v : Fin n, w v * ((∑ u ∈ D.inNbrs v, w u) - (∑ u ∈ D.outNbrs v, w u)) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ v : Fin n, w v * (∑ u ∈ D.inNbrs v, w u) = ∑ v : Fin n, ∑ u : Fin n, if D.adj u v = true then w u * w v else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [OrientedDigraph.inNbrs, Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        have h2 : ∑ v : Fin n, w v * (∑ u ∈ D.outNbrs v, w u) = ∑ v : Fin n, ∑ u : Fin n, if D.adj v u = true then w v * w u else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [OrientedDigraph.outNbrs, Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        rw [h1, h2, Finset.sum_comm]; ring
      have hneg : ∑ v : Fin n, w v * ((∑ u ∈ D.inNbrs v, w u) - (∑ u ∈ D.outNbrs v, w u)) < 0 :=
        Finset.sum_neg (fun v _ => mul_neg_of_pos_of_neg (hw v) (by linarith [hall v]))
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      linarith
    obtain ⟨v₀, hv0_bal⟩ := hex_v0
    let O := D.outNbrs v₀
    set D0 : ℝ := ∑ u ∈ O, w u
    have hD0_ge : d ≤ D0 := hmin v₀
    have hD0_pos : 0 < D0 := lt_of_lt_of_le hd hD0_ge
    have hO_ne : O.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      have : D0 = 0 := by simp [D0, hem]
      linarith
    have hO_lt : O.card < n := by
      have hnot : v₀ ∉ O := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ O, fun heq => hnot (heq ▸ Finset.mem_univ v₀)⟩)
      simpa using hlt
    have hex_z0 : ∃ z₀ ∈ O, (∑ u ∈ D.outNbrs z₀ ∩ O, w u) < (1 / c) * D0 := by
      let H := inducedSub D O
      let wH : Fin O.card → ℝ := fun i => w (O.equivFin.symm i).1
      have hO_pos : 0 < O.card := Finset.card_pos.mpr hO_ne
      have hH_free : ¬H.hasDirectedCycleLe 3 := inducedDigraph_not_hasDirectedCycleLe D _ hfree
      have hH_sum : ∑ i : Fin O.card, wH i = D0 := by
        dsimp only [D0, wH]
        rw [← Finset.sum_coe_sort O w]
        exact Equiv.sum_comp O.equivFin.symm (fun x : {x // x ∈ O} => w x.1)
      have hH_out : ∀ i : Fin O.card, ∑ j ∈ H.outNbrs i, wH j =
          ∑ u ∈ D.outNbrs (O.equivFin.symm i).1 ∩ O, w u := fun i => by
        let z := (O.equivFin.symm i).1
        refine Finset.sum_bij (fun j _ => (O.equivFin.symm j).1)
          (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (O.equivFin.symm j).2⟩)
          (fun j1 _ j2 _ heq => O.equivFin.symm.injective (Subtype.ext heq))
          (fun u hu => ⟨O.equivFin ⟨u, (Finset.mem_inter.mp hu).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [H, inducedSub, inducedDigraph, z] using (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2⟩,
            by simp⟩)
          (fun j _ => rfl)
      obtain ⟨i0, _, hi0_min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin O.card => ∑ j ∈ H.outNbrs i, wH j) ⟨⟨0, hO_pos⟩, Finset.mem_univ _⟩
      set dH := ∑ j ∈ H.outNbrs i0, wH j
      refine ⟨(O.equivFin.symm i0).1, (O.equivFin.symm i0).2, ?_⟩
      rw [← hH_out i0]
      by_cases hdH0 : dH ≤ 0
      · have : 0 < (1 / c) * D0 := by positivity
        linarith
      · push Not at hdH0
        obtain ⟨j0, hj0⟩ := ih O.card hO_lt hO_pos H hH_free wH (fun i => hw _) dH hdH0 (fun i => hi0_min i (Finset.mem_univ i))
        rw [hH_sum] at hj0
        have hwj : 0 < wH j0 := hw _
        have h1 : c * dH < D0 := by linarith
        rw [one_div, inv_mul_eq_div, lt_div_iff₀ hc_pos]; linarith
    obtain ⟨z₀, hz0O, hz0_int⟩ := hex_z0
    have h4 := m51_four_disj D hfree w (fun u => (hw u).le) v₀ z₀ hz0O
    have hsplit_z : (∑ u ∈ D.outNbrs z₀ \ O, w u) = (∑ u ∈ D.outNbrs z₀, w u) - ∑ u ∈ D.outNbrs z₀ ∩ O, w u := by
      have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := D.outNbrs z₀) (s₂ := O)) (f := w)
      rw [Finset.sdiff_inter_self_left] at h; linarith
    rw [hsplit_z] at h4
    have hdz : d ≤ ∑ u ∈ D.outNbrs z₀, w u := hmin z₀
    have hc2 : 0 < 2 - 1 / c := by
      rw [sub_pos, div_lt_iff₀ hc_pos]; dsimp only [c]; linarith [h5pos]
    refine ⟨v₀, ?_⟩
    have hstep : w v₀ + c * d = w v₀ + d + (2 - 1 / c) * d := by nlinarith [hc_eq]
    have hD0_mul : (2 - 1 / c) * d ≤ (2 - 1 / c) * D0 := mul_le_mul_of_nonneg_left hD0_ge hc2.le
    linarith

private lemma m51_flux_setup {n : ℕ} (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3)
    (w ψ : Fin n → ℝ) (hw : ∀ u, 0 < w u) (hψ : ∀ u, 0 < ψ u)
    (hstat : ∀ v, (∑ u ∈ D.outNbrs v, w u) * ψ v = ∑ u ∈ D.inNbrs v, w u * ψ u)
    (d : ℝ) (hd : 0 < d) (hmin : ∀ u, d ≤ ∑ v ∈ D.outNbrs u, w v)
    (vstar : Fin n) (hmax : ∀ u, ψ u ≤ ψ vstar) :
    let q : Fin n → ℝ := fun u => ψ u / ψ vstar
    let I := D.inNbrs vstar
    let S := secondInShell D vstar
    (∀ u, 0 < q u ∧ q u ≤ 1) ∧
    ((∑ u ∈ D.outNbrs vstar, w u) = ∑ y ∈ I, w y * q y) ∧
    (∀ y ∈ I, q y ≤ (∑ x ∈ S, w x) / d + ∑ x ∈ I, if D.adj x y = true then w x * q x / d else 0) ∧
    (w vstar + (∑ u ∈ D.outNbrs vstar, w u) + (∑ u ∈ I, w u) + (∑ u ∈ S, w u) ≤ ∑ u, w u) := by
  intro q I S
  have hψs : 0 < ψ vstar := hψ vstar
  have hq_b : ∀ u, 0 < q u ∧ q u ≤ 1 := fun u =>
    ⟨div_pos (hψ u) hψs, (div_le_one hψs).mpr (hmax u)⟩
  have hq_sum : (∑ u ∈ D.outNbrs vstar, w u) = ∑ y ∈ I, w y * q y := by
    have h := hstat vstar
    have hdiv := congrArg (· / ψ vstar) h
    rw [mul_div_cancel_right₀ _ hψs.ne', Finset.sum_div] at hdiv
    exact hdiv.trans (Finset.sum_congr rfl fun y _ => by dsimp only [q]; ring)
  have hq_step : ∀ y ∈ I, q y ≤ (∑ x ∈ S, w x) / d + ∑ x ∈ I, if D.adj x y = true then w x * q x / d else 0 := fun y hy => by
    have hy_stat : (∑ u ∈ D.outNbrs y, w u) * q y = ∑ x ∈ D.inNbrs y, w x * q x := by
      have h := congrArg (· / ψ vstar) (hstat y)
      rw [mul_div_assoc, Finset.sum_div] at h
      exact h.trans (Finset.sum_congr rfl fun x _ => by dsimp only [q]; ring)
    have hdy_ge : d ≤ ∑ u ∈ D.outNbrs y, w u := hmin y
    have hsub : D.inNbrs y ⊆ S ∪ (D.inNbrs y ∩ I) := fun x hx => by
      by_cases hxI : x ∈ I
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxI⟩)
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          m51_cumBall_mpr ⟨2, by omega, le_rfl, y, (Finset.mem_filter.mp hx).2, vstar, (Finset.mem_filter.mp hy).2, rfl⟩⟩, hxI⟩)
    have hdisj_SI : Disjoint S (D.inNbrs y ∩ I) := Finset.disjoint_left.mpr fun x hxS hxI =>
      (Finset.mem_sdiff.mp hxS).2 (Finset.mem_inter.mp hxI).2
    have hle1 : ∑ x ∈ D.inNbrs y, w x * q x ≤ (∑ x ∈ S, w x * q x) + ∑ x ∈ D.inNbrs y ∩ I, w x * q x := by
      rw [← Finset.sum_union hdisj_SI]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => mul_nonneg (hw x).le (hq_b x).1.le
    have hleS : ∑ x ∈ S, w x * q x ≤ ∑ x ∈ S, w x :=
      Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hw x).le (hq_b x).2
    have hI_eq : ∑ x ∈ D.inNbrs y ∩ I, w x * q x = ∑ x ∈ I, if D.adj x y = true then w x * q x else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext x; simp [OrientedDigraph.inNbrs, and_comm]
    have hd_mul : d * q y ≤ (∑ x ∈ S, w x) + ∑ x ∈ I, if D.adj x y = true then w x * q x else 0 := by
      have h1 : d * q y ≤ (∑ u ∈ D.outNbrs y, w u) * q y := mul_le_mul_of_nonneg_right hdy_ge (hq_b y).1.le
      linarith
    have hdiv := (le_div_iff₀ hd).mpr (by linarith : q y * d ≤ (∑ x ∈ S, w x) + ∑ x ∈ I, if D.adj x y = true then w x * q x else 0)
    rw [add_div] at hdiv
    conv at hdiv => rhs; arg 2; rw [Finset.sum_div]
    exact hdiv.trans (le_of_eq (congrArg ((∑ x ∈ S, w x) / d + ·) (Finset.sum_congr rfl fun x _ => by split_ifs <;> ring)))
  have h4disj : w vstar + (∑ u ∈ D.outNbrs vstar, w u) + (∑ u ∈ I, w u) + (∑ u ∈ S, w u) ≤ ∑ u, w u := by
    let A1 : Finset (Fin n) := {vstar}
    let A2 : Finset (Fin n) := D.outNbrs vstar
    have hd12 : Disjoint A1 A2 := Finset.disjoint_singleton_left.mpr fun h => by
      have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
    have hd13 : Disjoint A1 I := Finset.disjoint_singleton_left.mpr fun h => by
      have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
    have hd14 : Disjoint A1 S := Finset.disjoint_singleton_left.mpr fun h => by
      obtain ⟨t, ht1, ht2, hw'⟩ := m51_cumBall_mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
      exact hfree ⟨t, ht1, by omega, vstar, hw'⟩
    have hd23 : Disjoint A2 I := Finset.disjoint_left.mpr fun u h2 h3 => by
      have a := (Finset.mem_filter.mp h2).2; have b := (Finset.mem_filter.mp h3).2
      rw [D.antisymm vstar u a] at b; cases b
    have hd24 : Disjoint A2 S := Finset.disjoint_left.mpr fun u h2 h4 => by
      have hvu := (Finset.mem_filter.mp h2).2
      obtain ⟨t, ht1, ht2, hw'⟩ := m51_cumBall_mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h4).1).2
      exact hfree ⟨t + 1, by omega, by omega, vstar, u, hvu, hw'⟩
    have hd34 : Disjoint I S := Finset.disjoint_sdiff
    have hsu : ∑ u ∈ A1 ∪ A2 ∪ I ∪ S, w u = w vstar + (∑ u ∈ A2, w u) + (∑ u ∈ I, w u) + (∑ u ∈ S, w u) := by
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        Finset.sum_union hd12, Finset.sum_singleton]
    rw [← hsu]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => (hw u).le
  exact ⟨hq_b, hq_sum, hq_step, h4disj⟩

private lemma m51_acyclicID_opt (x γ : ℝ) (hx : 1 ≤ x) (hγ : 0 < γ) (hγ1 : γ < 1) :
    let c : ℝ := (3 + Real.sqrt 5) / 2
    Real.sqrt 5 + Real.log ((1 + Real.sqrt 5) / 2) ≤ (2 * x - 1) + γ - Real.log γ + max γ (1 - x / c) := by
  intro c
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hx_min : 1 + γ - Real.log γ + max γ (1 - 1 / c) ≤ (2 * x - 1) + γ - Real.log γ + max γ (1 - x / c) := by
    have h2c : 0 ≤ 2 - 1 / c := by dsimp only [c]; field_simp [(by linarith : 3 + Real.sqrt 5 ≠ 0)]; linarith
    rcases le_total γ (1 - 1 / c) with hle | hle
    · rw [max_eq_right hle]
      have h1 : 1 - x / c ≤ max γ (1 - x / c) := le_max_right _ _
      have h2 : (2 * x - 1) + (1 - x / c) - (1 + (1 - 1 / c)) = (2 - 1 / c) * (x - 1) := by ring
      have h3 : 0 ≤ (2 - 1 / c) * (x - 1) := mul_nonneg h2c (by linarith)
      linarith
    · rw [max_eq_left hle]
      have h1 : γ ≤ max γ (1 - x / c) := le_max_left _ _
      linarith
  set γ0 : ℝ := 1 - 1 / c
  have hγ0_val : γ0 = (Real.sqrt 5 - 1) / 2 := by
    dsimp only [γ0, c]; field_simp [(by linarith : 3 + Real.sqrt 5 ≠ 0)]; nlinarith [h5]
  have hγ0_pos : 0 < γ0 := by rw [hγ0_val]; nlinarith [h5]
  have hγ0_lt1 : γ0 < 1 := by rw [hγ0_val]; nlinarith [h5]
  have hγ0_inv : 1 / γ0 = (1 + Real.sqrt 5) / 2 := by
    rw [hγ0_val]; field_simp [(by nlinarith [h5] : Real.sqrt 5 - 1 ≠ 0)]; nlinarith [h5]
  have hlog_γ0 : -Real.log γ0 = Real.log ((1 + Real.sqrt 5) / 2) := by
    rw [← hγ0_inv, Real.log_div one_ne_zero hγ0_pos.ne', Real.log_one, zero_sub]
  have hγ_min : 1 + 2 * γ0 - Real.log γ0 ≤ 1 + γ - Real.log γ + max γ γ0 := by
    rcases le_total γ γ0 with hle | hle
    · rw [max_eq_right hle]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hγ hγ0_pos)
      rw [Real.log_div hγ.ne' hγ0_pos.ne'] at hlog
      have h1 : γ / γ0 - 1 = (γ - γ0) / γ0 := by field_simp [hγ0_pos.ne']
      have h2 : (γ - γ0) / γ0 ≤ γ - γ0 := by rw [div_le_iff₀ hγ0_pos]; nlinarith
      linarith
    · rw [max_eq_left hle]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hγ hγ0_pos)
      rw [Real.log_div hγ.ne' hγ0_pos.ne'] at hlog
      have h1 : γ / γ0 - 1 = (1 / γ0) * (γ - γ0) := by field_simp [hγ0_pos.ne']
      have hinv_lt2 : 1 / γ0 ≤ 2 := by rw [hγ0_inv]; nlinarith [h5]
      have h2 : (1 / γ0) * (γ - γ0) ≤ 2 * (γ - γ0) := mul_le_mul_of_nonneg_right hinv_lt2 (by linarith)
      linarith
  have hconst_eq : 1 + 2 * γ0 - Real.log γ0 = Real.sqrt 5 + Real.log ((1 + Real.sqrt 5) / 2) := by
    rw [sub_eq_add_neg, hlog_γ0, hγ0_val]; ring
  linarith

private lemma m51_acyclicID_floor {n : ℕ} (_hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3)
    (w ψ : Fin n → ℝ) (hw : ∀ u, 0 < w u) (hψ : ∀ u, 0 < ψ u)
    (hstat : ∀ v, (∑ u ∈ D.outNbrs v, w u) * ψ v = ∑ u ∈ D.inNbrs v, w u * ψ u)
    (d : ℝ) (hd : 0 < d) (hmin : ∀ u, d ≤ ∑ v ∈ D.outNbrs u, w v)
    (vstar : Fin n) (hmax : ∀ u, ψ u ≤ ψ vstar)
    (hacyc : ∃ ord : Fin n → ℕ, ∀ x ∈ D.inNbrs vstar, ∀ y ∈ D.inNbrs vstar, D.adj x y = true → ord x < ord y) :
    w vstar + (Real.sqrt 5 + Real.log ((1 + Real.sqrt 5) / 2)) * d ≤ ∑ u, w u := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨ord, hord⟩ := hacyc
  obtain ⟨hq_b, hq_sum, hq_step, h4disj⟩ := m51_flux_setup D hfree w ψ hw hψ hstat d hd hmin vstar hmax
  set I := D.inNbrs vstar
  set S := secondInShell D vstar
  set O := D.outNbrs vstar
  set D0 : ℝ := ∑ u ∈ O, w u
  set x : ℝ := D0 / d
  set γ : ℝ := (∑ u ∈ S, w u) / d
  have hD0_ge : d ≤ D0 := hmin vstar
  have hD0_pos : 0 < D0 := lt_of_lt_of_le hd hD0_ge
  have hx_ge1 : 1 ≤ x := (one_le_div hd).mpr hD0_ge
  have hγ_nn : 0 ≤ γ := div_nonneg (Finset.sum_nonneg fun u _ => (hw u).le) hd.le
  set c : ℝ := (3 + Real.sqrt 5) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have h5A_out : (1 - x / c) * d ≤ (∑ u, w u) - w vstar - D0 - (∑ u ∈ I, w u) := by
    have hO_ne : O.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      have : D0 = 0 := by simp [D0, hem]
      linarith
    let H := inducedSub D O
    let wH : Fin O.card → ℝ := fun i => w (O.equivFin.symm i).1
    have hH_sum : ∑ i : Fin O.card, wH i = D0 := by
      dsimp only [D0, wH]; rw [← Finset.sum_coe_sort O w]
      exact Equiv.sum_comp O.equivFin.symm (fun z : {z // z ∈ O} => w z.1)
    have hH_out : ∀ i : Fin O.card, ∑ j ∈ H.outNbrs i, wH j =
        ∑ u ∈ D.outNbrs (O.equivFin.symm i).1 ∩ O, w u := fun i =>
      Finset.sum_bij (fun j _ => (O.equivFin.symm j).1)
        (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (O.equivFin.symm j).2⟩)
        (fun j1 _ j2 _ heq => O.equivFin.symm.injective (Subtype.ext heq))
        (fun u hu => ⟨O.equivFin ⟨u, (Finset.mem_inter.mp hu).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [H, inducedSub, inducedDigraph] using (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2⟩,
          by simp⟩)
        (fun _ _ => rfl)
    obtain ⟨i0, _, hi0_min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin O.card => ∑ j ∈ H.outNbrs i, wH j) ⟨⟨0, Finset.card_pos.mpr hO_ne⟩, Finset.mem_univ _⟩
    set z₀ := (O.equivFin.symm i0).1
    have hz0O : z₀ ∈ O := (O.equivFin.symm i0).2
    have hdz_int : (∑ u ∈ D.outNbrs z₀ ∩ O, w u) ≤ (1 / c) * D0 := by
      rw [← hH_out i0]
      set dH := ∑ j ∈ H.outNbrs i0, wH j
      by_cases hdH0 : dH ≤ 0
      · have : 0 ≤ (1 / c) * D0 := by positivity
        linarith
      · push Not at hdH0
        obtain ⟨j0, hj0⟩ := m51_goldenSquare (Finset.card_pos.mpr hO_ne) H (inducedDigraph_not_hasDirectedCycleLe D _ hfree)
          wH (fun _ => hw _) dH hdH0 (fun i => hi0_min i (Finset.mem_univ i))
        rw [hH_sum] at hj0
        have hwj : 0 < wH j0 := hw _
        have : c * dH < D0 := by dsimp only [c]; linarith
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_pos]; linarith
    have h4 := m51_four_disj D hfree w (fun u => (hw u).le) vstar z₀ hz0O
    have hsplit_z : (∑ u ∈ D.outNbrs z₀ \ O, w u) = (∑ u ∈ D.outNbrs z₀, w u) - ∑ u ∈ D.outNbrs z₀ ∩ O, w u := by
      have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := D.outNbrs z₀) (s₂ := O)) (f := w)
      rw [Finset.sdiff_inter_self_left] at h; linarith
    rw [hsplit_z] at h4
    have hrew : (1 - x / c) * d = d - (1 / c) * D0 := by dsimp only [x]; field_simp [hd.ne', hc_pos.ne']
    linarith [hmin z₀]
  have hγ_out : γ * d ≤ (∑ u, w u) - w vstar - D0 - (∑ u ∈ I, w u) := by
    have : γ * d = ∑ u ∈ S, w u := div_mul_cancel₀ _ hd.ne'
    linarith
  have hI_ge_D0 : D0 ≤ ∑ y ∈ I, w y := by
    rw [hq_sum]; exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hw y).le (hq_b y).2
  by_cases hγ1 : 1 ≤ γ
  · have h3_ge : Real.sqrt 5 + Real.log ((1 + Real.sqrt 5) / 2) ≤ 3 := by
      have hlog_le : Real.log ((1 + Real.sqrt 5) / 2) ≤ (1 + Real.sqrt 5) / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      nlinarith [h5]
    have h3d : 3 * d ≤ D0 + (∑ u ∈ I, w u) + γ * d := by nlinarith [hD0_ge, hI_ge_D0, hγ1]
    nlinarith [hγ_out, h3d, h3_ge]
  · push Not at hγ1
    let u : Fin n → ℝ := fun y => w y * (ψ y / ψ vstar) / d
    have hu_pos : ∀ y, 0 < u y := fun y => div_pos (mul_pos (hw y) (hq_b y).1) hd
    have hu_sum : ∑ y ∈ I, u y = x := by dsimp only [u, x]; rw [← Finset.sum_div, hq_sum]
    have hI_ne : I.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      have : D0 = 0 := by rw [hq_sum, hem, Finset.sum_empty]
      linarith
    have hγ_pos : 0 < γ := by
      obtain ⟨y0, hy0I, hy0_min⟩ := Finset.exists_min_image I ord hI_ne
      have hstep := hq_step y0 hy0I
      have hzero : (∑ z ∈ I, if D.adj z y0 = true then w z * (ψ z / ψ vstar) / d else 0) = 0 :=
        Finset.sum_eq_zero fun z hz => by
          by_cases hzy : D.adj z y0 = true
          · exfalso; have := hord z hz y0 hy0I hzy; have := hy0_min z hz; omega
          · simp [hzy]
      rw [hzero, add_zero] at hstep
      linarith [(hq_b y0).1]
    let F : ℝ → ℝ := fun a => if a ≤ 1 then Real.log a else a - 1
    have hF_step : ∀ {a b : ℝ}, 0 < a → a ≤ b → F b - F a ≤ (b - a) / min 1 a := fun {a b} ha hab => by
      dsimp only [F]
      by_cases ha1 : a ≤ 1
      · rw [min_eq_right ha1, ite_eq_left ha1]
        by_cases hb1 : b ≤ 1
        · rw [ite_eq_left hb1]
          have hlog := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le ha hab) ha)
          rw [Real.log_div (lt_of_lt_of_le ha hab).ne' ha.ne'] at hlog
          have : b / a - 1 = (b - a) / a := by field_simp [ha.ne']
          linarith
        · rw [ite_eq_right hb1]
          have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos ha)
          rw [Real.log_div one_ne_zero ha.ne', Real.log_one, zero_sub] at hlog
          have h1 : b - 1 ≤ (b - 1) / a := by rw [le_div_iff₀ ha]; nlinarith
          have h2 : (b - a) / a = (b - 1) / a + (1 / a - 1) := by field_simp [ha.ne']; ring
          linarith
      · have h1a : 1 ≤ a := by linarith
        have hb1 : ¬b ≤ 1 := by linarith
        rw [min_eq_left h1a, ite_eq_right ha1, ite_eq_right hb1, div_one]; ring_nf; exact le_rfl
    have hacyc_ind : ∀ m : ℕ, ∀ A : Finset (Fin n), A ⊆ I →
        (∀ y ∈ A, ∀ z ∈ I, D.adj z y = true → z ∈ A) → A.card = m →
        F (γ + ∑ y ∈ A, u y) - F γ ≤ (∑ y ∈ A, w y) / d := by
      intro m; induction m with
      | zero =>
        intro A _ _ hcard
        have hA : A = ∅ := Finset.card_eq_zero.mp hcard
        subst hA; simp
      | succ m ih =>
        intro A hAI hdown hcard
        have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨ymax, hymaxA, hymax_max⟩ := Finset.exists_max_image A ord hAne
        let A' := A.erase ymax
        have hA'I : A' ⊆ I := (Finset.erase_subset _ _).trans hAI
        have hA'down : ∀ y ∈ A', ∀ z ∈ I, D.adj z y = true → z ∈ A' := fun y hy z hzI hzy => by
          have hyA : y ∈ A := (Finset.mem_erase.mp hy).2
          have hzA : z ∈ A := hdown y hyA z hzI hzy
          refine Finset.mem_erase.mpr ⟨fun hzeq => ?_, hzA⟩
          subst hzeq
          have h1 := hord z hzI y (hAI hyA) hzy
          have h2 := hymax_max y hyA
          omega
        have hA'card : A'.card = m := by rw [Finset.card_erase_of_mem hymaxA, hcard]; omega
        have hih := ih A' hA'I hA'down hA'card
        set a := γ + ∑ z ∈ A', u z
        set b := γ + ∑ z ∈ A, u z
        have ha_pos : 0 < a := add_pos_of_pos_of_nonneg hγ_pos (Finset.sum_nonneg fun z _ => (hu_pos z).le)
        have hb_eq : b = a + u ymax := by
          dsimp only [a, b, A']; rw [← Finset.add_sum_erase A u hymaxA]; ring
        have hab : a ≤ b := by linarith [hu_pos ymax]
        have hq_le_a : ψ ymax / ψ vstar ≤ a := by
          have hstep := hq_step ymax (hAI hymaxA)
          have hsub : (∑ z ∈ I, if D.adj z ymax = true then w z * (ψ z / ψ vstar) / d else 0) ≤ ∑ z ∈ A', u z := by
            calc (∑ z ∈ I, if D.adj z ymax = true then u z else 0)
                = ∑ z ∈ I.filter (fun z => D.adj z ymax = true), u z := (Finset.sum_filter _ _).symm
              _ ≤ ∑ z ∈ A', u z := Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
                  obtain ⟨hzI, hzy⟩ := Finset.mem_filter.mp hz
                  have hzA : z ∈ A := hdown ymax hymaxA z hzI hzy
                  exact Finset.mem_erase.mpr ⟨(fun hzeq => by subst hzeq; rw [D.irrefl] at hzy; cases hzy), hzA⟩)
                  (fun z _ _ => (hu_pos z).le)
          dsimp only [a]; linarith
        have hq_le_min : ψ ymax / ψ vstar ≤ min 1 a := le_min (hq_b ymax).2 hq_le_a
        have hmin_pos : 0 < min 1 a := lt_min one_pos ha_pos
        have hw_step : u ymax / min 1 a ≤ w ymax / d := by
          rw [div_le_iff₀ hmin_pos]
          have hu_eq : u ymax = (w ymax / d) * (ψ ymax / ψ vstar) := by dsimp only [u]; ring
          rw [hu_eq]
          exact mul_le_mul_of_nonneg_left hq_le_min (div_nonneg (hw ymax).le hd.le)
        have hF := hF_step ha_pos hab
        have hba_eq : b - a = u ymax := by linarith
        rw [hba_eq] at hF
        have hsum_w : (∑ y ∈ A, w y) / d = (∑ y ∈ A', w y) / d + w ymax / d := by
          dsimp only [A']; rw [← Finset.add_sum_erase A w hymaxA, add_div]; ring
        linarith
    have hI_bound := hacyc_ind I.card I subset_rfl (fun _ _ z hzI _ => hzI) rfl
    have hγx_ge1 : 1 ≤ γ + x := by linarith
    have hF_top : F (γ + ∑ y ∈ I, u y) = γ + x - 1 := by
      rw [hu_sum]; dsimp only [F]
      by_cases h1 : γ + x ≤ 1
      · have heq : γ + x = 1 := by linarith
        rw [ite_eq_left h1, heq, Real.log_one]; ring
      · rw [ite_eq_right h1]
    have hF_bot : F γ = Real.log γ := by dsimp only [F]; rw [ite_eq_left hγ1.le]
    rw [hF_top, hF_bot] at hI_bound
    have htot_div : (2 * x - 1) + γ - Real.log γ + max γ (1 - x / c) ≤ ((∑ u, w u) - w vstar) / d := by
      have h1 : D0 / d = x := rfl
      have h2 : max γ (1 - x / c) ≤ ((∑ u, w u) - w vstar - D0 - ∑ y ∈ I, w y) / d :=
        max_le ((le_div_iff₀ hd).mpr hγ_out) ((le_div_iff₀ hd).mpr h5A_out)
      have hrew : ((∑ u, w u) - w vstar) / d =
          D0 / d + (∑ y ∈ I, w y) / d + ((∑ u, w u) - w vstar - D0 - ∑ y ∈ I, w y) / d := by
        field_simp [hd.ne']; ring
      linarith
    have hopt := m51_acyclicID_opt x γ hx_ge1 hγ_pos hγ1
    dsimp only [c] at htot_div hopt
    have hfinal : Real.sqrt 5 + Real.log ((1 + Real.sqrt 5) / 2) ≤ ((∑ u, w u) - w vstar) / d := by linarith
    have hmul := (le_div_iff₀ hd).mp hfinal
    linarith

private lemma m51_motzkinStraus_cyclicID_floor {n k : ℕ} (_hn : 0 < n) (hk : 1 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3)
    (w ψ : Fin n → ℝ) (hw : ∀ u, 0 < w u) (hψ : ∀ u, 0 < ψ u)
    (hstat : ∀ v, (∑ u ∈ D.outNbrs v, w u) * ψ v = ∑ u ∈ D.inNbrs v, w u * ψ u)
    (d : ℝ) (hd : 0 < d) (hmin : ∀ u, d ≤ ∑ v ∈ D.outNbrs u, w v)
    (vstar : Fin n) (hmax : ∀ u, ψ u ≤ ψ vstar)
    (hclique : ∀ S : Finset (Fin n), S ⊆ D.inNbrs vstar →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → D.adj x y = true ∨ D.adj y x = true) → S.card ≤ k) :
    w vstar + (5 / 2 + 1 / (2 * (k : ℝ))) * d ≤ ∑ u, w u := by
  obtain ⟨hq_b, hq_sum, hq_step, h4disj⟩ := m51_flux_setup D hfree w ψ hw hψ hstat d hd hmin vstar hmax
  set I := D.inNbrs vstar
  set S := secondInShell D vstar
  set O := D.outNbrs vstar
  set D0 : ℝ := ∑ u ∈ O, w u
  set x : ℝ := D0 / d
  set γ : ℝ := (∑ u ∈ S, w u) / d
  set α : ℝ := ((k : ℝ) - 1) / (2 * (k : ℝ))
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα_nn : 0 ≤ α := div_nonneg (by linarith) (by positivity)
  have hx_ge1 : 1 ≤ x := (one_le_div hd).mpr (hmin vstar)
  have hγ_nn : 0 ≤ γ := div_nonneg (Finset.sum_nonneg fun u _ => (hw u).le) hd.le
  let u : Fin n → ℝ := fun y => w y * (ψ y / ψ vstar) / d
  have hu_pos : ∀ y, 0 < u y := fun y => div_pos (mul_pos (hw y) (hq_b y).1) hd
  have hu_sum : ∑ y ∈ I, u y = x := by dsimp only [u, x]; rw [← Finset.sum_div, hq_sum]
  let H := inducedSub D I
  let uH : Fin I.card → ℝ := fun i => u (I.equivFin.symm i).1
  have hMS_raw := motzkinStraus_oriented_clique_bound hk H (fun T hTcl => by
    let Torig := T.image (fun i => (I.equivFin.symm i).1)
    have hcard_eq : Torig.card = T.card :=
      Finset.card_image_of_injective T (fun i j h => I.equivFin.symm.injective (Subtype.ext h))
    rw [← hcard_eq]
    refine hclique Torig (fun a ha => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; exact (I.equivFin.symm i).2) ?_
    intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    exact hTcl i hi j hj (fun hij => hab (by rw [hij]))) uH (fun i => (hu_pos _).le)
  have hMS_sum : ∑ i : Fin I.card, uH i = x := by
    rw [← hu_sum]; dsimp only [uH]
    rw [← Finset.sum_coe_sort I u]
    exact Equiv.sum_comp I.equivFin.symm (fun z : {z // z ∈ I} => u z.1)
  have hMS_quad : (∑ y ∈ I, ∑ z ∈ I, if D.adj z y = true then u z * u y else 0) ≤ α * x ^ 2 := by
    have heq : (∑ y ∈ I, ∑ z ∈ I, if D.adj z y = true then u z * u y else 0) =
        ∑ i : Fin I.card, ∑ j : Fin I.card, if H.adj i j = true then uH i * uH j else 0 := by
      rw [Finset.sum_comm]
      rw [← Finset.sum_coe_sort I (fun z => ∑ y ∈ I, if D.adj z y = true then u z * u y else 0)]
      rw [← Equiv.sum_comp I.equivFin.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort I (fun y => if D.adj (I.equivFin.symm i).1 y = true then u (I.equivFin.symm i).1 * u y else 0)]
      exact (Equiv.sum_comp I.equivFin.symm _).symm
    rw [heq]; simpa [α, hMS_sum] using hMS_raw
  let denom : Fin n → ℝ := fun y => γ + ∑ z ∈ I, if D.adj z y = true then u z else 0
  have hden_pos : ∀ y ∈ I, 0 < denom y := fun y hy => lt_of_lt_of_le (hq_b y).1 (hq_step y hy)
  have hCS : x ^ 2 ≤ ((∑ y ∈ I, w y) / d) * (∑ y ∈ I, u y * denom y) := by
    have hterm : ∀ y ∈ I, u y / denom y ≤ w y / d := fun y hy => by
      rw [div_le_iff₀ (hden_pos y hy)]
      have h1 : u y = (w y / d) * (ψ y / ψ vstar) := by dsimp only [u]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hq_step y hy) (div_nonneg (hw y).le hd.le)
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq I
      (fun y => Real.sqrt (u y / denom y)) (fun y => Real.sqrt (u y * denom y))
    have hL : ∑ y ∈ I, Real.sqrt (u y / denom y) * Real.sqrt (u y * denom y) = x := by
      rw [← hu_sum]; refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Real.sqrt_mul (div_nonneg (hu_pos y).le (hden_pos y hy).le)]
      have : u y / denom y * (u y * denom y) = (u y) ^ 2 := by field_simp [(hden_pos y hy).ne']
      rw [this, Real.sqrt_sq (hu_pos y).le]
    have hR1 : ∑ y ∈ I, Real.sqrt (u y / denom y) ^ 2 ≤ (∑ y ∈ I, w y) / d := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [Real.sq_sqrt (div_nonneg (hu_pos y).le (hden_pos y hy).le)]
      exact hterm y hy
    have hR2 : ∑ y ∈ I, Real.sqrt (u y * denom y) ^ 2 = ∑ y ∈ I, u y * denom y :=
      Finset.sum_congr rfl fun y hy => Real.sq_sqrt (mul_nonneg (hu_pos y).le (hden_pos y hy).le)
    rw [hL, hR2] at hcs_sq
    exact hcs_sq.trans (mul_le_mul_of_nonneg_right hR1 (Finset.sum_nonneg fun y hy => mul_nonneg (hu_pos y).le (hden_pos y hy).le))
  have hden_sum : ∑ y ∈ I, u y * denom y ≤ x * (γ + α * x) := by
    have hexp : ∑ y ∈ I, u y * denom y = γ * x + ∑ y ∈ I, ∑ z ∈ I, if D.adj z y = true then u z * u y else 0 := by
      have hpt : ∀ y ∈ I, u y * denom y = γ * u y + ∑ z ∈ I, if D.adj z y = true then u z * u y else 0 := fun y _ => by
        dsimp only [denom]; rw [mul_add, Finset.mul_sum]
        congr 1; ring; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hu_sum]
    linarith
  set t : ℝ := γ + α * x
  have ht_pos : 0 < t := by
    have hI_ne : I.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      have : D0 = 0 := by rw [hq_sum, hem, Finset.sum_empty]
      linarith [hmin vstar]
    have hpos_sum : 0 < ∑ y ∈ I, u y * denom y :=
      Finset.sum_pos (fun y hy => mul_pos (hu_pos y) (hden_pos y hy)) hI_ne
    nlinarith
  have hI_ge_x : x ≤ (∑ y ∈ I, w y) / d := by
    rw [← hu_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun y _ => ?_
    have : u y = (w y / d) * (ψ y / ψ vstar) := by dsimp only [u]; ring
    rw [this]; exact mul_le_of_le_one_right (div_nonneg (hw y).le hd.le) (hq_b y).2
  have hkey : 1 + (1 - α) * x ≤ (∑ y ∈ I, w y) / d + γ := by
    by_cases ht1 : 1 ≤ t
    · dsimp only [t] at ht1; linarith
    · have hratio : x / t ≤ (∑ y ∈ I, w y) / d := by
        rw [div_le_iff₀ ht_pos]
        have h1 : x ^ 2 ≤ ((∑ y ∈ I, w y) / d) * (x * t) :=
          hCS.trans (mul_le_mul_of_nonneg_left hden_sum (div_nonneg (Finset.sum_nonneg fun u _ => (hw u).le) hd.le))
        nlinarith
      have hzero_calc : 1 + x ≤ t + x / t := by
        have : 0 ≤ (1 - t) * (x - t) := mul_nonneg (by linarith) (by linarith)
        have hmul : (1 + x) * t ≤ t * t + x := by linarith
        have hrew : t + x / t = (t * t + x) / t := by field_simp [ht_pos.ne']
        rw [hrew, le_div_iff₀ ht_pos]; linarith
      dsimp only [t] at hzero_calc hratio; linarith
  have htot : (3 - α) * d ≤ D0 + (∑ y ∈ I, w y) + (∑ u ∈ S, w u) := by
    have h1 : 1 + (2 - α) * x ≤ x + (∑ y ∈ I, w y) / d + γ := by linarith
    have hα_lt : α < 1 / 2 := by dsimp only [α]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 3 - α ≤ x + (∑ y ∈ I, w y) / d + γ := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right h2 hd.le
    have hrew : (x + (∑ y ∈ I, w y) / d + γ) * d = D0 + (∑ y ∈ I, w y) + (∑ u ∈ S, w u) := by
      dsimp only [x, γ]; field_simp [hd.ne']
    linarith
  have hcoeff : 3 - α = 5 / 2 + 1 / (2 * (k : ℝ)) := by
    dsimp only [α]; field_simp [hkR.ne']; ring
  dsimp only [D0, O] at htot
  rw [hcoeff] at htot
  linarith [h4disj, htot]

/-- **Theorem `V76-5` (Unrestricted Golden-Square `2.6180`, Acyclic-`O_D` `3.0000`,
    Upgraded Acyclic-`I_D` `√5 + log φ ≈ 2.7173`, & 5-Line Zero-Calculus Motzkin–Straus
    Cyclic-`I_D` `5/2 + 1/(2k)` (`11/4 = 2.7500` at `k = 2`, `3.0000` at `k = 1`)!):**
    1. **Part 5A(i) — Unrestricted Weighted `QFree(3)` Golden-Square Floor (ZERO acyclicity or SC!):**
       `∃ v₀, w v₀ + ((3 + √5) / 2) * d < ∑ u, w u`.
    2. **Part 5A(ii) — Acyclic-`O_D` / Sink-in-`O_D` Full `3.0000` Closure (arbitrary cycles in `I_D`!):**
       Whenever `d_w^-(v) ≥ d` and `D[O_D(v)]` has a sink `z₀`, `w v + 3 * d ≤ ∑ u, w u`.
    3. **Part 5B — Upgraded Acyclic-`I_D(v*)` Floor `√5 + log((1 + √5) / 2) > 2.7172 > 2 + log 2`:**
       At `v* ∈ argmax ψ` for any positive stationary flux `ψ`, if `D[I_D(v*)]` is acyclic, then
       `w v* + (√5 + log((1 + √5) / 2)) * d ≤ ∑ u, w u`.
    4. **Part 5C — 5-Line Zero-Calculus Motzkin–Straus Cyclic-`I_D(v*)` Floor:**
       At `v* ∈ argmax ψ`, if `D[I_D(v*)]` has clique number `≤ k` (`1 ≤ k`, allowing arbitrary
       directed cycles of length `≥ 4` inside `I_D(v*)`!), then
       `w v* + (5 / 2 + 1 / (2 * k)) * d ≤ ∑ u, w u`
       (`3.0000` for locally independent `I_D(v*)` `k = 1`; `11/4 = 2.7500` for locally TT-free `k = 2`!). -/
theorem weighted_qfree3_goldenSquare_acyclicOD_acyclicID_and_motzkinStraus :
    -- (5A-i) Unrestricted weighted `QFree(3)` Golden-Square floor `(3 + √5) / 2`
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∀ (w : Fin n → ℝ), (∀ u, 0 < w u) → ∀ (d : ℝ), 0 < d →
      (∀ u, d ≤ ∑ v ∈ D.outNbrs u, w v) →
      ∃ v₀ : Fin n, w v₀ + ((3 + Real.sqrt 5) / 2) * d < ∑ u, w u) ∧
    -- (5A-ii) Sink-in-`O_D` Full `3.0000` closure
    (∀ {n : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∀ (w : Fin n → ℝ), (∀ u, 0 ≤ w u) → ∀ (d : ℝ) (v z₀ : Fin n),
      d ≤ ∑ u ∈ D.outNbrs v, w u → d ≤ ∑ u ∈ D.inNbrs v, w u → d ≤ ∑ u ∈ D.outNbrs z₀, w u →
      z₀ ∈ D.outNbrs v → (∀ z' ∈ D.outNbrs v, D.adj z₀ z' = false) →
      w v + 3 * d ≤ ∑ u, w u) ∧
    -- (5B) Upgraded Acyclic-`I_D(v*)` floor `√5 + log((1 + √5) / 2)`
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∀ (w ψ : Fin n → ℝ), (∀ u, 0 < w u) → (∀ u, 0 < ψ u) →
      (∀ v, (∑ u ∈ D.outNbrs v, w u) * ψ v = ∑ u ∈ D.inNbrs v, w u * ψ u) →
      ∀ (d : ℝ), 0 < d → (∀ u, d ≤ ∑ v ∈ D.outNbrs u, w v) →
      ∀ (vstar : Fin n), (∀ u, ψ u ≤ ψ vstar) →
      (∃ ord : Fin n → ℕ, ∀ x ∈ D.inNbrs vstar, ∀ y ∈ D.inNbrs vstar, D.adj x y = true → ord x < ord y) →
      w vstar + (Real.sqrt 5 + Real.log ((1 + Real.sqrt 5) / 2)) * d ≤ ∑ u, w u) ∧
    -- (5C) 5-line zero-calculus Motzkin–Straus Cyclic-`I_D(v*)` floor `5/2 + 1/(2k)`
    (∀ {n k : ℕ}, 0 < n → 1 ≤ k → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∀ (w ψ : Fin n → ℝ), (∀ u, 0 < w u) → (∀ u, 0 < ψ u) →
      (∀ v, (∑ u ∈ D.outNbrs v, w u) * ψ v = ∑ u ∈ D.inNbrs v, w u * ψ u) →
      ∀ (d : ℝ), 0 < d → (∀ u, d ≤ ∑ v ∈ D.outNbrs u, w v) →
      ∀ (vstar : Fin n), (∀ u, ψ u ≤ ψ vstar) →
      (∀ S : Finset (Fin n), S ⊆ D.inNbrs vstar →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → D.adj x y = true ∨ D.adj y x = true) → S.card ≤ k) →
      w vstar + (5 / 2 + 1 / (2 * (k : ℝ))) * d ≤ ∑ u, w u) :=
  ⟨fun hn D hfree w hw d hd hmin => m51_goldenSquare hn D hfree w hw d hd hmin,
   fun D hfree w hw d v z₀ hdv hdv_in hdz hz₀ hsink => by
     have h4 := m51_four_disj D hfree w hw v z₀ hz₀
     have hsdiff_eq : D.outNbrs z₀ \ D.outNbrs v = D.outNbrs z₀ := by
       ext u; simp only [Finset.mem_sdiff, and_iff_left_iff_imp]
       intro huO hO; have := hsink u hO; rw [(Finset.mem_filter.mp huO).2] at this; cases this
     rw [hsdiff_eq] at h4; linarith,
   fun hn D hfree w ψ hw hψ hstat d hd hmin vstar hmax hacyc =>
     m51_acyclicID_floor hn D hfree w ψ hw hψ hstat d hd hmin vstar hmax hacyc,
   fun hn hk D hfree w ψ hw hψ hstat d hd hmin vstar hmax hclique =>
     m51_motzkinStraus_cyclicID_floor hn hk D hfree w ψ hw hψ hstat d hd hmin vstar hmax hclique⟩

/-! ==========================================================================
    PART 3 — SINGLE-VERTEX BALANCE `QFree(2)` RIGIDITY & MARKOV TT-DENSITY
             FLOOR (`Live Gate 9`, `V77` Suite 1)
    ========================================================================== -/

/-- Strict non-arc 2-out-neighborhood `N_2^+(i) = B_2^+(i) \ O(i)` (`V77` §2). -/
def strictTwoOut {n : ℕ} (G : OrientedDigraph n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => G.cumBall 2 i j = true ∧ G.adj i j = false

/-- Strict non-arc 2-in-neighborhood `N_2^-(i) = B_2^-(i) \ I(i)` (`V77` §2). -/
def strictTwoIn {n : ℕ} (G : OrientedDigraph n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => G.cumBall 2 j i = true ∧ G.adj j i = false

/-- Exact integer single-vertex balance row sum
    `R_G(i) = 2 (M(3/2) 1)_i = 4 d^+(i) - 2 d^-(i) - n_2^+(i) - n_2^-(i)` (`V77` §2). -/
def svbRow {n : ℕ} (G : OrientedDigraph n) (i : Fin n) : ℤ :=
  4 * ((G.outNbrs i).card : ℤ) - 2 * ((G.inNbrs i).card : ℤ) -
    ((strictTwoOut G i).card : ℤ) - ((strictTwoIn G i).card : ℤ)

/-- **Theorem `V77-1A` (Exact `2 M(3/2) 1 = R_G`, Conservation, Parity, Ratio Ceiling, &
    Vertex-Minimal Strong Connectivity — ALL on `QFree(2)`!):**
    1. `2 * ((G.eLambdaMat (3 / 2)).mulVec 1 i) = (svbRow G i : ℝ)` on EVERY oriented digraph `G`.
    2. Global sum identity `∑ i, svbRow G i = 2 * |A(G)| - 2 * |N_2(G)|`.
    3. Exact `(SVB-3)` consequences (`svbRow G i = if i = r then 4 else 0`):
       `|N_2(G)| + 2 = |A(G)|`, `|H_2(G)| + 2 = 2 |A(G)|`, `n_2^+(i) ≡ n_2^-(i) (mod 2)`,
       `d^-(i) ≤ 2 d^+(i) - 2·1_{i=r}`, and `2 ≤ d^+(r)`.
    4. Vertex-minimal `(SVB-RELAX)` `QFree(2)` digraph is **strongly connected**! -/
theorem svb_conservation_parity_and_minimal_sc :
    -- (1) Exact matrix identity `2 (M(3/2) 1)_i = R_G(i)` on ALL `QFree(2)` digraphs
    (∀ {n : ℕ} (G : OrientedDigraph n) (i : Fin n),
      2 * ((G.eLambdaMat (3 / 2)).mulVec (fun _ => (1 : ℝ)) i) = (svbRow G i : ℝ)) ∧
    -- (2) Global conservation identity `∑_i R_G(i) = 2 (|A| - |N_2|)`
    (∀ {n : ℕ} (G : OrientedDigraph n),
      ∑ i : Fin n, svbRow G i =
        2 * ((∑ i : Fin n, (G.outNbrs i).card : ℕ) : ℤ) -
        2 * ((∑ i : Fin n, (strictTwoOut G i).card : ℕ) : ℤ)) ∧
    -- (3) Exact `(SVB-3)` conservation, parity, degree ratio ceiling, & `d^+(r) ≥ 2`
    (∀ {n : ℕ} (G : OrientedDigraph n) (r : Fin n),
      (∀ i : Fin n, svbRow G i = if i = r then 4 else 0) →
      (∑ i : Fin n, (strictTwoOut G i).card) + 2 = (∑ i : Fin n, (G.outNbrs i).card) ∧
      (∀ i : Fin n, (strictTwoOut G i).card % 2 = (strictTwoIn G i).card % 2) ∧
      (∀ i : Fin n, (G.inNbrs i).card + (if i = r then 2 else 0) ≤ 2 * (G.outNbrs i).card) ∧
      2 ≤ (G.outNbrs r).card) ∧
    -- (4) Vertex-minimal `(SVB-RELAX)` `QFree(2)` digraph is strongly connected
    (∀ {n : ℕ} (G : OrientedDigraph n),
      (∀ i : Fin n, 0 ≤ svbRow G i) → (0 < ∑ i : Fin n, svbRow G i) →
      (∀ S : Finset (Fin n), S.Nonempty → S.card < n →
        ¬((∀ i : Fin S.card, 0 ≤ svbRow (inducedSub G S) i) ∧
          0 < ∑ i : Fin S.card, svbRow (inducedSub G S) i)) →
      IsStronglyConnected G) := by
  -- Helper: `∑_i d^+(i) = ∑_i d^-(i)` and `∑_i n_2^+(i) = ∑_i n_2^-(i)`!
  have hdeg_bal : ∀ {n : ℕ} (G : OrientedDigraph n),
      (∑ i : Fin n, (G.inNbrs i).card) = ∑ i : Fin n, (G.outNbrs i).card ∧
      (∑ i : Fin n, (strictTwoIn G i).card) = ∑ i : Fin n, (strictTwoOut G i).card := by
    intro n G; constructor
    · simp only [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]; exact Finset.sum_comm
    · simp only [strictTwoIn, strictTwoOut, Finset.card_filter]; exact Finset.sum_comm
  have hcons : ∀ {n : ℕ} (G : OrientedDigraph n),
      ∑ i : Fin n, svbRow G i =
        2 * ((∑ i : Fin n, (G.outNbrs i).card : ℕ) : ℤ) -
        2 * ((∑ i : Fin n, (strictTwoOut G i).card : ℕ) : ℤ) := by
    intro n G
    simp only [svbRow, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∑ i : Fin n, ((G.inNbrs i).card : ℤ)) = ((∑ i : Fin n, (G.outNbrs i).card : ℕ) : ℤ) := by
      rw [← Nat.cast_sum, (hdeg_bal G).1]
    have h2 : (∑ i : Fin n, ((strictTwoIn G i).card : ℤ)) = ((∑ i : Fin n, (strictTwoOut G i).card : ℕ) : ℤ) := by
      rw [← Nat.cast_sum, (hdeg_bal G).2]
    have h3 : (∑ i : Fin n, ((G.outNbrs i).card : ℤ)) = ((∑ i : Fin n, (G.outNbrs i).card : ℕ) : ℤ) := by
      rw [← Nat.cast_sum]
    have h4 : (∑ i : Fin n, ((strictTwoOut G i).card : ℤ)) = ((∑ i : Fin n, (strictTwoOut G i).card : ℕ) : ℤ) := by
      rw [← Nat.cast_sum]
    rw [h1, h2, h3, h4]; ring
  refine ⟨?_, hcons, ?_, ?_⟩
  · -- (1) `2 * ((G.eLambdaMat (3/2)).mulVec 1 i) = svbRow G i`
    intro n G i
    have hmat : ∀ j : Fin n, 2 * G.eLambdaMat (3 / 2) i j =
        4 * (if G.adj i j = true then (1 : ℝ) else 0) -
        2 * (if G.adj j i = true then (1 : ℝ) else 0) -
        (if G.cumBall 2 i j = true ∧ G.adj i j = false then (1 : ℝ) else 0) -
        (if G.cumBall 2 j i = true ∧ G.adj j i = false then (1 : ℝ) else 0) := fun j => by
      rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]
      have hcb_of_adj : ∀ a b : Fin n, G.adj a b = true → G.cumBall 2 a b = true := fun a b hab =>
        (G.cumBall_eq_true_iff 2 a b).mpr ⟨1, le_rfl, by omega, b, hab, rfl⟩
      simp only [OrientedDigraph.adjMat, OrientedDigraph.twoBallMat, Matrix.of_apply]
      by_cases hij : G.adj i j = true <;> by_cases hji : G.adj j i = true
      · exfalso; rw [G.antisymm i j hij] at hji; cases hji
      · have hcb_ij := hcb_of_adj i j hij
        by_cases hcb_ji : G.cumBall 2 j i = true <;> simp [hij, hji, hcb_ij, hcb_ji] <;> ring
      · have hcb_ji := hcb_of_adj j i hji
        by_cases hcb_ij : G.cumBall 2 i j = true <;> simp [hij, hji, hcb_ij, hcb_ji] <;> ring
      · by_cases hcb_ij : G.cumBall 2 i j = true <;> by_cases hcb_ji : G.cumBall 2 j i = true <;>
          simp [hij, hji, hcb_ij, hcb_ji]; ring
    simp only [Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum]
    simp_rw [hmat, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc1 : (∑ j : Fin n, if G.adj i j = true then (1 : ℝ) else 0) = ((G.outNbrs i).card : ℝ) := by
      rw [OrientedDigraph.outNbrs, Finset.card_filter]; simp
    have hc2 : (∑ j : Fin n, if G.adj j i = true then (1 : ℝ) else 0) = ((G.inNbrs i).card : ℝ) := by
      rw [OrientedDigraph.inNbrs, Finset.card_filter]; simp
    have hc3 : (∑ j : Fin n, if G.cumBall 2 i j = true ∧ G.adj i j = false then (1 : ℝ) else 0) = ((strictTwoOut G i).card : ℝ) := by
      rw [strictTwoOut, Finset.card_filter]; simp
    have hc4 : (∑ j : Fin n, if G.cumBall 2 j i = true ∧ G.adj j i = false then (1 : ℝ) else 0) = ((strictTwoIn G i).card : ℝ) := by
      rw [strictTwoIn, Finset.card_filter]; simp
    rw [hc1, hc2, hc3, hc4]; simp only [svbRow]; push_cast; ring
  · -- (3) Exact `(SVB-3)` consequences
    intro n G r hSVB
    have hsum4 : ∑ i : Fin n, svbRow G i = 4 := by
      simp_rw [hSVB]; rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ r)]
    have hN2 : (∑ i : Fin n, (strictTwoOut G i).card) + 2 = ∑ i : Fin n, (G.outNbrs i).card := by
      have hc := hcons G; rw [hsum4] at hc; omega
    have hpar : ∀ i : Fin n, (strictTwoOut G i).card % 2 = (strictTwoIn G i).card % 2 := fun i => by
      have hi := hSVB i; dsimp only [svbRow] at hi; split_ifs at hi <;> omega
    have hdeg : ∀ i : Fin n, (G.inNbrs i).card + (if i = r then 2 else 0) ≤ 2 * (G.outNbrs i).card := fun i => by
      have hi := hSVB i; dsimp only [svbRow] at hi
      by_cases hir : i = r <;> simp only [hir, ↓reduceIte] at hi ⊢ <;> omega
    have hdr : 2 ≤ (G.outNbrs r).card := by
      by_contra hlt
      have hr0 := hSVB r; dsimp only [svbRow] at hr0; simp only [↓reduceIte] at hr0
      have hdr1 : (G.outNbrs r).card = 1 := by omega
      have hn2p0 : (strictTwoOut G r).card = 0 := by omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdr1
      have hv_mem : v ∈ G.outNbrs r := hv.symm ▸ Finset.mem_singleton_self v
      have hrv : G.adj r v = true := (Finset.mem_filter.mp hv_mem).2
      have hv_out0 : (G.outNbrs v).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hvw : G.adj v w = true := (Finset.mem_filter.mp hw).2
        have hwr : w ≠ r := fun h => by subst w; rw [G.antisymm r v hrv] at hvw; cases hvw
        have hwv : w ≠ v := fun h => by subst h; rw [G.irrefl] at hvw; cases hvw
        have hrw_f : G.adj r w = false := by
          rw [Bool.eq_false_iff]; intro hrw
          have hwO : w ∈ G.outNbrs r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrw⟩
          rw [hv, Finset.mem_singleton] at hwO; exact hwv hwO
        have hw_in : w ∈ strictTwoOut G r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (G.cumBall_eq_true_iff 2 r w).mpr ⟨2, by omega, le_rfl, v, hrv, w, hvw, rfl⟩, hrw_f⟩
        have hpos : 0 < (strictTwoOut G r).card := Finset.card_pos.mpr ⟨w, hw_in⟩
        omega
      have hv_in1 : 1 ≤ (G.inNbrs v).card := Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrv⟩⟩
      have hvr : v ≠ r := fun h => by subst h; rw [G.irrefl] at hrv; cases hrv
      have hRv := hSVB v; dsimp only [svbRow] at hRv; simp only [hvr, ↓reduceIte, hv_out0] at hRv
      omega
    exact ⟨hN2, hpar, hdeg, hdr⟩
  · -- (4) Vertex-minimal `(SVB-RELAX)` `QFree(2)` digraph is strongly connected!
    intro n G hnn hpos hmin
    by_contra hnotSC
    unfold IsStronglyConnected at hnotSC; push Not at hnotSC
    obtain ⟨u0, v0, hno_path⟩ := hnotSC
    -- Let `S := {w | ∃ k, G.hasWalk k u0 w}` (nonempty proper out-closed set!)
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun w => ∃ k : ℕ, G.hasWalk k u0 w
    have hSne : S.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩⟩
    have hv0_notS : v0 ∉ S := fun h => by
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp h).2; exact hno_path k hk
    have hS_lt : S.card < n := by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun heq => hv0_notS (heq ▸ Finset.mem_univ v0)⟩)
      simpa using this
    have hS_closed : ∀ u ∈ S, ∀ w : Fin n, G.adj u w = true → w ∈ S := fun u hu w huw => by
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, G.hasWalk_trans hk ⟨w, huw, rfl⟩⟩
    let GS := inducedSub G S
    let emb : Fin S.card → Fin n := fun i => (S.equivFin.symm i).1
    have hemb_inj : Function.Injective emb := fun i j h => S.equivFin.symm.injective (Subtype.ext h)
    -- For every `i : Fin S.card`, `GS` preserves `d⁺` and `n₂⁺`, and only decreases `d⁻` and `n₂⁻`!
    have hGS_cmp : ∀ i : Fin S.card,
        (GS.outNbrs i).card = (G.outNbrs (emb i)).card ∧
        (strictTwoOut GS i).card = (strictTwoOut G (emb i)).card ∧
        (GS.inNbrs i).card ≤ (G.inNbrs (emb i)).card ∧
        (strictTwoIn GS i).card ≤ (strictTwoIn G (emb i)).card := fun i => by
      have hiS : emb i ∈ S := (S.equivFin.symm i).2
      have hcb_iff : ∀ j : Fin S.card, GS.cumBall 2 i j = true ↔ G.cumBall 2 (emb i) (emb j) = true := fun j => by
        rw [GS.cumBall_eq_true_iff, G.cumBall_eq_true_iff]
        constructor
        · rintro ⟨t, ht1, ht2, hw⟩
          have ht12 : t = 1 ∨ t = 2 := by omega
          rcases ht12 with rfl | rfl
          · obtain ⟨z, hiz, hzj⟩ := hw; change z = j at hzj; subst z
            exact ⟨1, le_rfl, by omega, emb j, hiz, rfl⟩
          · obtain ⟨z, hiz, w, hzw, hwj⟩ := hw; change w = j at hwj; subst w
            exact ⟨2, by omega, le_rfl, emb z, hiz, emb j, hzw, rfl⟩
        · rintro ⟨t, ht1, ht2, hw⟩
          have ht12 : t = 1 ∨ t = 2 := by omega
          rcases ht12 with rfl | rfl
          · obtain ⟨z, hiz, hzj⟩ := hw; change z = emb j at hzj; subst hzj
            exact ⟨1, le_rfl, by omega, j, hiz, rfl⟩
          · obtain ⟨z, hiz, w, hzw, hwj⟩ := hw; change w = emb j at hwj; subst hwj
            have hzS : z ∈ S := hS_closed (emb i) hiS z hiz
            let kz := S.equivFin ⟨z, hzS⟩
            have hkz : emb kz = z := by simp [emb, kz]
            exact ⟨2, by omega, le_rfl, kz, by change G.adj (emb i) (emb kz) = true; rwa [hkz],
              j, by change G.adj (emb kz) (emb j) = true; rwa [hkz], rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine Finset.card_bij (fun j _ => emb j)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => hemb_inj h) (fun w hw => ?_)
        have huw := (Finset.mem_filter.mp hw).2
        have hwS : w ∈ S := hS_closed _ hiS w huw
        exact ⟨S.equivFin ⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [GS, inducedSub, inducedDigraph, emb] using huw⟩, by simp [emb]⟩
      · refine Finset.card_bij (fun j _ => emb j)
          (fun j hj => by
            obtain ⟨hcb, hf⟩ := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcb_iff j).mp hcb, hf⟩)
          (fun _ _ _ _ h => hemb_inj h) (fun w hw => ?_)
        obtain ⟨hcb, hf⟩ := (Finset.mem_filter.mp hw).2
        have hwS : w ∈ S := by
          obtain ⟨t, ht1, ht2, hwalk⟩ := (G.cumBall_eq_true_iff 2 (emb i) w).mp hcb
          have : t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl
          · obtain ⟨z, hiz, hzw⟩ := hwalk; change z = w at hzw; subst z; exact hS_closed _ hiS w hiz
          · obtain ⟨z, hiz, y, hzy, hyw⟩ := hwalk; change y = w at hyw; subst y
            exact hS_closed z (hS_closed _ hiS z hiz) w hzy
        let kw := S.equivFin ⟨w, hwS⟩
        have hkw : emb kw = w := by simp [emb, kw]
        refine ⟨kw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcb_iff kw).mpr (by rwa [hkw]), ?_⟩, hkw⟩
        change G.adj (emb i) (emb kw) = false; rwa [hkw]
      · refine Finset.card_le_card_of_injOn emb (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => hemb_inj h)
      · refine Finset.card_le_card_of_injOn emb (fun j hj => ?_) (fun _ _ _ _ h => hemb_inj h)
        obtain ⟨hcb, hf⟩ := (Finset.mem_filter.mp hj).2
        have hcb' : G.cumBall 2 (emb j) (emb i) = true := by
          obtain ⟨t, ht1, ht2, hw⟩ := (GS.cumBall_eq_true_iff 2 j i).mp hcb
          have : t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl
          · obtain ⟨z, h1, h2⟩ := hw; change z = i at h2; subst z; exact (G.cumBall_eq_true_iff 2 _ _).mpr ⟨1, le_rfl, by omega, emb i, h1, rfl⟩
          · obtain ⟨z, h1, y, h2, h3⟩ := hw; change y = i at h3; subst y; exact (G.cumBall_eq_true_iff 2 _ _).mpr ⟨2, by omega, le_rfl, emb z, h1, emb i, h2, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb', hf⟩
    have hGS_ge : ∀ i : Fin S.card, svbRow G (emb i) ≤ svbRow GS i := fun i => by
      obtain ⟨h1, h2, h3, h4⟩ := hGS_cmp i; dsimp only [svbRow]; omega
    have hGS_nn : ∀ i : Fin S.card, 0 ≤ svbRow GS i := fun i => (hnn (emb i)).trans (hGS_ge i)
    have hGS_sum0 : ∑ i : Fin S.card, svbRow GS i ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact hmin S hSne hS_lt ⟨hGS_nn, hgt⟩
    have hGS_all0 : ∀ i : Fin S.card, svbRow GS i = 0 ∧ svbRow G (emb i) = 0 := fun i => by
      have hle := Finset.single_le_sum (fun j _ => hGS_nn j) (Finset.mem_univ i)
      have hge := hGS_ge i; have hnn' := hnn (emb i); omega
    -- Hence NO arc crosses from `S^c` into `S` (`d_{GS}^-(i) = d_G^-(emb i)` for all `i`)!
    have hno_in : ∀ x : Fin n, x ∉ S → ∀ u ∈ S, G.adj x u = false := fun x hx u hu => by
      rw [Bool.eq_false_iff]; intro hxu
      let i := S.equivFin ⟨u, hu⟩
      have hi_eq : emb i = u := by simp [emb, i]
      obtain ⟨h1, h2, h3, h4⟩ := hGS_cmp i
      have hstrict : (GS.inNbrs i).card < (G.inNbrs (emb i)).card := by
        have hsub : (GS.inNbrs i).image emb ⊂ G.inNbrs (emb i) := Finset.ssubset_iff_subset_ne.mpr
          ⟨fun w hw => by obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
           fun heq => by
             have hxI : x ∈ G.inNbrs (emb i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hi_eq]⟩
             rw [← heq] at hxI; obtain ⟨j, _, hjx⟩ := Finset.mem_image.mp hxI
             exact hx (hjx ▸ (S.equivFin.symm j).2)⟩
        have hlt := Finset.card_lt_card hsub
        rwa [Finset.card_image_of_injective _ hemb_inj] at hlt
      have heq0 := hGS_all0 i; dsimp only [svbRow] at heq0; omega
    -- Therefore `S' := univ \ S` is an isolated component carrying ALL positive `svbRow`, contradicting minimality!
    let S' : Finset (Fin n) := Finset.univ \ S
    have hS'ne : S'.Nonempty := ⟨v0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv0_notS⟩⟩
    have hS'_lt : S'.card < n := by
      have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
      simp only [Finset.card_univ, Fintype.card_fin] at hcard; dsimp only [S']; omega
    let GS' := inducedSub G S'
    let emb' : Fin S'.card → Fin n := fun i => (S'.equivFin.symm i).1
    have hemb'_inj : Function.Injective emb' := fun i j h => S'.equivFin.symm.injective (Subtype.ext h)
    have hS'_iso : ∀ x ∈ S', ∀ w : Fin n, (G.adj x w = true → w ∈ S') ∧ (G.adj w x = true → w ∈ S') := fun x hx w => by
      have hxNotS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      refine ⟨fun hxw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hwS => by have := hno_in x hxNotS w hwS; rw [hxw] at this; cases this⟩,
        fun hwx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hwS => hxNotS (hS_closed w hwS x hwx)⟩⟩
    have hGS'_eq : ∀ i : Fin S'.card, svbRow GS' i = svbRow G (emb' i) := fun i => by
      have hiS' : emb' i ∈ S' := (S'.equivFin.symm i).2
      have hcb_out : ∀ j : Fin S'.card, GS'.cumBall 2 i j = true ↔ G.cumBall 2 (emb' i) (emb' j) = true := fun j => by
        rw [GS'.cumBall_eq_true_iff, G.cumBall_eq_true_iff]
        constructor
        · rintro ⟨t, ht1, ht2, hw⟩; have : t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl
          · obtain ⟨z, h1, h2⟩ := hw; change z = j at h2; subst z; exact ⟨1, le_rfl, by omega, emb' j, h1, rfl⟩
          · obtain ⟨z, h1, y, h2, h3⟩ := hw; change y = j at h3; subst y; exact ⟨2, by omega, le_rfl, emb' z, h1, emb' j, h2, rfl⟩
        · rintro ⟨t, ht1, ht2, hw⟩; have : t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl
          · obtain ⟨z, h1, h2⟩ := hw; change z = emb' j at h2; subst h2; exact ⟨1, le_rfl, by omega, j, h1, rfl⟩
          · obtain ⟨z, h1, y, h2, h3⟩ := hw; change y = emb' j at h3; subst h3
            have hzS' : z ∈ S' := (hS'_iso _ hiS' z).1 h1
            let kz := S'.equivFin ⟨z, hzS'⟩; have hkz : emb' kz = z := by simp [emb', kz]
            exact ⟨2, by omega, le_rfl, kz, by change G.adj (emb' i) (emb' kz) = true; rwa [hkz],
              j, by change G.adj (emb' kz) (emb' j) = true; rwa [hkz], rfl⟩
      have hcb_in : ∀ j : Fin S'.card, GS'.cumBall 2 j i = true ↔ G.cumBall 2 (emb' j) (emb' i) = true := fun j => by
        rw [GS'.cumBall_eq_true_iff, G.cumBall_eq_true_iff]
        constructor
        · rintro ⟨t, ht1, ht2, hw⟩; have : t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl
          · obtain ⟨z, h1, h2⟩ := hw; change z = i at h2; subst z; exact ⟨1, le_rfl, by omega, emb' i, h1, rfl⟩
          · obtain ⟨z, h1, y, h2, h3⟩ := hw; change y = i at h3; subst y; exact ⟨2, by omega, le_rfl, emb' z, h1, emb' i, h2, rfl⟩
        · rintro ⟨t, ht1, ht2, hw⟩; have : t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl
          · obtain ⟨z, h1, h2⟩ := hw; change z = emb' i at h2; subst h2; exact ⟨1, le_rfl, by omega, i, h1, rfl⟩
          · obtain ⟨z, h1, y, h2, h3⟩ := hw; change y = emb' i at h3; subst h3
            have hzS' : z ∈ S' := (hS'_iso _ hiS' z).2 h2
            let kz := S'.equivFin ⟨z, hzS'⟩; have hkz : emb' kz = z := by simp [emb', kz]
            exact ⟨2, by omega, le_rfl, kz, by change G.adj (emb' j) (emb' kz) = true; rwa [hkz],
              i, by change G.adj (emb' kz) (emb' i) = true; rwa [hkz], rfl⟩
      have hc1 : (GS'.outNbrs i).card = (G.outNbrs (emb' i)).card :=
        Finset.card_bij (fun j _ => emb' j) (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => hemb'_inj h) (fun w hw => by
            have huw := (Finset.mem_filter.mp hw).2; have hwS' := (hS'_iso _ hiS' w).1 huw
            exact ⟨S'.equivFin ⟨w, hwS'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [GS', inducedSub, inducedDigraph, emb'] using huw⟩, by simp [emb']⟩)
      have hc2 : (GS'.inNbrs i).card = (G.inNbrs (emb' i)).card :=
        Finset.card_bij (fun j _ => emb' j) (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => hemb'_inj h) (fun w hw => by
            have hwu := (Finset.mem_filter.mp hw).2; have hwS' := (hS'_iso _ hiS' w).2 hwu
            exact ⟨S'.equivFin ⟨w, hwS'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [GS', inducedSub, inducedDigraph, emb'] using hwu⟩, by simp [emb']⟩)
      have hc3 : (strictTwoOut GS' i).card = (strictTwoOut G (emb' i)).card :=
        Finset.card_bij (fun j _ => emb' j)
          (fun j hj => by obtain ⟨hcb, hf⟩ := (Finset.mem_filter.mp hj).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcb_out j).mp hcb, hf⟩)
          (fun _ _ _ _ h => hemb'_inj h) (fun w hw => by
            obtain ⟨hcb, hf⟩ := (Finset.mem_filter.mp hw).2
            have hwS' : w ∈ S' := by
              obtain ⟨t, ht1, ht2, hwalk⟩ := (G.cumBall_eq_true_iff 2 (emb' i) w).mp hcb
              have : t = 1 ∨ t = 2 := by omega
              rcases this with rfl | rfl
              · obtain ⟨z, h1, h2⟩ := hwalk; change z = w at h2; subst z; exact (hS'_iso _ hiS' w).1 h1
              · obtain ⟨z, h1, y, h2, h3⟩ := hwalk; change y = w at h3; subst y; exact (hS'_iso z ((hS'_iso _ hiS' z).1 h1) w).1 h2
            let kw := S'.equivFin ⟨w, hwS'⟩; have hkw : emb' kw = w := by simp [emb', kw]
            exact ⟨kw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcb_out kw).mpr (by rwa [hkw]), by change G.adj (emb' i) (emb' kw) = false; rwa [hkw]⟩, hkw⟩)
      have hc4 : (strictTwoIn GS' i).card = (strictTwoIn G (emb' i)).card :=
        Finset.card_bij (fun j _ => emb' j)
          (fun j hj => by obtain ⟨hcb, hf⟩ := (Finset.mem_filter.mp hj).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcb_in j).mp hcb, hf⟩)
          (fun _ _ _ _ h => hemb'_inj h) (fun w hw => by
            obtain ⟨hcb, hf⟩ := (Finset.mem_filter.mp hw).2
            have hwS' : w ∈ S' := by
              obtain ⟨t, ht1, ht2, hwalk⟩ := (G.cumBall_eq_true_iff 2 w (emb' i)).mp hcb
              have : t = 1 ∨ t = 2 := by omega
              rcases this with rfl | rfl
              · obtain ⟨z, h1, h2⟩ := hwalk; change z = emb' i at h2; subst h2; exact (hS'_iso _ hiS' w).2 h1
              · obtain ⟨z, h1, y, h2, h3⟩ := hwalk; change y = emb' i at h3; subst h3; exact (hS'_iso z ((hS'_iso _ hiS' z).2 h2) w).2 h1
            let kw := S'.equivFin ⟨w, hwS'⟩; have hkw : emb' kw = w := by simp [emb', kw]
            exact ⟨kw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcb_in kw).mpr (by rwa [hkw]), by change G.adj (emb' kw) (emb' i) = false; rwa [hkw]⟩, hkw⟩)
      dsimp only [svbRow]; rw [hc1, hc2, hc3, hc4]
    have hsum_split : ∑ v : Fin n, svbRow G v = (∑ v ∈ S, svbRow G v) + ∑ v ∈ S', svbRow G v := by
      have hdisj : Disjoint S S' := Finset.disjoint_sdiff
      have hunion : S ∪ S' = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
      rw [← Finset.sum_union hdisj, hunion]
    have hS_zero : ∑ v ∈ S, svbRow G v = 0 := Finset.sum_eq_zero fun v hv => by
      have h := (hGS_all0 (S.equivFin ⟨v, hv⟩)).2; simpa [emb] using h
    have hS'_sum : ∑ i : Fin S'.card, svbRow GS' i = ∑ v ∈ S', svbRow G v := by
      simp_rw [hGS'_eq]; rw [← Finset.sum_coe_sort S' (svbRow G)]
      exact Equiv.sum_comp S'.equivFin.symm (fun x : {x // x ∈ S'} => svbRow G x.1)
    exact hmin S' hS'ne hS'_lt ⟨fun i => by rw [hGS'_eq]; exact hnn _, by linarith⟩

/-- **Theorem `V77-1B` (Universal `δ⁺ ≥ 2`, `Δ⁺ ≥ 3`, `fvs ≥ 2`, `fas ≥ 3`, & All `d`-Out-Regular
    `QFree(d)` Exclusion for `(SVB-RELAX)` on `QFree(2)`!):**
    On ANY strongly connected `QFree(2)` digraph `G` satisfying `(SVB-RELAX)` (`∀ i, 0 ≤ R_G(i)` and `∑ R_G > 0`):
    1. `∀ u, 2 ≤ (G.outNbrs u).card` (`δ⁺(G) ≥ 2`);
    2. `∃ u, 3 ≤ (G.outNbrs u).card` (`Δ⁺(G) ≥ 3`);
    3. Every feedback vertex set `S` has `2 ≤ S.card`, and every feedback arc set `F` has `3 ≤ F.card`;
    4. No `d`-out-regular `QFree(d)` digraph satisfies `(SVB-RELAX)`! -/
theorem svbRelax_rigidity_deg_fvs_fas_and_dOutReg :
    (∀ {n : ℕ} (G : OrientedDigraph n), IsStronglyConnected G →
      (∀ i : Fin n, 0 ≤ svbRow G i) → (0 < ∑ i : Fin n, svbRow G i) →
      (∀ u : Fin n, 2 ≤ (G.outNbrs u).card) ∧
      (∃ u : Fin n, 3 ≤ (G.outNbrs u).card) ∧
      (∀ S : Finset (Fin n),
        (∃ ord : Fin n → ℕ, ∀ u ∉ S, ∀ v ∉ S, G.adj u v = true → ord u < ord v) →
        2 ≤ S.card) ∧
      (∀ F : Finset (Fin n × Fin n),
        (∃ ord : Fin n → ℕ, ∀ u v : Fin n, G.adj u v = true → (u, v) ∉ F → ord u < ord v) →
        3 ≤ F.card)) ∧
    (∀ {n d : ℕ} (G : OrientedDigraph n), 1 ≤ d → ¬G.hasDirectedCycleLe d →
      (∀ u : Fin n, (G.outNbrs u).card = d) →
      (∀ i : Fin n, 0 ≤ svbRow G i) → ¬(0 < ∑ i : Fin n, svbRow G i)) := by
  constructor
  · intro n G hSC hnn hpos
    have hcons := svb_conservation_parity_and_minimal_sc.2.1 G
    -- First show `n ≥ 2` (from `∑ R_G > 0` ⇒ `|A| > 0` ⇒ `n ≥ 2`) and `δ⁺ ≥ 1, δ⁻ ≥ 1`!
    have hn_ge2 : 2 ≤ n := by
      by_contra hlt
      have hA0 : ∑ i : Fin n, (G.outNbrs i).card = 0 := Finset.sum_eq_zero fun i _ =>
        Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
          have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
          subst hij; have := (Finset.mem_filter.mp hj).2; rw [G.irrefl] at this; cases this)
      omega
    have hδp1 : ∀ u : Fin n, 1 ≤ (G.outNbrs u).card := fun u => by
      let v : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      have huv : u ≠ v := fun h => by
        have hval := congrArg Fin.val h; dsimp only [v] at hval; have hult := u.isLt
        by_cases hlt : u.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · rw [show u.val + 1 = n by omega, Nat.mod_self] at hval; omega
      obtain ⟨k, hk⟩ := hSC u v
      cases k with
      | zero => exact absurd hk huv
      | succ k' => obtain ⟨w, huw, _⟩ := hk; exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩
    have hδm1 : ∀ u : Fin n, 1 ≤ (G.inNbrs u).card := fun u => by
      let v : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hvu : v ≠ u := fun h => by
        have hval := congrArg Fin.val h; dsimp only [v] at hval; have hult := u.isLt
        by_cases hlt : u.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · rw [show u.val + 1 = n by omega, Nat.mod_self] at hval; omega
      obtain ⟨k, hk⟩ := hSC v u
      have hlast : ∀ (t : ℕ) (a b : Fin n), 1 ≤ t → G.hasWalk t a b → ∃ w, G.adj w b = true := by
        intro t; induction t with
        | zero => intro _ _ ht; omega
        | succ t ih =>
          intro a b _ ⟨z, haz, hzb⟩
          cases t with
          | zero => change z = b at hzb; subst hzb; exact ⟨a, haz⟩
          | succ t' => exact ih z b (by omega) hzb
      have hk1 : 1 ≤ k := by cases k with | zero => exact absurd hk hvu | succ _ => omega
      obtain ⟨w, hwu⟩ := hlast k v u hk1 hk
      exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩⟩
    -- (1) `δ⁺(G) ≥ 2`!
    have hδp2 : ∀ u : Fin n, 2 ≤ (G.outNbrs u).card := by
      let S1 : Finset (Fin n) := Finset.univ.filter fun u => (G.outNbrs u).card = 1
      have hS1_prop : ∀ u ∈ S1, (∀ v, G.adj u v = true → v ∈ S1) ∧ svbRow G u = 0 := by
        intro u huS1
        have hdu1 : (G.outNbrs u).card = 1 := (Finset.mem_filter.mp huS1).2
        obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hdu1
        have hv_mem : v ∈ G.outNbrs u := hv_eq.symm ▸ Finset.mem_singleton_self v
        have huv : G.adj u v = true := (Finset.mem_filter.mp hv_mem).2
        have hOv_sub : G.outNbrs v ⊆ strictTwoOut G u := fun w hw => by
          have hvw := (Finset.mem_filter.mp hw).2
          have hwu : w ≠ u := fun h => by subst w; rw [G.antisymm u v huv] at hvw; cases hvw
          have hwv : w ≠ v := fun h => by subst h; rw [G.irrefl] at hvw; cases hvw
          have huw_f : G.adj u w = false := by
            rw [Bool.eq_false_iff]; intro huw
            have : w ∈ G.outNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
            rw [hv_eq, Finset.mem_singleton] at this; exact hwv this
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.cumBall_eq_true_iff 2 u w).mpr ⟨2, by omega, le_rfl, v, huv, w, hvw, rfl⟩, huw_f⟩
        have hn2p_ge : (G.outNbrs v).card ≤ (strictTwoOut G u).card := Finset.card_le_card hOv_sub
        have hdv1 := hδp1 v
        have hdu_in1 := hδm1 u
        have hRu := hnn u; dsimp only [svbRow] at hRu
        have hdu_in_eq1 : (G.inNbrs u).card = 1 := by omega
        obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hdu_in_eq1
        have hp_mem : p ∈ G.inNbrs u := hp_eq.symm ▸ Finset.mem_singleton_self p
        have hpu : G.adj p u = true := (Finset.mem_filter.mp hp_mem).2
        have hIp_sub : G.inNbrs p ⊆ strictTwoIn G u := fun q hq => by
          have hqp := (Finset.mem_filter.mp hq).2
          have hqp_ne : q ≠ p := fun h => by subst h; rw [G.irrefl] at hqp; cases hqp
          have hqu_f : G.adj q u = false := by
            rw [Bool.eq_false_iff]; intro hqu
            have : q ∈ G.inNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqu⟩
            rw [hp_eq, Finset.mem_singleton] at this; exact hqp_ne this
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.cumBall_eq_true_iff 2 q u).mpr ⟨2, by omega, le_rfl, p, hqp, u, hpu, rfl⟩, hqu_f⟩
        have hn2m_ge : 1 ≤ (strictTwoIn G u).card := (hδm1 p).trans (Finset.card_le_card hIp_sub)
        have hdv_eq1 : (G.outNbrs v).card = 1 := by omega
        have hRu0 : svbRow G u = 0 := by dsimp only [svbRow]; omega
        refine ⟨fun w huw => ?_, hRu0⟩
        have hwv : w = v := by
          have : w ∈ G.outNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
          rwa [hv_eq, Finset.mem_singleton] at this
        subst hwv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv_eq1⟩
      intro u
      by_contra hlt
      have huS1 : u ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hδp1 u; omega⟩
      have hallS1 : ∀ w : Fin n, w ∈ S1 := fun w => by
        obtain ⟨k, hk⟩ := hSC u w
        have hwalk_S1 : ∀ t a b, G.hasWalk t a b → a ∈ S1 → b ∈ S1 := by
          intro t; induction t with
          | zero => intro a b hab ha; change a = b at hab; rwa [← hab]
          | succ t ih => intro a b ⟨z, haz, hzb⟩ ha; exact ih z b hzb ((hS1_prop a ha).1 z haz)
        exact hwalk_S1 k u w hk huS1
      have hsum0 : ∑ w : Fin n, svbRow G w = 0 := Finset.sum_eq_zero fun w _ => (hS1_prop w (hallS1 w)).2
      omega
    -- (2) `Δ⁺(G) ≥ 3`!
    have hΔp3 : ∃ u : Fin n, 3 ≤ (G.outNbrs u).card := by
      by_contra hall; push Not at hall
      have h2reg : ∀ u : Fin n, (G.outNbrs u).card = 2 := fun u => by have := hδp2 u; have := hall u; omega
      have hn2_ge2 : ∀ u : Fin n, 2 ≤ (strictTwoOut G u).card := fun u => by
        obtain ⟨x, y, hxy, hOeq⟩ := Finset.card_eq_two.mp (h2reg u)
        have hx_mem : x ∈ G.outNbrs u := hOeq.symm ▸ Finset.mem_insert_self x {y}
        have hy_mem : y ∈ G.outNbrs u := hOeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        have hux : G.adj u x = true := (Finset.mem_filter.mp hx_mem).2
        have huy : G.adj u y = true := (Finset.mem_filter.mp hy_mem).2
        have hpick : ∃ a b : Fin n, G.outNbrs u = {a, b} ∧ G.adj u a = true ∧ G.adj a b = false := by
          by_cases h : G.adj x y = true
          · exact ⟨y, x, by rw [hOeq, Finset.pair_comm], huy, G.antisymm x y h⟩
          · exact ⟨x, y, hOeq, hux, Bool.eq_false_iff.mpr h⟩
        obtain ⟨a, b, hOab, hua, hab_f⟩ := hpick
        have hsub : G.outNbrs a ⊆ strictTwoOut G u := fun w hw => by
          have haw := (Finset.mem_filter.mp hw).2
          have hwa : w ≠ a := fun h => by subst h; rw [G.irrefl] at haw; cases haw
          have hwb : w ≠ b := fun h => by subst h; rw [hab_f] at haw; cases haw
          have huw_f : G.adj u w = false := by
            rw [Bool.eq_false_iff]; intro huw
            have : w ∈ G.outNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
            rw [hOab, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl; exact hwa rfl; exact hwb rfl
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.cumBall_eq_true_iff 2 u w).mpr ⟨2, by omega, le_rfl, a, hua, w, haw, rfl⟩, huw_f⟩
        exact (h2reg a).symm.trans_le (Finset.card_le_card hsub)
      have hsum_le : ∑ u : Fin n, (G.outNbrs u).card ≤ ∑ u : Fin n, (strictTwoOut G u).card :=
        Finset.sum_le_sum fun u _ => by rw [h2reg u]; exact hn2_ge2 u
      omega
    -- (3a) `fvs(G) ≥ δ⁺(G) ≥ 2`!
    have hfvs : ∀ S : Finset (Fin n),
        (∃ ord : Fin n → ℕ, ∀ u ∉ S, ∀ v ∉ S, G.adj u v = true → ord u < ord v) → 2 ≤ S.card := by
      intro S ⟨ord, hord⟩
      by_cases hrem : (Finset.univ \ S).Nonempty
      · obtain ⟨x, hxR, hxMax⟩ := Finset.exists_max_image (Finset.univ \ S) ord hrem
        have hxNotS : x ∉ S := (Finset.mem_sdiff.mp hxR).2
        have hsub : G.outNbrs x ⊆ S := fun y hy => by
          by_contra hyNotS
          have h1 := hord x hxNotS y hyNotS (Finset.mem_filter.mp hy).2
          have h2 := hxMax y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyNotS⟩)
          omega
        exact (hδp2 x).trans (Finset.card_le_card hsub)
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem
        have := Finset.card_le_card hrem; simp only [Finset.card_univ, Fintype.card_fin] at this; omega
    -- (3b) `fas(G) ≥ C(δ⁺ + 1, 2) ≥ 3`!
    have hfas : ∀ F : Finset (Fin n × Fin n),
        (∃ ord : Fin n → ℕ, ∀ u v : Fin n, G.adj u v = true → (u, v) ∉ F → ord u < ord v) → 3 ≤ F.card := by
      intro F ⟨ord, hord⟩
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨v1, _, hv1Max⟩ := Finset.exists_max_image Finset.univ ord hne
      have hrem_ne : (Finset.univ.erase v1).Nonempty := by
        have hc : (Finset.univ.erase v1).card = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        exact Finset.card_pos.mp (by omega)
      obtain ⟨v2, hv2E, hv2Max⟩ := Finset.exists_max_image (Finset.univ.erase v1) ord hrem_ne
      have hv2_ne : v2 ≠ v1 := (Finset.mem_erase.mp hv2E).1
      -- Every arc `(v1, w)` MUST lie in `F` (2 arcs), AND every arc `(v2, w)` with `w ≠ v1` MUST lie in `F` (`≥ 1` arc)!
      let F1 : Finset (Fin n × Fin n) := (G.outNbrs v1).image fun w => (v1, w)
      let F2 : Finset (Fin n × Fin n) := ((G.outNbrs v2).erase v1).image fun w => (v2, w)
      have hF1_sub : F1 ⊆ F := fun p hp => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
        by_contra hnot
        have h1 := hord v1 w (Finset.mem_filter.mp hw).2 hnot
        have h2 := hv1Max w (Finset.mem_univ w)
        omega
      have hF2_sub : F2 ⊆ F := fun p hp => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hwne, hwO⟩ := Finset.mem_erase.mp hw
        by_contra hnot
        have h1 := hord v2 w (Finset.mem_filter.mp hwO).2 hnot
        have h2 := hv2Max w (Finset.mem_erase.mpr ⟨hwne, Finset.mem_univ w⟩)
        omega
      have hdisj : Disjoint F1 F2 := Finset.disjoint_left.mpr fun p hp1 hp2 => by
        obtain ⟨w1, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨w2, _, hEq⟩ := Finset.mem_image.mp hp2
        exact hv2_ne (congrArg Prod.fst hEq)
      have hc1 : 2 ≤ F1.card := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]; exact hδp2 v1
      have hc2 : 1 ≤ F2.card := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
        have h := Finset.card_erase_le (s := G.outNbrs v2) (a := v1)
        by_cases hmem : v1 ∈ G.outNbrs v2
        · rw [Finset.card_erase_of_mem hmem]; have := hδp2 v2; omega
        · rw [Finset.erase_eq_of_notMem hmem]; have := hδp2 v2; omega
      have htot := Finset.card_le_card (Finset.union_subset hF1_sub hF2_sub)
      rw [Finset.card_union_of_disjoint hdisj] at htot; omega
    exact ⟨hδp2, hΔp3, hfvs, hfas⟩
  · -- (4) All `d`-out-regular `QFree(d)` exclusion!
    intro n d G hd hQ hreg _ hpos
    have hcons := svb_conservation_parity_and_minimal_sc.2.1 G
    -- For every `u`, `G[O(u)]` has `d` vertices and is `QFree(d)`, hence has a sink `x ∈ O(u)`!
    have hn2_ge : ∀ u : Fin n, d ≤ (strictTwoOut G u).card := fun u => by
      have hex_sink : ∃ x ∈ G.outNbrs u, ∀ y ∈ G.outNbrs u, G.adj x y = false := by
        by_contra hno; push Not at hno
        have hstep : ∀ x ∈ G.outNbrs u, ∃ y ∈ G.outNbrs u, G.adj x y = true := fun x hx => by
          obtain ⟨y, hy, hxy⟩ := hno x hx; exact ⟨y, hy, by cases h' : G.adj x y <;> simp_all⟩
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [hreg u]; omega : 0 < (G.outNbrs u).card)
        let next : {x // x ∈ G.outNbrs u} → {x // x ∈ G.outNbrs u} := fun x =>
          ⟨(hstep x.1 x.2).choose, (hstep x.1 x.2).choose_spec.1⟩
        let seq : ℕ → {x // x ∈ G.outNbrs u} := fun t => next^[t] ⟨x0, hx0⟩
        have hcard_fin : Fintype.card {x // x ∈ G.outNbrs u} = d := by rw [Fintype.card_coe, hreg u]
        have hnot_inj : ¬Function.Injective (fun i : Fin (d + 1) => seq i.val) := fun hinj => by
          have hle := Fintype.card_le_of_injective _ hinj
          rw [Fintype.card_fin, hcard_fin] at hle; omega
        unfold Function.Injective at hnot_inj; push Not at hnot_inj
        obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
        wlog hlt : i.val < j.val generalizing i j
        · exact this j i hij_eq.symm hij_ne.symm (by have := Fin.ext_iff.not.mp hij_ne; omega)
        have hwalk : ∀ t : ℕ, ∀ z : {x // x ∈ G.outNbrs u}, G.hasWalk t z.1 (next^[t] z).1 := fun t => by
          induction t with
          | zero => intro z; rfl
          | succ t ih =>
            intro z; rw [Function.iterate_succ_apply]
            exact ⟨(next z).1, (hstep z.1 z.2).choose_spec.2, ih (next z)⟩
        have hcyc : G.hasWalk (j.val - i.val) (seq i.val).1 (seq i.val).1 := by
          have hiter : next^[j.val - i.val] (seq i.val) = seq j.val := by
            dsimp only [seq]; rw [← Function.iterate_add_apply, show j.val - i.val + i.val = j.val by omega]
          have hw := hwalk (j.val - i.val) (seq i.val)
          rwa [hiter, ← hij_eq] at hw
        exact hQ ⟨j.val - i.val, by omega, by have := j.isLt; omega, (seq i.val).1, hcyc⟩
      obtain ⟨x, hxO, hxsink⟩ := hex_sink
      have hux : G.adj u x = true := (Finset.mem_filter.mp hxO).2
      have hsub : G.outNbrs x ⊆ strictTwoOut G u := fun w hw => by
        have hxw := (Finset.mem_filter.mp hw).2
        have huw_f : G.adj u w = false := by
          rw [Bool.eq_false_iff]; intro huw
          have := hxsink w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩); rw [hxw] at this; cases this
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (G.cumBall_eq_true_iff 2 u w).mpr ⟨2, by omega, le_rfl, x, hux, w, hxw, rfl⟩, huw_f⟩
      exact (hreg x).symm.trans_le (Finset.card_le_card hsub)
    have hsum_le : ∑ u : Fin n, (G.outNbrs u).card ≤ ∑ u : Fin n, (strictTwoOut G u).card :=
      Finset.sum_le_sum fun u _ => by rw [hreg u]; exact hn2_ge u
    omega

/-- **Theorem `V77-1C` (Exact Markov TT-Density Floor `markov_tt_density_floor_m32` on `QFree(2)`!):**
    For ANY `QFree(2)` digraph `G` with `δ⁺(G) ≥ 1, δ⁻(G) ≥ 1` and positive stationary distribution
    `π > 0` of the simple random walk `P(u, v) = A_{uv} / d⁺(u)`, defining the forward & reverse
    Markov-averaged transitive-triangle overlaps `τ̄⁺(u), τ̄⁻(v)` and reverse-kernel KL divergence
    `klRevUnif(v) = D_KL(P*(v, ·) ‖ Unif_{I(v)})`:
    `∑_u (π_u / d⁺(u)) (τ̄⁺(u) + τ̄⁻(u)) ≥ ∑_u (π_u / d⁺(u)) R_G(u) + 3 ∑_v π_v D_KL(P*(v, ·) ‖ Unif_{I(v)})`!
    In particular, EVERY strongly connected `(SVB-RELAX)` or `(SVB-3)` `QFree(2)` digraph MUST contain transitive triangles! -/
theorem markov_tt_density_floor_m32 {n : ℕ} (G : OrientedDigraph n)
    (hdp : ∀ u : Fin n, 1 ≤ (G.outNbrs u).card) (hdm : ∀ u : Fin n, 1 ≤ (G.inNbrs u).card)
    (π : Fin n → ℝ) (hπ_pos : ∀ u, 0 < π u)
    (hπ_stat : ∀ v : Fin n, ∑ u ∈ G.inNbrs v, π u / ((G.outNbrs u).card : ℝ) = π v) :
    let P : Fin n → Fin n → ℝ := fun u v => if G.adj u v = true then 1 / ((G.outNbrs u).card : ℝ) else 0
    let Pstar : Fin n → Fin n → ℝ := fun v u => π u * P u v / π v
    let tauPlus : Fin n → ℝ := fun u => ∑ v ∈ G.outNbrs u, P u v * (((G.outNbrs u ∩ G.outNbrs v).card : ℕ) : ℝ)
    let tauMinus : Fin n → ℝ := fun v => ∑ u ∈ G.inNbrs v, Pstar v u * (((G.inNbrs u ∩ G.inNbrs v).card : ℕ) : ℝ)
    let klRevUnif : Fin n → ℝ := fun v => ∑ u ∈ G.inNbrs v, Pstar v u * Real.log (Pstar v u * ((G.inNbrs v).card : ℝ))
    (∑ u : Fin n, (π u / ((G.outNbrs u).card : ℝ)) * (svbRow G u : ℝ)) +
      3 * (∑ v : Fin n, π v * klRevUnif v) ≤
      ∑ u : Fin n, (π u / ((G.outNbrs u).card : ℝ)) * (tauPlus u + tauMinus u) := by
  intro P Pstar tauPlus tauMinus klRevUnif
  have hdpR : ∀ u : Fin n, (0 : ℝ) < ((G.outNbrs u).card : ℝ) := fun u => by exact_mod_cast hdp u
  have hdmR : ∀ u : Fin n, (0 : ℝ) < ((G.inNbrs u).card : ℝ) := fun u => by exact_mod_cast hdm u
  have hP_row : ∀ u : Fin n, ∑ v ∈ G.outNbrs u, P u v = 1 := fun u => by
    have hpt : ∀ v ∈ G.outNbrs u, P u v = 1 / ((G.outNbrs u).card : ℝ) := fun v hv => by
      simp [P, (Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (hdpR u).ne']
  have hPstar_row : ∀ v : Fin n, ∑ u ∈ G.inNbrs v, Pstar v u = 1 := fun v => by
    have hpt : ∀ u ∈ G.inNbrs v, Pstar v u = (π u / ((G.outNbrs u).card : ℝ)) / π v := fun u hu => by
      simp only [Pstar, P, (Finset.mem_filter.mp hu).2, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_div, hπ_stat v, div_self (hπ_pos v).ne']
  -- Step 1: Per-arc `n_2^+(u) ≥ d^+(v) - |O(u) ∩ O(v)|` and `n_2^-(v) ≥ d^-(u) - |I(u) ∩ I(v)|`!
  have hn2p_arc : ∀ u v : Fin n, G.adj u v = true →
      ((G.outNbrs v).card : ℝ) - ((G.outNbrs u ∩ G.outNbrs v).card : ℝ) ≤ ((strictTwoOut G u).card : ℝ) := fun u v huv => by
    have hsub : G.outNbrs v \ (G.outNbrs u ∩ G.outNbrs v) ⊆ strictTwoOut G u := fun w hw => by
      obtain ⟨hwOv, hwNot⟩ := Finset.mem_sdiff.mp hw
      have hvw := (Finset.mem_filter.mp hwOv).2
      have huw_f : G.adj u w = false := by
        rw [Bool.eq_false_iff]; intro huw
        exact hwNot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, hwOv⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (G.cumBall_eq_true_iff 2 u w).mpr ⟨2, by omega, le_rfl, v, huv, w, hvw, rfl⟩, huw_f⟩
    have hnat : (G.outNbrs v).card - (G.outNbrs u ∩ G.outNbrs v).card ≤ (strictTwoOut G u).card := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_sdiff_add_card_inter (G.outNbrs v) (G.outNbrs u ∩ G.outNbrs v)
      have h3 : G.outNbrs v ∩ (G.outNbrs u ∩ G.outNbrs v) = G.outNbrs u ∩ G.outNbrs v := by ext w; simp
      rw [h3] at h2; omega
    have hle_c : (G.outNbrs u ∩ G.outNbrs v).card ≤ (G.outNbrs v).card := Finset.card_le_card Finset.inter_subset_right
    have hR : (((G.outNbrs v).card - (G.outNbrs u ∩ G.outNbrs v).card : ℕ) : ℝ) ≤ ((strictTwoOut G u).card : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hle_c] at hR
  have hn2m_arc : ∀ u v : Fin n, G.adj u v = true →
      ((G.inNbrs u).card : ℝ) - ((G.inNbrs u ∩ G.inNbrs v).card : ℝ) ≤ ((strictTwoIn G v).card : ℝ) := fun u v huv => by
    have hsub : G.inNbrs u \ (G.inNbrs u ∩ G.inNbrs v) ⊆ strictTwoIn G v := fun z hz => by
      obtain ⟨hzIu, hzNot⟩ := Finset.mem_sdiff.mp hz
      have hzu := (Finset.mem_filter.mp hzIu).2
      have hzv_f : G.adj z v = false := by
        rw [Bool.eq_false_iff]; intro hzv
        exact hzNot (Finset.mem_inter.mpr ⟨hzIu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv⟩⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (G.cumBall_eq_true_iff 2 z v).mpr ⟨2, by omega, le_rfl, u, hzu, v, huv, rfl⟩, hzv_f⟩
    have hnat : (G.inNbrs u).card - (G.inNbrs u ∩ G.inNbrs v).card ≤ (strictTwoIn G v).card := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_sdiff_add_card_inter (G.inNbrs u) (G.inNbrs u ∩ G.inNbrs v)
      have h3 : G.inNbrs u ∩ (G.inNbrs u ∩ G.inNbrs v) = G.inNbrs u ∩ G.inNbrs v := by ext w; simp
      rw [h3] at h2; omega
    have hle_c : (G.inNbrs u ∩ G.inNbrs v).card ≤ (G.inNbrs u).card := Finset.card_le_card Finset.inter_subset_left
    have hR : (((G.inNbrs u).card - (G.inNbrs u ∩ G.inNbrs v).card : ℕ) : ℝ) ≤ ((strictTwoIn G v).card : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hle_c] at hR
  -- Step 2: Average over `P(u, ·)` and `P*(v, ·)`!
  have havg_p : ∀ u : Fin n,
      (∑ v ∈ G.outNbrs u, P u v * ((G.outNbrs v).card : ℝ)) ≤ ((strictTwoOut G u).card : ℝ) + tauPlus u := fun u => by
    have h1 : ∑ v ∈ G.outNbrs u, P u v * (((G.outNbrs v).card : ℝ) - ((G.outNbrs u ∩ G.outNbrs v).card : ℝ)) ≤
        ∑ v ∈ G.outNbrs u, P u v * ((strictTwoOut G u).card : ℝ) :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hn2p_arc u v (Finset.mem_filter.mp hv).2) (by dsimp [P]; split_ifs <;> positivity)
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP_row u, one_mul] at h1
    dsimp only [tauPlus]; linarith
  have havg_m : ∀ v : Fin n,
      (∑ u ∈ G.inNbrs v, Pstar v u * ((G.inNbrs u).card : ℝ)) ≤ ((strictTwoIn G v).card : ℝ) + tauMinus v := fun v => by
    have h1 : ∑ u ∈ G.inNbrs v, Pstar v u * (((G.inNbrs u).card : ℝ) - ((G.inNbrs u ∩ G.inNbrs v).card : ℝ)) ≤
        ∑ u ∈ G.inNbrs v, Pstar v u * ((strictTwoIn G v).card : ℝ) :=
      Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hn2m_arc u v (Finset.mem_filter.mp hu).2)
        (div_nonneg (mul_nonneg (hπ_pos u).le (by dsimp [P]; split_ifs <;> positivity)) (hπ_pos v).le)
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hPstar_row v, one_mul] at h1
    dsimp only [tauMinus]; linarith
  -- Step 3: Stationary arc-flow expectation identities (`∑_{u→v} π_u P_{uv} f(u) = ∑_u π_u f(u)` & same for `f(v)`)!
  let flow (u v : Fin n) : ℝ := π u * P u v
  have hflow_nn : ∀ u v, 0 ≤ flow u v := fun u v => mul_nonneg (hπ_pos u).le (by dsimp [P]; split_ifs <;> positivity)
  have hflow_u : ∀ f : Fin n → ℝ, ∑ u : Fin n, ∑ v : Fin n, flow u v * f u = ∑ u : Fin n, π u * f u := fun f => by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hpt : ∀ v : Fin n, flow u v * f u = (if G.adj u v = true then P u v else 0) * (π u * f u) := fun v => by
      dsimp only [flow, P]; by_cases h : G.adj u v = true <;> simp [h]; ring
    simp_rw [hpt, ← Finset.sum_mul, ← Finset.sum_filter]
    have heq : (Finset.univ.filter fun v : Fin n => G.adj u v = true) = G.outNbrs u := rfl
    rw [heq, hP_row u, one_mul]
  have hflow_v : ∀ f : Fin n → ℝ, ∑ u : Fin n, ∑ v : Fin n, flow u v * f v = ∑ v : Fin n, π v * f v := fun f => by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
    have hpt : ∀ u : Fin n, flow u v * f v = (if G.adj u v = true then π u / ((G.outNbrs u).card : ℝ) else 0) * f v := fun u => by
      dsimp only [flow, P]; by_cases h : G.adj u v = true
      · rw [ite_eq_left h, ite_eq_left h]; ring
      · rw [ite_eq_right h, ite_eq_right h]; ring
    simp_rw [hpt, ← Finset.sum_mul, ← Finset.sum_filter]
    have heq : (Finset.univ.filter fun u : Fin n => G.adj u v = true) = G.inNbrs v := rfl
    rw [heq, hπ_stat v]
  -- Step 4: Express `∑_v π_v klRevUnif(v) = ∑_u π_u log(d^-(u) / d^+(u))`!
  have hkl_eq : ∑ v : Fin n, π v * klRevUnif v =
      ∑ u : Fin n, π u * Real.log (((G.inNbrs u).card : ℝ) / ((G.outNbrs u).card : ℝ)) := by
    have hstep1 : ∑ v : Fin n, π v * klRevUnif v =
        ∑ u : Fin n, ∑ v : Fin n, flow u v * (Real.log (π u) - Real.log (π v) + Real.log ((G.inNbrs v).card : ℝ) - Real.log ((G.outNbrs u).card : ℝ)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [klRevUnif]
      have hsum_in : ∀ f : Fin n → ℝ, ∑ u ∈ G.inNbrs v, f u = ∑ u : Fin n, if G.adj u v = true then f u else 0 := fun f => by
        rw [OrientedDigraph.inNbrs, Finset.sum_filter]
      rw [Finset.mul_sum, hsum_in]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases huv : G.adj u v = true
      · simp only [huv, ↓reduceIte, Pstar, flow, P]
        have h1 : π v * (π u * (1 / ((G.outNbrs u).card : ℝ)) / π v) = π u * (1 / ((G.outNbrs u).card : ℝ)) := by
          field_simp [(hπ_pos v).ne']
        have h2 : π u * (1 / ((G.outNbrs u).card : ℝ)) / π v * ((G.inNbrs v).card : ℝ) =
            (π u * ((G.inNbrs v).card : ℝ)) / (π v * ((G.outNbrs u).card : ℝ)) := by
          field_simp [(hπ_pos v).ne', (hdpR u).ne']
        rw [← mul_assoc, h1, h2,
          Real.log_div (mul_pos (hπ_pos u) (hdmR v)).ne' (mul_pos (hπ_pos v) (hdpR u)).ne',
          Real.log_mul (hπ_pos u).ne' (hdmR v).ne', Real.log_mul (hπ_pos v).ne' (hdpR u).ne']
        ring
      · simp [huv, flow, P]
    rw [hstep1]
    have hsplit : (∑ u : Fin n, ∑ v : Fin n, flow u v * (Real.log (π u) - Real.log (π v) + Real.log ((G.inNbrs v).card : ℝ) - Real.log ((G.outNbrs u).card : ℝ))) =
        (∑ u : Fin n, ∑ v : Fin n, flow u v * Real.log (π u)) -
        (∑ u : Fin n, ∑ v : Fin n, flow u v * Real.log (π v)) +
        (∑ u : Fin n, ∑ v : Fin n, flow u v * Real.log ((G.inNbrs v).card : ℝ)) -
        (∑ u : Fin n, ∑ v : Fin n, flow u v * Real.log ((G.outNbrs u).card : ℝ)) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit, hflow_u, hflow_v, hflow_v, hflow_u, sub_self, zero_add, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => by rw [Real.log_div (hdmR u).ne' (hdpR u).ne']; ring
  -- Step 5: Assemble the arc-flow inequality via `z - 1 ≥ log z`!
  let x : Fin n → ℝ := fun u => π u / ((G.outNbrs u).card : ℝ)
  have hx_pos : ∀ u, 0 < x u := fun u => div_pos (hπ_pos u) (hdpR u)
  have hmain_ge : ∑ u : Fin n, x u * ((∑ v ∈ G.outNbrs u, P u v * ((G.outNbrs v).card : ℝ)) +
        (∑ z ∈ G.inNbrs u, Pstar u z * ((G.inNbrs z).card : ℝ)) -
        4 * ((G.outNbrs u).card : ℝ) + 2 * ((G.inNbrs u).card : ℝ)) ≤
      ∑ u : Fin n, x u * (tauPlus u + tauMinus u - (svbRow G u : ℝ)) := by
    refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hx_pos u).le
    have h1 := havg_p u; have h2 := havg_m u
    simp only [svbRow]; push_cast; linarith
  have hLHS_arc : ∑ u : Fin n, x u * ((∑ v ∈ G.outNbrs u, P u v * ((G.outNbrs v).card : ℝ)) +
        (∑ z ∈ G.inNbrs u, Pstar u z * ((G.inNbrs z).card : ℝ)) -
        4 * ((G.outNbrs u).card : ℝ) + 2 * ((G.inNbrs u).card : ℝ)) =
      ∑ u : Fin n, ∑ v : Fin n, flow u v *
        ((((G.outNbrs v).card : ℝ) / ((G.outNbrs u).card : ℝ) - 1) +
         (((G.inNbrs u).card : ℝ) / ((G.outNbrs v).card : ℝ) - 1) +
         2 * (((G.inNbrs v).card : ℝ) / ((G.outNbrs v).card : ℝ) - 1)) := by
    have hA : ∑ u : Fin n, x u * (∑ v ∈ G.outNbrs u, P u v * ((G.outNbrs v).card : ℝ)) =
        ∑ u : Fin n, ∑ v : Fin n, flow u v * (((G.outNbrs v).card : ℝ) / ((G.outNbrs u).card : ℝ)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsum_out : ∀ f : Fin n → ℝ, ∑ v ∈ G.outNbrs u, f v = ∑ v : Fin n, if G.adj u v = true then f v else 0 := fun f => by
        rw [OrientedDigraph.outNbrs, Finset.sum_filter]
      rw [Finset.mul_sum, hsum_out]
      exact Finset.sum_congr rfl fun v _ => by
        dsimp only [x, flow, P]; by_cases h : G.adj u v = true
        · rw [ite_eq_left h, ite_eq_left h]; ring
        · rw [ite_eq_right h, ite_eq_right h]; ring
    have hB : ∑ v : Fin n, x v * (∑ u ∈ G.inNbrs v, Pstar v u * ((G.inNbrs u).card : ℝ)) =
        ∑ u : Fin n, ∑ v : Fin n, flow u v * (((G.inNbrs u).card : ℝ) / ((G.outNbrs v).card : ℝ)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      have hsum_in : ∀ f : Fin n → ℝ, ∑ u ∈ G.inNbrs v, f u = ∑ u : Fin n, if G.adj u v = true then f u else 0 := fun f => by
        rw [OrientedDigraph.inNbrs, Finset.sum_filter]
      rw [Finset.mul_sum, hsum_in]
      exact Finset.sum_congr rfl fun u _ => by
        dsimp only [x, flow, Pstar, P]; by_cases h : G.adj u v = true
        · rw [ite_eq_left h, ite_eq_left h]; field_simp [(hπ_pos v).ne', (hdpR u).ne', (hdpR v).ne']
        · rw [ite_eq_right h, ite_eq_right h]; ring
    have hC : ∑ u : Fin n, x u * (4 * ((G.outNbrs u).card : ℝ)) = ∑ u : Fin n, ∑ v : Fin n, flow u v * 4 := by
      rw [hflow_u]; refine Finset.sum_congr rfl fun u _ => by dsimp only [x]; field_simp [(hdpR u).ne']
    have hD : ∑ v : Fin n, x v * (2 * ((G.inNbrs v).card : ℝ)) =
        ∑ u : Fin n, ∑ v : Fin n, flow u v * (2 * (((G.inNbrs v).card : ℝ) / ((G.outNbrs v).card : ℝ))) := by
      rw [hflow_v]; refine Finset.sum_congr rfl fun v _ => by dsimp only [x]; ring
    have hspL : ∑ u : Fin n, x u * ((∑ v ∈ G.outNbrs u, P u v * ((G.outNbrs v).card : ℝ)) +
          (∑ z ∈ G.inNbrs u, Pstar u z * ((G.inNbrs z).card : ℝ)) -
          4 * ((G.outNbrs u).card : ℝ) + 2 * ((G.inNbrs u).card : ℝ)) =
        (∑ u : Fin n, x u * (∑ v ∈ G.outNbrs u, P u v * ((G.outNbrs v).card : ℝ))) +
        (∑ u : Fin n, x u * (∑ z ∈ G.inNbrs u, Pstar u z * ((G.inNbrs z).card : ℝ))) -
        (∑ u : Fin n, x u * (4 * ((G.outNbrs u).card : ℝ))) +
        (∑ u : Fin n, x u * (2 * ((G.inNbrs u).card : ℝ))) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hspL, hA, hB, hC, hD]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hlog_lb : 3 * (∑ u : Fin n, π u * Real.log (((G.inNbrs u).card : ℝ) / ((G.outNbrs u).card : ℝ))) ≤
      ∑ u : Fin n, ∑ v : Fin n, flow u v *
        ((((G.outNbrs v).card : ℝ) / ((G.outNbrs u).card : ℝ) - 1) +
         (((G.inNbrs u).card : ℝ) / ((G.outNbrs v).card : ℝ) - 1) +
         2 * (((G.inNbrs v).card : ℝ) / ((G.outNbrs v).card : ℝ) - 1)) := by
    have hpt : ∀ u v : Fin n,
        flow u v * (Real.log (((G.outNbrs v).card : ℝ) / ((G.outNbrs u).card : ℝ)) +
          Real.log (((G.inNbrs u).card : ℝ) / ((G.outNbrs v).card : ℝ)) +
          2 * Real.log (((G.inNbrs v).card : ℝ) / ((G.outNbrs v).card : ℝ))) ≤
        flow u v * ((((G.outNbrs v).card : ℝ) / ((G.outNbrs u).card : ℝ) - 1) +
          (((G.inNbrs u).card : ℝ) / ((G.outNbrs v).card : ℝ) - 1) +
          2 * (((G.inNbrs v).card : ℝ) / ((G.outNbrs v).card : ℝ) - 1)) := fun u v =>
      mul_le_mul_of_nonneg_left (by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (hdpR v) (hdpR u))
        have h2 := Real.log_le_sub_one_of_pos (div_pos (hdmR u) (hdpR v))
        have h3 := Real.log_le_sub_one_of_pos (div_pos (hdmR v) (hdpR v))
        linarith) (hflow_nn u v)
    have hsum_log : ∑ u : Fin n, ∑ v : Fin n, flow u v *
          (Real.log (((G.outNbrs v).card : ℝ) / ((G.outNbrs u).card : ℝ)) +
           Real.log (((G.inNbrs u).card : ℝ) / ((G.outNbrs v).card : ℝ)) +
           2 * Real.log (((G.inNbrs v).card : ℝ) / ((G.outNbrs v).card : ℝ))) =
        3 * (∑ u : Fin n, π u * Real.log (((G.inNbrs u).card : ℝ) / ((G.outNbrs u).card : ℝ))) := by
      have hexp : ∀ u v : Fin n,
          flow u v * (Real.log (((G.outNbrs v).card : ℝ) / ((G.outNbrs u).card : ℝ)) +
            Real.log (((G.inNbrs u).card : ℝ) / ((G.outNbrs v).card : ℝ)) +
            2 * Real.log (((G.inNbrs v).card : ℝ) / ((G.outNbrs v).card : ℝ))) =
          flow u v * Real.log (((G.inNbrs u).card : ℝ) / ((G.outNbrs u).card : ℝ)) +
          flow u v * (2 * Real.log (((G.inNbrs v).card : ℝ) / ((G.outNbrs v).card : ℝ))) := fun u v => by
        rw [Real.log_div (hdpR v).ne' (hdpR u).ne', Real.log_div (hdmR u).ne' (hdpR v).ne',
          Real.log_div (hdmR v).ne' (hdpR v).ne', Real.log_div (hdmR u).ne' (hdpR u).ne']; ring
      simp_rw [hexp, Finset.sum_add_distrib, hflow_u, hflow_v]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    calc _ = _ := hsum_log.symm
      _ ≤ _ := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
  rw [hkl_eq]
  have hdiff : ∑ u : Fin n, x u * (tauPlus u + tauMinus u - (svbRow G u : ℝ)) =
      (∑ u : Fin n, x u * (tauPlus u + tauMinus u)) - ∑ u : Fin n, x u * (svbRow G u : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith


/-! ==========================================================================
    Part 4 — `QFree(3)` Zero-Mask-Loss FAS-Opening `PE`, Full Weighted `C_4`
             & `C_5` `PE`, Lexicographic Nonpositive-Core Lift, & `D21(m, h)`
             Exact 3-Orbit `M(c)` Dual (`V77` Thms 2A–2C)
    ========================================================================== -/

/-- Arc-reversal of an oriented digraph `D : OrientedDigraph n`. -/
def revOriented {n : ℕ} (D : OrientedDigraph n) : OrientedDigraph n where
  adj u v := D.adj v u
  irrefl u := D.irrefl u
  antisymm u v h := D.antisymm v u h

private lemma revOriented_hasWalk_iff {n : ℕ} (D : OrientedDigraph n) :
    ∀ (t : ℕ) (u v : Fin n), (revOriented D).hasWalk t u v ↔ D.hasWalk t v u := by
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
              intro a b ⟨z, haz, hzb⟩
              obtain ⟨w, hzw, hwb⟩ := ihs z b hzb
              exact ⟨w, ⟨z, haz, hzw⟩, hwb⟩
        obtain ⟨z, hvz, hzu⟩ := hlast t v u hw
        exact ⟨z, hzu, (ih z v).mpr hvz⟩

private lemma revOriented_cumBall {n : ℕ} (D : OrientedDigraph n) (k : ℕ) (a b : Fin n) :
    (revOriented D).cumBall k a b = D.cumBall k b a := by
  apply Bool.eq_iff_iff.mpr
  rw [(revOriented D).cumBall_eq_true_iff, D.cumBall_eq_true_iff]
  exact ⟨fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (revOriented_hasWalk_iff D t a b).mp hw⟩,
         fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (revOriented_hasWalk_iff D t a b).mpr hw⟩⟩

private lemma revOriented_symCoreMat {n : ℕ} (D : OrientedDigraph n) :
    (revOriented D).symCoreMat = D.symCoreMat := by
  ext i j
  have hcb : ∀ a b, (revOriented D).cumBall 2 a b = D.cumBall 2 b a := revOriented_cumBall D 2
  simp only [OrientedDigraph.symCoreMat, OrientedDigraph.adjMat, OrientedDigraph.twoBallMat,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.of_apply, smul_eq_mul, hcb]
  simp only [revOriented]
  by_cases h1 : D.adj i j = true <;> by_cases h2 : D.adj j i = true <;>
    by_cases h3 : D.cumBall 2 i j = true <;> by_cases h4 : D.cumBall 2 j i = true <;>
    simp only [h1, h2, h3, h4, ↓reduceIte] <;> ring

private lemma revOriented_adj_skew_mulVec {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (i : Fin n) :
    (((revOriented D).adjMat - (revOriented D).adjMat.transpose).mulVec w) i =
      -((D.adjMat - D.adjMat.transpose).mulVec w) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
    OrientedDigraph.adjMat, Matrix.of_apply, revOriented, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : D.adj i j = true <;> by_cases h2 : D.adj j i = true <;>
    simp only [h1, h2, ↓reduceIte] <;> ring

/-- The parabolic-envelope potential bilinear form (`V77` §3):
    `Φ_s(γ; D, w) := ∑_{u → v} w_u w_v (s γ_u - γ_v) - ((s - 1)/2) ∑_{(i, j) ∈ N_2(D)} w_i w_j (γ_i + γ_j)`. -/
noncomputable def pePhi {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (s : ℝ)
    (γ : Fin n → ℝ) : ℝ :=
  (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then w u * w v * (s * γ u - γ v) else 0) -
  ((s - 1) / 2) * ∑ i : Fin n, ∑ j : Fin n,
    if D.cumBall 2 i j = true ∧ D.adj i j = false then w i * w j * (γ i + γ j) else 0

private lemma pePhi_iso {n : ℕ} (D₁ D₂ : OrientedDigraph n) (σ : Fin n ≃ Fin n)
    (hiso : ∀ u v : Fin n, D₂.adj u v = D₁.adj (σ u) (σ v))
    (w : Fin n → ℝ) (s : ℝ) (γ : Fin n → ℝ) :
    pePhi D₂ w s (fun u => γ (σ u)) = pePhi D₁ (fun a => w (σ.symm a)) s γ := by
  have hwalk : ∀ t (u v : Fin n), D₂.hasWalk t u v ↔ D₁.hasWalk t (σ u) (σ v) := fun t => by
    induction t with
    | zero => intro u v; exact ⟨fun h => congrArg σ h, fun h => σ.injective h⟩
    | succ t ih =>
        intro u v; constructor
        · rintro ⟨z, huz, hzv⟩; exact ⟨σ z, by rwa [← hiso], (ih z v).mp hzv⟩
        · rintro ⟨z, huz, hzv⟩
          refine ⟨σ.symm z, ?_, (ih (σ.symm z) v).mpr (by simpa using hzv)⟩
          rw [hiso, σ.apply_symm_apply]; exact huz
  have hcb : ∀ u v : Fin n, D₂.cumBall 2 u v = D₁.cumBall 2 (σ u) (σ v) := fun u v => by
    apply Bool.eq_iff_iff.mpr
    rw [D₂.cumBall_eq_true_iff, D₁.cumBall_eq_true_iff]
    exact ⟨fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (hwalk t u v).mp hw⟩,
           fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (hwalk t u v).mpr hw⟩⟩
  unfold pePhi
  congr 1
  · rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hiso, σ.apply_symm_apply]
  · congr 1
    rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hiso, hcb, σ.apply_symm_apply]

/-- **Exact Bilinear Bridge (`pePhi` ⇒ `ParabolicEnvelopeHolds`):**
    1. On EVERY oriented digraph `D` and every `c > 1/2` (`s = (2c + 1)/(2c - 1)`),
       `∑ i, γ i * w i * ((D.eLambdaMat c).mulVec w i) = (1 / (s - 1)) * pePhi D w s γ`.
    2. Consequently, if `w ≥ 0` and for every `s > 1` there exist potentials `γ, γ' ∈ [1, s^2]^n`
       with `pePhi D w s γ ≤ 0` and `pePhi (revOriented D) w s γ' ≤ 0`, then `ParabolicEnvelopeHolds D w`! -/
theorem pePhi_nonpos_implies_parabolicEnvelope :
    (∀ {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) {c : ℝ}, 1 / 2 < c → ∀ γ : Fin n → ℝ,
      let s : ℝ := (2 * c + 1) / (2 * c - 1)
      ∑ i : Fin n, γ i * w i * ((D.eLambdaMat c).mulVec w i) = (1 / (s - 1)) * pePhi D w s γ) ∧
    (∀ {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
      (∀ s : ℝ, 1 < s →
        (∃ γ : Fin n → ℝ, (∀ i, 1 ≤ γ i ∧ γ i ≤ s ^ 2) ∧ pePhi D w s γ ≤ 0) ∧
        (∃ γ : Fin n → ℝ, (∀ i, 1 ≤ γ i ∧ γ i ≤ s ^ 2) ∧ pePhi (revOriented D) w s γ ≤ 0)) →
      ParabolicEnvelopeHolds D w) := by
  have hid : ∀ {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) {c : ℝ}, 1 / 2 < c → ∀ γ : Fin n → ℝ,
      let s : ℝ := (2 * c + 1) / (2 * c - 1)
      ∑ i : Fin n, γ i * w i * ((D.eLambdaMat c).mulVec w i) = (1 / (s - 1)) * pePhi D w s γ := by
    intro n D w c hc γ s
    have hden : 0 < 2 * c - 1 := by linarith
    have hs1 : s - 1 = 2 / (2 * c - 1) := by dsimp only [s]; field_simp [hden.ne']; ring
    have hinv : 1 / (s - 1) = c - 1 / 2 := by rw [hs1]; field_simp [hden.ne']
    have hs_inv : s / (s - 1) = c + 1 / 2 := by
      rw [hs1]; dsimp only [s]; field_simp [hden.ne']
    have h_entry : ∀ i j : Fin n, D.eLambdaMat c i j =
        (c + 1 / 2) * (if D.adj i j = true then (1 : ℝ) else 0) -
        (c - 1 / 2) * (if D.adj j i = true then (1 : ℝ) else 0) -
        (1 / 2) * (if D.cumBall 2 i j = true ∧ D.adj i j = false then (1 : ℝ) else 0) -
        (1 / 2) * (if D.cumBall 2 j i = true ∧ D.adj j i = false then (1 : ℝ) else 0) := fun i j => by
      simp only [OrientedDigraph.eLambdaMat, OrientedDigraph.symCoreMat, OrientedDigraph.adjMat,
        OrientedDigraph.twoBallMat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
      have hcb_of_adj : ∀ a b : Fin n, D.adj a b = true → D.cumBall 2 a b = true := fun a b hab =>
        (D.cumBall_eq_true_iff 2 a b).mpr ⟨1, le_rfl, by omega, b, hab, rfl⟩
      by_cases h1 : D.adj i j = true <;> by_cases h2 : D.adj j i = true
      · exfalso; rw [D.antisymm i j h1] at h2; cases h2
      · have hc1 := hcb_of_adj i j h1
        by_cases hc2 : D.cumBall 2 j i = true <;> simp [h1, h2, hc1, hc2] <;> ring
      · have hc2 := hcb_of_adj j i h2
        by_cases hc1 : D.cumBall 2 i j = true <;> simp [h1, h2, hc1, hc2] <;> ring
      · have h1f : D.adj i j = false := Bool.eq_false_iff.mpr h1
        have h2f : D.adj j i = false := Bool.eq_false_iff.mpr h2
        by_cases hc1 : D.cumBall 2 i j = true <;> by_cases hc2 : D.cumBall 2 j i = true <;>
          simp [h1f, h2f, hc1, hc2]; ring
    have hexp : ∑ i : Fin n, γ i * w i * ((D.eLambdaMat c).mulVec w i) =
        ∑ i : Fin n, ∑ j : Fin n, γ i * w i * w j * D.eLambdaMat c i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hexp]; simp_rw [h_entry]
    have hsplit : ∀ i j : Fin n,
        γ i * w i * w j * ((c + 1 / 2) * (if D.adj i j = true then (1 : ℝ) else 0) -
          (c - 1 / 2) * (if D.adj j i = true then (1 : ℝ) else 0) -
          (1 / 2) * (if D.cumBall 2 i j = true ∧ D.adj i j = false then (1 : ℝ) else 0) -
          (1 / 2) * (if D.cumBall 2 j i = true ∧ D.adj j i = false then (1 : ℝ) else 0)) =
        (if D.adj i j = true then (c + 1 / 2) * γ i * w i * w j else 0) -
        (if D.adj j i = true then (c - 1 / 2) * γ i * w i * w j else 0) -
        (if D.cumBall 2 i j = true ∧ D.adj i j = false then (1 / 2) * γ i * w i * w j else 0) -
        (if D.cumBall 2 j i = true ∧ D.adj j i = false then (1 / 2) * γ i * w i * w j else 0) := fun i j => by
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hswap1 : (∑ i : Fin n, ∑ j : Fin n, if D.adj j i = true then (c - 1 / 2) * γ i * w i * w j else 0) =
        ∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then (c - 1 / 2) * γ v * w u * w v else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        split_ifs <;> ring
    have hswap2 : (∑ i : Fin n, ∑ j : Fin n,
          if D.cumBall 2 j i = true ∧ D.adj j i = false then (1 / 2) * γ i * w i * w j else 0) =
        ∑ u : Fin n, ∑ v : Fin n,
          if D.cumBall 2 u v = true ∧ D.adj u v = false then (1 / 2) * γ v * w u * w v else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        split_ifs <;> ring
    rw [hswap1, hswap2]
    unfold pePhi
    have hs1_ne : s - 1 ≠ 0 := by rw [hs1]; positivity
    have hRHS_eq : (1 / (s - 1)) *
          ((∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then w u * w v * (s * γ u - γ v) else 0) -
          (s - 1) / 2 * ∑ i : Fin n, ∑ j : Fin n,
            if D.cumBall 2 i j = true ∧ D.adj i j = false then w i * w j * (γ i + γ j) else 0) =
        (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then (c + 1 / 2) * γ u * w u * w v else 0) -
        (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then (c - 1 / 2) * γ v * w u * w v else 0) -
        (∑ i : Fin n, ∑ j : Fin n, if D.cumBall 2 i j = true ∧ D.adj i j = false then (1 / 2) * γ i * w i * w j else 0) -
        (∑ i : Fin n, ∑ j : Fin n, if D.cumBall 2 i j = true ∧ D.adj i j = false then (1 / 2) * γ j * w i * w j else 0) := by
      rw [mul_sub, Finset.mul_sum]
      have hA : (∑ u : Fin n, (1 / (s - 1)) * ∑ v : Fin n,
            if D.adj u v = true then w u * w v * (s * γ u - γ v) else 0) =
          (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then (c + 1 / 2) * γ u * w u * w v else 0) -
          (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then (c - 1 / 2) * γ v * w u * w v else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : D.adj u v = true
        · simp only [h, ↓reduceIte]
          have h1 : 1 / (s - 1) * (w u * w v * (s * γ u - γ v)) =
              (s / (s - 1)) * γ u * w u * w v - (1 / (s - 1)) * γ v * w u * w v := by ring
          rw [h1, hs_inv, hinv]
        · simp only [h, ↓reduceIte, Bool.false_eq_true, mul_zero, sub_zero]
      have hB : 1 / (s - 1) * ((s - 1) / 2 * ∑ i : Fin n, ∑ j : Fin n,
            if D.cumBall 2 i j = true ∧ D.adj i j = false then w i * w j * (γ i + γ j) else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if D.cumBall 2 i j = true ∧ D.adj i j = false then (1 / 2) * γ i * w i * w j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if D.cumBall 2 i j = true ∧ D.adj i j = false then (1 / 2) * γ j * w i * w j else 0) := by
        have hfac : 1 / (s - 1) * ((s - 1) / 2) = 1 / 2 := by field_simp [hs1_ne]
        rw [← mul_assoc, hfac, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [hA, hB]; ring
    linarith
  refine ⟨hid, fun {n} D w hw hphi => ?_⟩
  -- Pointwise clipping on `(0, 2)` and `(-2, 0)`, then extend by continuity to `[-2, 2]`!
  let a : Fin n → ℝ := fun i => w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i
  let b : Fin n → ℝ := fun i => w i * (D.symCoreMat.mulVec w) i
  let h : ℝ := ∑ i : Fin n, b i
  let F : ℝ → ℝ := fun θ => (1 + θ ^ 2 / 4) * h - ∑ i : Fin n, |a i + θ * b i|
  have hclip_of_pe : ∀ (G : OrientedDigraph n) {c : ℝ} (hc : 1 / 2 < c),
      (∃ γ : Fin n → ℝ, (∀ i, 1 ≤ γ i ∧ γ i ≤ ((2 * c + 1) / (2 * c - 1)) ^ 2) ∧
        pePhi G w ((2 * c + 1) / (2 * c - 1)) γ ≤ 0) →
      ∑ i : Fin n, w i * max ((G.eLambdaMat c).mulVec w i) 0 ≤
        ((2 * c + 1) / (2 * c - 1)) ^ 2 * ∑ i : Fin n, w i * max (-((G.eLambdaMat c).mulVec w i)) 0 := by
    intro G c hc ⟨γ, hγ, hle⟩
    set s := (2 * c + 1) / (2 * c - 1)
    have hden : 0 < 2 * c - 1 := by linarith
    have hs1 : 0 < s - 1 := by
      have : s - 1 = 2 / (2 * c - 1) := by dsimp only [s]; field_simp [hden.ne']; ring
      rw [this]; positivity
    have hq_le : ∑ i : Fin n, γ i * w i * ((G.eLambdaMat c).mulVec w i) ≤ 0 := by
      rw [hid G w hc γ]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    have hpt : ∀ i : Fin n, w i * max ((G.eLambdaMat c).mulVec w i) 0 -
        s ^ 2 * (w i * max (-((G.eLambdaMat c).mulVec w i)) 0) ≤
        γ i * w i * ((G.eLambdaMat c).mulVec w i) := fun i => by
      set ri := (G.eLambdaMat c).mulVec w i
      rcases le_total 0 ri with hri | hri
      · rw [max_eq_left hri, max_eq_right (by linarith), mul_zero, mul_zero, sub_zero]
        nlinarith [mul_nonneg (hw i) hri, (hγ i).1]
      · rw [max_eq_right hri, max_eq_left (by linarith), mul_zero, zero_sub]
        nlinarith [mul_nonneg (hw i) (show 0 ≤ -ri by linarith), (hγ i).2]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    linarith
  have hpos_open : ∀ θ : ℝ, 0 < θ → θ < 2 → F θ ≤ 0 := fun θ hθ0 hθ2 => by
    set c : ℝ := 1 / θ
    have hc : 1 / 2 < c := by dsimp only [c]; rw [div_lt_div_iff₀ (by norm_num) hθ0]; linarith
    have hs_gt : 1 < (2 * c + 1) / (2 * c - 1) := by
      rw [one_lt_div (by linarith : 0 < 2 * c - 1)]; linarith
    have hcl := hclip_of_pe D hc (hphi _ hs_gt).1
    have hpe := (parabolicEnvelope_pointwise_iff_clipping D w hw hc).mpr hcl
    have h1c : 1 / c = θ := by dsimp only [c]; field_simp [hθ0.ne']
    rw [h1c] at hpe
    dsimp only [F, h, a, b]; linarith
  have hneg_open : ∀ θ : ℝ, -2 < θ → θ < 0 → F θ ≤ 0 := fun θ hθ2 hθ0 => by
    set c : ℝ := 1 / (-θ)
    have hθp : 0 < -θ := by linarith
    have hc : 1 / 2 < c := by dsimp only [c]; rw [div_lt_div_iff₀ (by norm_num) hθp]; linarith
    have hs_gt : 1 < (2 * c + 1) / (2 * c - 1) := by
      rw [one_lt_div (by linarith : 0 < 2 * c - 1)]; linarith
    have hcl := hclip_of_pe (revOriented D) hc (hphi _ hs_gt).2
    have hpe := (parabolicEnvelope_pointwise_iff_clipping (revOriented D) w hw hc).mpr hcl
    have h1c : 1 / c = -θ := by dsimp only [c]; field_simp [hθp.ne']
    rw [h1c] at hpe
    have hrev_h : ∑ i : Fin n, w i * ((revOriented D).symCoreMat.mulVec w) i = h := by
      simp_rw [revOriented_symCoreMat]; rfl
    have hrev_s : ∑ i : Fin n, |w i * (((revOriented D).adjMat - (revOriented D).adjMat.transpose).mulVec w) i +
          (-θ) * (w i * ((revOriented D).symCoreMat.mulVec w) i)| =
        ∑ i : Fin n, |a i + θ * b i| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [revOriented_adj_skew_mulVec, revOriented_symCoreMat, ← abs_neg]
      congr 1; dsimp only [a, b]; ring
    rw [hrev_h, hrev_s] at hpe
    have hsq : (-θ) ^ 2 = θ ^ 2 := by ring
    rw [hsq] at hpe
    dsimp only [F]; linarith
  have hF_cont : Continuous F := by
    dsimp only [F]
    refine Continuous.sub (Continuous.mul (continuous_const.add ((continuous_pow 2).div_const 4)) continuous_const)
      (continuous_finsetSum _ fun i _ => Continuous.abs (continuous_const.add (continuous_id.mul continuous_const)))
  intro θ hθ_lo hθ_hi
  suffices hle : F θ ≤ 0 by dsimp only [F, h, a, b] at hle; linarith
  by_cases h0 : θ = 0
  · subst h0
    have ht : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto (hF_cont.continuousAt.tendsto.comp ht)
      (Filter.eventually_atTop.mpr ⟨1, fun k hk =>
        hpos_open _ (by positivity) (by rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])⟩)
  · by_cases h2 : θ = 2
    · subst h2
      have ht : Filter.Tendsto (fun k : ℕ => 2 - (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 2) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      exact le_of_tendsto (hF_cont.continuousAt.tendsto.comp ht)
        (Filter.eventually_atTop.mpr ⟨1, fun k hk =>
          hpos_open _ (by
            have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
            linarith)
            (by have hposk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                linarith)⟩)
    · by_cases hm2 : θ = -2
      · subst hm2
        have ht : Filter.Tendsto (fun k : ℕ => -2 + (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds (-2)) := by
          simpa using (tendsto_const_nhds (x := (-2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        exact le_of_tendsto (hF_cont.continuousAt.tendsto.comp ht)
          (Filter.eventually_atTop.mpr ⟨1, fun k hk =>
            hneg_open _ (by have hposk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                            linarith)
              (by have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
                    rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
                  linarith)⟩)
      · rcases lt_or_gt_of_ne h0 with hlt | hgt
        · exact hneg_open θ (lt_of_le_of_ne hθ_lo (Ne.symm hm2)) hlt
        · exact hpos_open θ hgt (lt_of_le_of_ne hθ_hi h2)

/-- **Theorem `V77-2A` (`QFree(3)` Zero-Mask-Loss FAS-Opening `PE` Restoration Identity):**
    Opening ANY cyclic `QFree(3)` digraph `D` along a feedback arc set `F` to a DAG `D0` with
    topological order `ord` yields:
    1. **ZERO `N_2(D0)` mask loss:** every `(i, j) ∈ N_2(D0)` remains in `N_2^{fwd}(D)` (`ord i < ord j`);
    2. **100% disjoint backward restoration:** `N_2^{bwd}(D) ∩ N_2(D0) = ∅`;
    3. **Exact `pePhi` restoration identity:**
       `pePhi D w s γ = pePhi D0 w s γ + ∑_{p ∈ F} w_{p.1} w_{p.2} (s γ_{p.1} - γ_{p.2}) - ((s-1)/2) ∑_{(i,j) ∈ N_2(D) \ N_2(D0)} w_i w_j (γ_i + γ_j)`;
    4. **Explicit backward-arc 2-path restoration** from `O_{D0}(v)` and `I_{D0}(u)`. -/
theorem qfree3_fas_opening_zero_N2_loss_and_restoration {n : ℕ}
    (D D0 : OrientedDigraph n) (F : Finset (Fin n × Fin n)) (ord : Fin n → ℕ)
    (hQ3 : ¬D.hasDirectedCycleLe 3)
    (hD_iff : ∀ u v : Fin n, D.adj u v = true ↔ D0.adj u v = true ∨ (u, v) ∈ F)
    (hD0_ord : ∀ u v : Fin n, D0.adj u v = true → ord u < ord v)
    (hF_ord : ∀ p ∈ F, ord p.2 < ord p.1) :
    (∀ i j : Fin n, D0.cumBall 2 i j = true → D0.adj i j = false →
      D.cumBall 2 i j = true ∧ D.adj i j = false ∧ ord i < ord j) ∧
    (∀ i j : Fin n, D.cumBall 2 i j = true → D.adj i j = false → ord j < ord i →
      ¬(D0.cumBall 2 i j = true ∧ D0.adj i j = false)) ∧
    (∀ (w : Fin n → ℝ) (s : ℝ) (γ : Fin n → ℝ),
      pePhi D w s γ = pePhi D0 w s γ +
        (∑ p ∈ F, w p.1 * w p.2 * (s * γ p.1 - γ p.2)) -
        ((s - 1) / 2) * ∑ i : Fin n, ∑ j : Fin n,
          if (D.cumBall 2 i j = true ∧ D.adj i j = false) ∧ ¬(D0.cumBall 2 i j = true ∧ D0.adj i j = false)
          then w i * w j * (γ i + γ j) else 0) ∧
    (∀ u v : Fin n, (u, v) ∈ F →
      (∀ z : Fin n, D0.adj v z = true → ord z < ord u → (u, z) ∉ F →
        D.cumBall 2 u z = true ∧ D.adj u z = false ∧ ord z < ord u) ∧
      (∀ y : Fin n, D0.adj y u = true → ord v < ord y → (y, v) ∉ F →
        D.cumBall 2 y v = true ∧ D.adj y v = false ∧ ord v < ord y)) := by
  have _ := hQ3
  have hD0_sub : ∀ u v : Fin n, D0.adj u v = true → D.adj u v = true := fun u v h =>
    (hD_iff u v).mpr (Or.inl h)
  have hDisj : ∀ u v : Fin n, ¬(D0.adj u v = true ∧ (u, v) ∈ F) := fun u v ⟨h1, h2⟩ => by
    have h1' := hD0_ord u v h1; have h2' := hF_ord (u, v) h2; dsimp only at h2'; omega
  have hLoss : ∀ i j : Fin n, D0.cumBall 2 i j = true → D0.adj i j = false →
      D.cumBall 2 i j = true ∧ D.adj i j = false ∧ ord i < ord j := by
    intro i j hcb hna
    obtain ⟨t, ht1, ht2, hw⟩ := (D0.cumBall_eq_true_iff 2 i j).mp hcb
    have ht : t = 1 ∨ t = 2 := by omega
    rcases ht with rfl | rfl
    · obtain ⟨z, h1, h2⟩ := hw; change z = j at h2; subst z; rw [h1] at hna; cases hna
    · obtain ⟨k, hik, y, hkj, hy⟩ := hw; change y = j at hy; subst y
      have hord : ord i < ord j := lt_trans (hD0_ord i k hik) (hD0_ord k j hkj)
      have hnotF : (i, j) ∉ F := fun hF => by have h2' := hF_ord (i, j) hF; dsimp only at h2'; omega
      have hDna : D.adj i j = false := by
        rw [Bool.eq_false_iff]; intro hD
        rcases (hD_iff i j).mp hD with h0 | hF
        · rw [h0] at hna; cases hna
        · exact hnotF hF
      exact ⟨(D.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, k, hD0_sub i k hik, j, hD0_sub k j hkj, rfl⟩,
        hDna, hord⟩
  refine ⟨hLoss, fun i j _ _ hji ⟨hcb0, hna0⟩ => by have := (hLoss i j hcb0 hna0).2.2; omega, ?_, ?_⟩
  · intro w s γ
    unfold pePhi
    have hArc : (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then w u * w v * (s * γ u - γ v) else 0) =
        (∑ u : Fin n, ∑ v : Fin n, if D0.adj u v = true then w u * w v * (s * γ u - γ v) else 0) +
        ∑ p ∈ F, w p.1 * w p.2 * (s * γ p.1 - γ p.2) := by
      have hFsum : (∑ p ∈ F, w p.1 * w p.2 * (s * γ p.1 - γ p.2)) =
          ∑ u : Fin n, ∑ v : Fin n, if (u, v) ∈ F then w u * w v * (s * γ u - γ v) else 0 := by
        rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p ∈ F then w p.1 * w p.2 * (s * γ p.1 - γ p.2) else 0),
            ← Finset.sum_filter]
        congr 1; ext p; simp
      rw [hFsum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h0 : D0.adj u v = true
      · have hnotF : (u, v) ∉ F := fun hF => hDisj u v ⟨h0, hF⟩
        have hD : D.adj u v = true := (hD_iff u v).mpr (Or.inl h0)
        simp [h0, hnotF, hD]
      · by_cases hF : (u, v) ∈ F
        · have hD : D.adj u v = true := (hD_iff u v).mpr (Or.inr hF)
          simp [h0, hF, hD]
        · have hD : ¬(D.adj u v = true) := fun h => by rcases (hD_iff u v).mp h with h1 | h2 <;> contradiction
          simp [h0, hF, hD]
    have hN2 : (∑ i : Fin n, ∑ j : Fin n,
          if D.cumBall 2 i j = true ∧ D.adj i j = false then w i * w j * (γ i + γ j) else 0) =
        (∑ i : Fin n, ∑ j : Fin n,
          if D0.cumBall 2 i j = true ∧ D0.adj i j = false then w i * w j * (γ i + γ j) else 0) +
        (∑ i : Fin n, ∑ j : Fin n,
          if (D.cumBall 2 i j = true ∧ D.adj i j = false) ∧ ¬(D0.cumBall 2 i j = true ∧ D0.adj i j = false)
          then w i * w j * (γ i + γ j) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h0 : D0.cumBall 2 i j = true ∧ D0.adj i j = false
      · have hD : D.cumBall 2 i j = true ∧ D.adj i j = false := ⟨(hLoss i j h0.1 h0.2).1, (hLoss i j h0.1 h0.2).2.1⟩
        simp [h0, hD]
      · by_cases hD : D.cumBall 2 i j = true ∧ D.adj i j = false
        · simp [h0, hD]
        · simp [h0, hD]
    rw [hArc, hN2]; ring
  · intro u v huv
    have hDuv : D.adj u v = true := (hD_iff u v).mpr (Or.inr huv)
    constructor
    · intro z hvz hzu huzF
      have hna : D.adj u z = false := by
        rw [Bool.eq_false_iff]; intro hD
        rcases (hD_iff u z).mp hD with h0 | hF
        · have := hD0_ord u z h0; omega
        · exact huzF hF
      exact ⟨(D.cumBall_eq_true_iff 2 u z).mpr ⟨2, by omega, le_rfl, v, hDuv, z, hD0_sub v z hvz, rfl⟩, hna, hzu⟩
    · intro y hyu hvy hyvF
      have hna : D.adj y v = false := by
        rw [Bool.eq_false_iff]; intro hD
        rcases (hD_iff y v).mp hD with h0 | hF
        · have := hD0_ord y v h0; omega
        · exact hyvF hF
      exact ⟨(D.cumBall_eq_true_iff 2 y v).mpr ⟨2, by omega, le_rfl, u, hD0_sub y u hyu, v, hDuv, rfl⟩, hna, hvy⟩

/-- Directed 4-cycle `C_4` (`0 → 1 → 2 → 3 → 0`). -/
def c4Digraph : OrientedDigraph 4 where
  adj i j := decide ((i.val + 1) % 4 = j.val)
  irrefl i := by fin_cases i <;> decide
  antisymm i j h := by fin_cases i <;> fin_cases j <;> simp_all

/-- Directed 5-cycle `C_5` (`0 → 1 → 2 → 3 → 4 → 0`). -/
def c5Digraph : OrientedDigraph 5 where
  adj i j := decide ((i.val + 1) % 5 = j.val)
  irrefl i := by fin_cases i <;> decide
  antisymm i j h := by fin_cases i <;> fin_cases j <;> simp_all

private lemma c4_pePhi_formula (w : Fin 4 → ℝ) (s : ℝ) (γ : Fin 4 → ℝ) :
    pePhi c4Digraph w s γ =
      w 0 * w 1 * (s * γ 0 - γ 1) + w 1 * w 2 * (s * γ 1 - γ 2) +
      w 2 * w 3 * (s * γ 2 - γ 3) + w 3 * w 0 * (s * γ 3 - γ 0) -
      ((s - 1) / 2) * (2 * w 0 * w 2 * (γ 0 + γ 2) + 2 * w 1 * w 3 * (γ 1 + γ 3)) := by
  have hcb : ∀ i j : Fin 4, (c4Digraph.cumBall 2 i j = true ∧ c4Digraph.adj i j = false) ↔
      (i.val + 2) % 4 = j.val := fun i j => by
    rw [c4Digraph.cumBall_eq_true_iff]
    constructor
    · rintro ⟨⟨t, ht1, ht2, hw⟩, hna⟩
      have : t = 1 ∨ t = 2 := by omega
      rcases this with rfl | rfl
      · obtain ⟨z, h1, h2⟩ := hw; change z = j at h2; subst z; rw [h1] at hna; cases hna
      · obtain ⟨k, h1, y, h2, h3⟩ := hw; change y = j at h3; subst y
        fin_cases i <;> fin_cases k <;> fin_cases j <;> simp_all [c4Digraph]
    · intro h2
      have hna : c4Digraph.adj i j = false := by fin_cases i <;> fin_cases j <;> simp_all [c4Digraph]
      refine ⟨⟨2, by omega, le_rfl, ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩, ?_, j, ?_, rfl⟩, hna⟩ <;>
        (fin_cases i <;> fin_cases j <;> simp_all [c4Digraph])
  unfold pePhi
  simp_rw [hcb]
  conv_lhs => simp [Fin.sum_univ_four, c4Digraph]
  ring

private lemma c5_pePhi_formula (w : Fin 5 → ℝ) (s : ℝ) (γ : Fin 5 → ℝ) :
    pePhi c5Digraph w s γ =
      w 0 * w 1 * (s * γ 0 - γ 1) + w 1 * w 2 * (s * γ 1 - γ 2) +
      w 2 * w 3 * (s * γ 2 - γ 3) + w 3 * w 4 * (s * γ 3 - γ 4) +
      w 4 * w 0 * (s * γ 4 - γ 0) -
      ((s - 1) / 2) * (w 0 * w 2 * (γ 0 + γ 2) + w 1 * w 3 * (γ 1 + γ 3) +
        w 2 * w 4 * (γ 2 + γ 4) + w 3 * w 0 * (γ 3 + γ 0) + w 4 * w 1 * (γ 4 + γ 1)) := by
  have hcb : ∀ i j : Fin 5, (c5Digraph.cumBall 2 i j = true ∧ c5Digraph.adj i j = false) ↔
      (i.val + 2) % 5 = j.val := fun i j => by
    rw [c5Digraph.cumBall_eq_true_iff]
    constructor
    · rintro ⟨⟨t, ht1, ht2, hw⟩, hna⟩
      have : t = 1 ∨ t = 2 := by omega
      rcases this with rfl | rfl
      · obtain ⟨z, h1, h2⟩ := hw; change z = j at h2; subst z; rw [h1] at hna; cases hna
      · obtain ⟨k, h1, y, h2, h3⟩ := hw; change y = j at h3; subst y
        fin_cases i <;> fin_cases k <;> fin_cases j <;> simp_all [c5Digraph]
    · intro h2
      have hna : c5Digraph.adj i j = false := by fin_cases i <;> fin_cases j <;> simp_all [c5Digraph]
      refine ⟨⟨2, by omega, le_rfl, ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩, ?_, j, ?_, rfl⟩, hna⟩ <;>
        (fin_cases i <;> fin_cases j <;> simp_all [c5Digraph])
  unfold pePhi
  simp_rw [hcb]
  conv_lhs => simp [Fin.sum_univ_five, c5Digraph]

private def finRot4 (k : Fin 4) : Fin 4 ≃ Fin 4 where
  toFun i := ⟨(i.val + (3 + 4 - k.val) % 4) % 4, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + (4 - (3 + 4 - k.val) % 4)) % 4, Nat.mod_lt _ (by omega)⟩
  left_inv i := by fin_cases i <;> fin_cases k <;> decide
  right_inv i := by fin_cases i <;> fin_cases k <;> decide

private lemma c4_pePhi_exists (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) {s : ℝ} (hs : 1 < s) :
    ∃ γ : Fin 4 → ℝ, (∀ i, 1 ≤ γ i ∧ γ i ≤ s ^ 2) ∧ pePhi c4Digraph w s γ ≤ 0 := by
  -- Rotate minimum weight to vertex 3 via automorphism `r ↦ (r + k) % 4`!
  obtain ⟨kmin, _, hkmin⟩ := Finset.exists_min_image Finset.univ w ⟨0, Finset.mem_univ 0⟩
  let σ : Fin 4 ≃ Fin 4 := finRot4 kmin
  have hσ_iso : ∀ u v : Fin 4, c4Digraph.adj u v = c4Digraph.adj (σ u) (σ v) := fun u v => by
    dsimp only [σ]; fin_cases u <;> fin_cases v <;> fin_cases kmin <;> decide
  let w' : Fin 4 → ℝ := fun a => w (σ.symm a)
  have hw' : ∀ a, 0 ≤ w' a := fun a => hw (σ.symm a)
  have hσ3 : σ.symm 3 = kmin := by dsimp only [σ]; fin_cases kmin <;> decide
  have hw'3_min : ∀ a : Fin 4, w' 3 ≤ w' a := fun a => by
    dsimp only [w']; rw [hσ3]; exact hkmin (σ.symm a) (Finset.mem_univ _)
  suffices h' : ∃ γ : Fin 4 → ℝ, (∀ i, 1 ≤ γ i ∧ γ i ≤ s ^ 2) ∧ pePhi c4Digraph w' s γ ≤ 0 by
    obtain ⟨γ, hγ, hle⟩ := h'
    refine ⟨fun u => γ (σ u), fun u => hγ (σ u), ?_⟩
    rw [pePhi_iso c4Digraph c4Digraph σ hσ_iso w s γ]; exact hle
  have hs_ge1 : 1 ≤ s := hs.le
  have hs2_ge1 : 1 ≤ s ^ 2 := by nlinarith
  have hs_le_s2 : s ≤ s ^ 2 := by nlinarith
  have hs1 : 0 < s - 1 := by linarith
  by_cases h1 : w' 1 ≤ w' 0 ∧ w' 1 ≤ w' 2
  · refine ⟨![1, 1, 1, 1], fun i => by fin_cases i <;> exact ⟨le_rfl, hs2_ge1⟩, ?_⟩
    rw [c4_pePhi_formula]
    have hid : w' 0 * w' 1 * (s * (![1, 1, 1, 1] : Fin 4 → ℝ) 0 - (![1, 1, 1, 1] : Fin 4 → ℝ) 1) +
        w' 1 * w' 2 * (s * (![1, 1, 1, 1] : Fin 4 → ℝ) 1 - (![1, 1, 1, 1] : Fin 4 → ℝ) 2) +
        w' 2 * w' 3 * (s * (![1, 1, 1, 1] : Fin 4 → ℝ) 2 - (![1, 1, 1, 1] : Fin 4 → ℝ) 3) +
        w' 3 * w' 0 * (s * (![1, 1, 1, 1] : Fin 4 → ℝ) 3 - (![1, 1, 1, 1] : Fin 4 → ℝ) 0) -
        (s - 1) / 2 * (2 * w' 0 * w' 2 * ((![1, 1, 1, 1] : Fin 4 → ℝ) 0 + (![1, 1, 1, 1] : Fin 4 → ℝ) 2) +
          2 * w' 1 * w' 3 * ((![1, 1, 1, 1] : Fin 4 → ℝ) 1 + (![1, 1, 1, 1] : Fin 4 → ℝ) 3)) =
        (s - 1) * ((w' 0 - w' 1) * (w' 3 - w' 2) + (w' 2 - w' 1) * (w' 3 - w' 0)) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos hs1.le (by nlinarith [hw'3_min 0, hw'3_min 2, h1.1, h1.2])
  · by_cases h2 : w' 2 ≤ w' 1
    · refine ⟨![1, s, s ^ 2, 1], fun i => by
        fin_cases i
        · exact ⟨le_rfl, hs2_ge1⟩
        · exact ⟨hs_ge1, hs_le_s2⟩
        · exact ⟨hs2_ge1, le_rfl⟩
        · exact ⟨le_rfl, hs2_ge1⟩, ?_⟩
      rw [c4_pePhi_formula]
      have hid : w' 0 * w' 1 * (s * (![1, s, s ^ 2, 1] : Fin 4 → ℝ) 0 - (![1, s, s ^ 2, 1] : Fin 4 → ℝ) 1) +
          w' 1 * w' 2 * (s * (![1, s, s ^ 2, 1] : Fin 4 → ℝ) 1 - (![1, s, s ^ 2, 1] : Fin 4 → ℝ) 2) +
          w' 2 * w' 3 * (s * (![1, s, s ^ 2, 1] : Fin 4 → ℝ) 2 - (![1, s, s ^ 2, 1] : Fin 4 → ℝ) 3) +
          w' 3 * w' 0 * (s * (![1, s, s ^ 2, 1] : Fin 4 → ℝ) 3 - (![1, s, s ^ 2, 1] : Fin 4 → ℝ) 0) -
          (s - 1) / 2 * (2 * w' 0 * w' 2 * ((![1, s, s ^ 2, 1] : Fin 4 → ℝ) 0 + (![1, s, s ^ 2, 1] : Fin 4 → ℝ) 2) +
            2 * w' 1 * w' 3 * ((![1, s, s ^ 2, 1] : Fin 4 → ℝ) 1 + (![1, s, s ^ 2, 1] : Fin 4 → ℝ) 3)) =
          (s - 1) * (s ^ 2 * w' 2 * (w' 3 - w' 0) + (s + 1) * w' 3 * (w' 2 - w' 1) + w' 0 * (w' 3 - w' 2)) := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hid]
      exact mul_nonpos_of_nonneg_of_nonpos hs1.le (by
        have t1 : s ^ 2 * w' 2 * (w' 3 - w' 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by nlinarith [hw' 2]) (by linarith [hw'3_min 0])
        have t2 : (s + 1) * w' 3 * (w' 2 - w' 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by nlinarith [hw' 3]) (by linarith)
        have t3 : w' 0 * (w' 3 - w' 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw' 0) (by linarith [hw'3_min 2])
        linarith)
    · have h0 : w' 0 ≤ w' 1 := by by_contra hc; exact h1 ⟨le_of_not_ge hc, le_of_not_ge h2⟩
      refine ⟨![1, s, s ^ 2, s ^ 2], fun i => by
        fin_cases i
        · exact ⟨le_rfl, hs2_ge1⟩
        · exact ⟨hs_ge1, hs_le_s2⟩
        · exact ⟨hs2_ge1, le_rfl⟩
        · exact ⟨hs2_ge1, le_rfl⟩, ?_⟩
      rw [c4_pePhi_formula]
      have hid : w' 0 * w' 1 * (s * (![1, s, s ^ 2, s ^ 2] : Fin 4 → ℝ) 0 - (![1, s, s ^ 2, s ^ 2] : Fin 4 → ℝ) 1) +
          w' 1 * w' 2 * (s * (![1, s, s ^ 2, s ^ 2] : Fin 4 → ℝ) 1 - (![1, s, s ^ 2, s ^ 2] : Fin 4 → ℝ) 2) +
          w' 2 * w' 3 * (s * (![1, s, s ^ 2, s ^ 2] : Fin 4 → ℝ) 2 - (![1, s, s ^ 2, s ^ 2] : Fin 4 → ℝ) 3) +
          w' 3 * w' 0 * (s * (![1, s, s ^ 2, s ^ 2] : Fin 4 → ℝ) 3 - (![1, s, s ^ 2, s ^ 2] : Fin 4 → ℝ) 0) -
          (s - 1) / 2 * (2 * w' 0 * w' 2 * ((![1, s, s ^ 2, s ^ 2] : Fin 4 → ℝ) 0 + (![1, s, s ^ 2, s ^ 2] : Fin 4 → ℝ) 2) +
            2 * w' 1 * w' 3 * ((![1, s, s ^ 2, s ^ 2] : Fin 4 → ℝ) 1 + (![1, s, s ^ 2, s ^ 2] : Fin 4 → ℝ) 3)) =
          (s - 1) * (s ^ 2 * w' 2 * (w' 3 - w' 0) + (s ^ 2 + s) * w' 3 * (w' 0 - w' 1) + w' 0 * (w' 3 - w' 2)) := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hid]
      exact mul_nonpos_of_nonneg_of_nonpos hs1.le (by
        have t1 : s ^ 2 * w' 2 * (w' 3 - w' 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by nlinarith [hw' 2]) (by linarith [hw'3_min 0])
        have t2 : (s ^ 2 + s) * w' 3 * (w' 0 - w' 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by nlinarith [hw' 3]) (by linarith)
        have t3 : w' 0 * (w' 3 - w' 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw' 0) (by linarith [hw'3_min 2])
        linarith)

/-- **Theorem `V77-2B(i)` (3-Line Full `PE` on ALL Weighted `C_4`):**
    For EVERY nonnegative weight vector `w : Fin 4 → ℝ`, `ParabolicEnvelopeHolds c4Digraph w` holds! -/
theorem parabolicEnvelope_all_weighted_C4 (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ParabolicEnvelopeHolds c4Digraph w := by
  apply pePhi_nonpos_implies_parabolicEnvelope.2 c4Digraph w hw
  intro s hs
  refine ⟨c4_pePhi_exists w hw hs, ?_⟩
  let ρ : Fin 4 ≃ Fin 4 :=
    { toFun := fun i => ⟨3 - i.val, by omega⟩
      invFun := fun i => ⟨3 - i.val, by omega⟩
      left_inv := fun i => by fin_cases i <;> decide
      right_inv := fun i => by fin_cases i <;> decide }
  have hρ : ∀ u v : Fin 4, (revOriented c4Digraph).adj u v = c4Digraph.adj (ρ u) (ρ v) := fun u v => by
    fin_cases u <;> fin_cases v <;> decide
  obtain ⟨γ, hγ, hle⟩ := c4_pePhi_exists (fun a => w (ρ.symm a)) (fun a => hw _) hs
  refine ⟨fun u => γ (ρ u), fun u => hγ (ρ u), ?_⟩
  rw [pePhi_iso c4Digraph (revOriented c4Digraph) ρ hρ w s γ]; exact hle

private lemma c5_step3a_sos (t d1 d2 d3 u : ℝ) (ht : 0 ≤ t) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hd3 : 0 ≤ d3) (hu : 0 ≤ u) :
    let h_sub := 2 * (t + 1) ^ 2 * d1 ^ 2 + 3 * (t + 2) * d1 * d2 - (t + 1) * (3 * t + 4) * d1 * d3 -
      (t + 2) ^ 2 * d2 ^ 2 - (t + 2) * d2 * d3 - 2 * d3 ^ 2 + 2 * (d1 - d2 - d3) * u
    let L1_sub := -(t ^ 4 + 5 * t ^ 3 + 12 * t ^ 2 + 16 * t + 10) * d1 -
      (1 / 2) * t * (t ^ 3 + 4 * t ^ 2 + 6 * t + 2) * d2 +
      (1 / 2) * (t + 1) * (t + 2) * (2 * t ^ 2 + 5 * t + 6) * d3 - (t ^ 2 + 2 * t + 2) * u
    let D := (t + 1) * (t + 2) * (2 * t ^ 2 + 5 * t + 6)
    D * h_sub + (2 * (t + 1) * (3 * t + 4) * d1 + 4 * u) * L1_sub ≤ 0 := by
  intro h_sub L1_sub D
  set A11 : ℝ := 2 * (t + 1) * (t ^ 5 + 6 * t ^ 4 + 20 * t ^ 3 + 43 * t ^ 2 + 54 * t + 28)
  set A22 : ℝ := (t + 1) * (t + 2) ^ 3 * (2 * t ^ 2 + 5 * t + 6)
  set A12 : ℝ := -(t + 1) * (3 * t ^ 5 + 10 * t ^ 4 - 5 * t ^ 3 - 72 * t ^ 2 - 124 * t - 72)
  have hA11_pos : 0 < A11 := by dsimp only [A11]; positivity
  have hdisc : 4 * A11 * A22 - A12 ^ 2 =
      7 * t ^ 12 + 186 * t ^ 11 + 1897 * t ^ 10 + 10980 * t ^ 9 + 41721 * t ^ 8 +
      111506 * t ^ 7 + 216847 * t ^ 6 + 310752 * t ^ 5 + 326648 * t ^ 4 +
      245904 * t ^ 3 + 125744 * t ^ 2 + 39104 * t + 5568 := by dsimp only [A11, A22, A12]; ring
  have hdisc_nn : 0 ≤ 4 * A11 * A22 - A12 ^ 2 := by rw [hdisc]; positivity
  have hquad_nn : 0 ≤ A11 * d1 ^ 2 - A12 * d1 * d2 + A22 * d2 ^ 2 := by
    have hmul : 4 * A11 * (A11 * d1 ^ 2 - A12 * d1 * d2 + A22 * d2 ^ 2) =
        (2 * A11 * d1 - A12 * d2) ^ 2 + (4 * A11 * A22 - A12 ^ 2) * d2 ^ 2 := by ring
    have hnn : 0 ≤ 4 * A11 * (A11 * d1 ^ 2 - A12 * d1 * d2 + A22 * d2 ^ 2) := by
      rw [hmul]; positivity
    nlinarith
  have hid : D * h_sub + (2 * (t + 1) * (3 * t + 4) * d1 + 4 * u) * L1_sub =
      -(A11 * d1 ^ 2 - A12 * d1 * d2 + A22 * d2 ^ 2) -
      2 * (t ^ 2 + t + 2) * (3 * t ^ 2 + 9 * t + 8) * d1 * u -
      (t + 1) * (t + 2) ^ 2 * (2 * t ^ 2 + 5 * t + 6) * d2 * d3 -
      2 * (t ^ 2 + 3 * t + 3) * (3 * t ^ 2 + 6 * t + 4) * d2 * u -
      2 * (t + 1) * (t + 2) * (2 * t ^ 2 + 5 * t + 6) * d3 ^ 2 -
      4 * (t ^ 2 + 2 * t + 2) * u ^ 2 := by
    dsimp only [D, h_sub, L1_sub, A11, A22, A12]; ring
  rw [hid]
  have h1 : 0 ≤ 2 * (t ^ 2 + t + 2) * (3 * t ^ 2 + 9 * t + 8) * d1 * u := by positivity
  have h2 : 0 ≤ (t + 1) * (t + 2) ^ 2 * (2 * t ^ 2 + 5 * t + 6) * d2 * d3 := by positivity
  have h3 : 0 ≤ 2 * (t ^ 2 + 3 * t + 3) * (3 * t ^ 2 + 6 * t + 4) * d2 * u := by positivity
  have h4 : 0 ≤ 2 * (t + 1) * (t + 2) * (2 * t ^ 2 + 5 * t + 6) * d3 ^ 2 := by positivity
  have h5 : 0 ≤ 4 * (t ^ 2 + 2 * t + 2) * u ^ 2 := by positivity
  linarith

private lemma c5_step3b_sos (t d2 d3 r u : ℝ) (ht : 0 ≤ t) (hd2 : 0 ≤ d2)
    (hd3 : 0 ≤ d3) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    let d1 := d3 + r;
    -(t + 1) ^ 2 * (t ^ 2 + 2 * t + 2) * d1 * d2 -
      (1 / 2) * (t ^ 3 + 9 * t ^ 2 + 18 * t + 12) * d1 * d3 -
      (1 / 2) * (t + 2) ^ 2 * (t ^ 2 + 2 * t + 2) * d2 ^ 2 +
      (t + 1) * (t + 2) * (t ^ 2 + 3 * t + 3) * d2 * d3 - 2 * d3 ^ 2 -
      (t ^ 2 + 2 * t + 2) * d2 * u - 2 * d3 * u ≤ 0 := by
  intro d1
  set c22 : ℝ := (1 / 2) * (t + 2) ^ 2 * (t ^ 2 + 2 * t + 2)
  set c33 : ℝ := (1 / 2) * (t ^ 3 + 9 * t ^ 2 + 18 * t + 16)
  set c23 : ℝ := (t + 1) * (2 * t ^ 2 + 5 * t + 4)
  have hc22_pos : 0 < c22 := by dsimp only [c22]; positivity
  have hdisc : 4 * c22 * c33 - c23 ^ 2 =
      t ^ 7 + 11 * t ^ 6 + 58 * t ^ 5 + 181 * t ^ 4 + 358 * t ^ 3 + 447 * t ^ 2 + 328 * t + 112 := by
    dsimp only [c22, c33, c23]; ring
  have hdisc_nn : 0 ≤ 4 * c22 * c33 - c23 ^ 2 := by rw [hdisc]; positivity
  have hquad_nn : 0 ≤ c22 * d2 ^ 2 - c23 * d2 * d3 + c33 * d3 ^ 2 := by
    have hmul : 4 * c22 * (c22 * d2 ^ 2 - c23 * d2 * d3 + c33 * d3 ^ 2) =
        (2 * c22 * d2 - c23 * d3) ^ 2 + (4 * c22 * c33 - c23 ^ 2) * d3 ^ 2 := by ring
    have hnn : 0 ≤ 4 * c22 * (c22 * d2 ^ 2 - c23 * d2 * d3 + c33 * d3 ^ 2) := by
      rw [hmul]; positivity
    nlinarith
  have hid : -(t + 1) ^ 2 * (t ^ 2 + 2 * t + 2) * d1 * d2 -
      (1 / 2) * (t ^ 3 + 9 * t ^ 2 + 18 * t + 12) * d1 * d3 -
      (1 / 2) * (t + 2) ^ 2 * (t ^ 2 + 2 * t + 2) * d2 ^ 2 +
      (t + 1) * (t + 2) * (t ^ 2 + 3 * t + 3) * d2 * d3 - 2 * d3 ^ 2 -
      (t ^ 2 + 2 * t + 2) * d2 * u - 2 * d3 * u =
      -(c22 * d2 ^ 2 - c23 * d2 * d3 + c33 * d3 ^ 2) -
      (t + 1) ^ 2 * (t ^ 2 + 2 * t + 2) * r * d2 -
      (1 / 2) * (t ^ 3 + 9 * t ^ 2 + 18 * t + 12) * r * d3 -
      (t ^ 2 + 2 * t + 2) * d2 * u - 2 * d3 * u := by
    dsimp only [d1, c22, c33, c23]; ring
  rw [hid]
  have h1 : 0 ≤ (t + 1) ^ 2 * (t ^ 2 + 2 * t + 2) * r * d2 := by positivity
  have h2 : 0 ≤ (1 / 2) * (t ^ 3 + 9 * t ^ 2 + 18 * t + 12) * r * d3 := by positivity
  have h3 : 0 ≤ (t ^ 2 + 2 * t + 2) * d2 * u := by positivity
  have h4 : 0 ≤ 2 * d3 * u := by positivity
  linarith

private def finRot5 (k : Fin 5) : Fin 5 ≃ Fin 5 where
  toFun i := ⟨(i.val + (4 + 5 - k.val) % 5) % 5, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + (5 - (4 + 5 - k.val) % 5)) % 5, Nat.mod_lt _ (by omega)⟩
  left_inv i := by fin_cases i <;> fin_cases k <;> decide
  right_inv i := by fin_cases i <;> fin_cases k <;> decide

private lemma c5_pePhi_step3 (s w4 d0 d1 d2 d3 : ℝ) (hs : 1 < s)
    (hw4_nn : 0 ≤ w4) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (hh_pos : 0 < d0 * d1 + d1 * d2 + d2 * d3 - d0 * d2 - d1 * d3 - d0 * d3)
    (h1_pos : 0 < ((s ^ 2 + s + 1) * d2 * d3 - ((s ^ 2 + 1) / 2) * d0 * d2 - ((s + 1) / 2) * d1 * d3 - d0 * d3) +
      w4 * (-((s ^ 2 + 1) / 2) * d0 - (s + 1) * d1 + s * d2 + ((2 * s ^ 2 + s + 1) / 2) * d3))
    (hL2 : 0 ≤ ((s ^ 2 + s + 2) / 2) * d0 - s ^ 2 * d1 - ((s + 1) ^ 2 / 2) * d2 - d3) :
    False := by
  let t : ℝ := s - 1
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have hs0 : 0 < s := by linarith
  let h_val : ℝ := d0 * d1 + d1 * d2 + d2 * d3 - d0 * d2 - d1 * d3 - d0 * d3
  let P10 : ℝ := (s ^ 2 + s + 1) * d2 * d3 - ((s ^ 2 + 1) / 2) * d0 * d2 - ((s + 1) / 2) * d1 * d3 - d0 * d3
  let L1 : ℝ := -((s ^ 2 + 1) / 2) * d0 - (s + 1) * d1 + s * d2 + ((2 * s ^ 2 + s + 1) / 2) * d3
  let u : ℝ := ((s ^ 2 + s + 2) / 2) * d0 - s ^ 2 * d1 - ((s + 1) ^ 2 / 2) * d2 - d3
  have hden_pos : 0 < s ^ 2 + s + 2 := by positivity
  have hd0_eq : (s ^ 2 + s + 2) * d0 = 2 * s ^ 2 * d1 + (s + 1) ^ 2 * d2 + 2 * d3 + 2 * u := by
    dsimp only [u]; ring
  have hs_eq : s = t + 1 := by dsimp only [t]; ring
  have hh_sub : (s ^ 2 + s + 2) * h_val =
      2 * (t + 1) ^ 2 * d1 ^ 2 + 3 * (t + 2) * d1 * d2 - (t + 1) * (3 * t + 4) * d1 * d3 -
      (t + 2) ^ 2 * d2 ^ 2 - (t + 2) * d2 * d3 - 2 * d3 ^ 2 + 2 * (d1 - d2 - d3) * u := by
    have h1 : (s ^ 2 + s + 2) * h_val =
        ((s ^ 2 + s + 2) * d0) * (d1 - d2 - d3) + (s ^ 2 + s + 2) * (d1 * d2 + d2 * d3 - d1 * d3) := by
      dsimp only [h_val]; ring
    rw [h1, hd0_eq, hs_eq]; ring
  have hL1_sub : (s ^ 2 + s + 2) * L1 =
      -(t ^ 4 + 5 * t ^ 3 + 12 * t ^ 2 + 16 * t + 10) * d1 -
      (1 / 2) * t * (t ^ 3 + 4 * t ^ 2 + 6 * t + 2) * d2 +
      (1 / 2) * (t + 1) * (t + 2) * (2 * t ^ 2 + 5 * t + 6) * d3 - (t ^ 2 + 2 * t + 2) * u := by
    have h1 : (s ^ 2 + s + 2) * L1 =
        -((s ^ 2 + 1) / 2) * ((s ^ 2 + s + 2) * d0) +
        (s ^ 2 + s + 2) * (-(s + 1) * d1 + s * d2 + ((2 * s ^ 2 + s + 1) / 2) * d3) := by
      dsimp only [L1]; ring
    rw [h1, hd0_eq, hs_eq]; ring
  have hP1_sub : (s ^ 2 + s + 2) * P10 =
      -(t + 1) ^ 2 * (t ^ 2 + 2 * t + 2) * d1 * d2 -
      (1 / 2) * (t ^ 3 + 9 * t ^ 2 + 18 * t + 12) * d1 * d3 -
      (1 / 2) * (t + 2) ^ 2 * (t ^ 2 + 2 * t + 2) * d2 ^ 2 +
      (t + 1) * (t + 2) * (t ^ 2 + 3 * t + 3) * d2 * d3 - 2 * d3 ^ 2 -
      (t ^ 2 + 2 * t + 2) * d2 * u - 2 * d3 * u := by
    have h1 : (s ^ 2 + s + 2) * P10 =
        ((s ^ 2 + s + 2) * d0) * (-((s ^ 2 + 1) / 2) * d2 - d3) +
        (s ^ 2 + s + 2) * ((s ^ 2 + s + 1) * d2 * d3 - ((s + 1) / 2) * d1 * d3) := by
      dsimp only [P10]; ring
    rw [h1, hd0_eq, hs_eq]; ring
  have hL1_neg : L1 < 0 := by
    have hsos := c5_step3a_sos t d1 d2 d3 u ht_pos.le hd1 hd2 hd3 hL2
    dsimp only at hsos
    rw [← hh_sub, ← hL1_sub] at hsos
    have hD_pos : 0 < (t + 1) * (t + 2) * (2 * t ^ 2 + 5 * t + 6) := by positivity
    have hDh_pos : 0 < (t + 1) * (t + 2) * (2 * t ^ 2 + 5 * t + 6) * ((s ^ 2 + s + 2) * h_val) :=
      mul_pos hD_pos (mul_pos hden_pos hh_pos)
    have hcoef_nn : 0 ≤ 2 * (t + 1) * (3 * t + 4) * d1 + 4 * u := by
      have : 0 ≤ u := hL2
      positivity
    have hL1sub_neg : (s ^ 2 + s + 2) * L1 < 0 := by
      by_contra hge; push Not at hge
      have hmul := mul_nonneg hcoef_nn hge
      linarith
    exact neg_of_mul_neg_right hL1sub_neg hden_pos.le
  have hd1_gt_d3 : d3 < d1 := by
    by_contra hle; push Not at hle
    have hu_nn : 0 ≤ u := hL2
    have hf0 : -(t + 2) ^ 2 * d2 ^ 2 - (t + 2) * d2 * d3 - 2 * d3 ^ 2 + 2 * (-d2 - d3) * u ≤ 0 := by
      have h1 : 0 ≤ (t + 2) ^ 2 * d2 ^ 2 := by positivity
      have h2 : 0 ≤ (t + 2) * d2 * d3 := by positivity
      have h3 : 0 ≤ 2 * d3 ^ 2 := by positivity
      have h4 : 0 ≤ 2 * (d2 + d3) * u := by positivity
      linarith
    have hfd3 : 2 * (t + 1) ^ 2 * d3 ^ 2 + 3 * (t + 2) * d3 * d2 - (t + 1) * (3 * t + 4) * d3 * d3 -
        (t + 2) ^ 2 * d2 ^ 2 - (t + 2) * d2 * d3 - 2 * d3 ^ 2 + 2 * (d3 - d2 - d3) * u ≤ 0 := by
      have hid : 2 * (t + 1) ^ 2 * d3 ^ 2 + 3 * (t + 2) * d3 * d2 - (t + 1) * (3 * t + 4) * d3 * d3 -
          (t + 2) ^ 2 * d2 ^ 2 - (t + 2) * d2 * d3 - 2 * d3 ^ 2 + 2 * (d3 - d2 - d3) * u =
          -((t + 2) * d2 - d3) ^ 2 - (t ^ 2 + 3 * t + 3) * d3 ^ 2 - 2 * d2 * u := by ring
      rw [hid]
      have h1 : 0 ≤ ((t + 2) * d2 - d3) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (t ^ 2 + 3 * t + 3) * d3 ^ 2 := by positivity
      have h3 : 0 ≤ 2 * d2 * u := by positivity
      linarith
    by_cases hd30 : d3 = 0
    · have hd10 : d1 = 0 := le_antisymm (hd30 ▸ hle) hd1
      have hval0 : (s ^ 2 + s + 2) * h_val ≤ 0 := by
        rw [hh_sub, hd10, hd30]
        have h1 : 0 ≤ (t + 2) ^ 2 * d2 ^ 2 := by positivity
        have h2 : 0 ≤ 2 * d2 * u := by positivity
        linarith
      have hval_pos : 0 < (s ^ 2 + s + 2) * h_val := mul_pos hden_pos hh_pos
      linarith
    · have hd3_pos : 0 < d3 := lt_of_le_of_ne hd3 (Ne.symm hd30)
      have hconv : d3 * ((s ^ 2 + s + 2) * h_val) =
          (d3 - d1) * (-(t + 2) ^ 2 * d2 ^ 2 - (t + 2) * d2 * d3 - 2 * d3 ^ 2 + 2 * (-d2 - d3) * u) +
          d1 * (2 * (t + 1) ^ 2 * d3 ^ 2 + 3 * (t + 2) * d3 * d2 - (t + 1) * (3 * t + 4) * d3 * d3 -
            (t + 2) ^ 2 * d2 ^ 2 - (t + 2) * d2 * d3 - 2 * d3 ^ 2 + 2 * (d3 - d2 - d3) * u) -
          2 * (t + 1) ^ 2 * d3 * d1 * (d3 - d1) := by rw [hh_sub]; ring
      have hle0 : d3 * ((s ^ 2 + s + 2) * h_val) ≤ 0 := by
        rw [hconv]
        have t1 : (d3 - d1) * (-(t + 2) ^ 2 * d2 ^ 2 - (t + 2) * d2 * d3 - 2 * d3 ^ 2 + 2 * (-d2 - d3) * u) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hf0
        have t2 : d1 * (2 * (t + 1) ^ 2 * d3 ^ 2 + 3 * (t + 2) * d3 * d2 - (t + 1) * (3 * t + 4) * d3 * d3 -
            (t + 2) ^ 2 * d2 ^ 2 - (t + 2) * d2 * d3 - 2 * d3 ^ 2 + 2 * (d3 - d2 - d3) * u) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hd1 hfd3
        have t3 : 0 ≤ 2 * (t + 1) ^ 2 * d3 * d1 * (d3 - d1) := by
          have : 0 ≤ d3 - d1 := by linarith
          positivity
        linarith
      have hpos : 0 < d3 * ((s ^ 2 + s + 2) * h_val) := mul_pos hd3_pos (mul_pos hden_pos hh_pos)
      linarith
  have hP1_le0 : P10 ≤ 0 := by
    have hsos := c5_step3b_sos t d2 d3 (d1 - d3) u ht_pos.le hd2 hd3 (by linarith) hL2
    have hd1_rew : d3 + (d1 - d3) = d1 := by ring
    dsimp only at hsos; rw [hd1_rew, ← hP1_sub] at hsos
    exact nonpos_of_mul_nonpos_right hsos hden_pos
  have hwL1 : w4 * L1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw4_nn hL1_neg.le
  change 0 < P10 + w4 * L1 at h1_pos
  linarith

private lemma c5_pePhi_step12 (s w4 d0 d1 d2 d3 : ℝ) (hs : 1 < s)
    (hw4_nn : 0 ≤ w4) (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (h1_pos : 0 < ((s ^ 2 + s + 1) * d2 * d3 - ((s ^ 2 + 1) / 2) * d0 * d2 - ((s + 1) / 2) * d1 * d3 - d0 * d3) +
      w4 * (-((s ^ 2 + 1) / 2) * d0 - (s + 1) * d1 + s * d2 + ((2 * s ^ 2 + s + 1) / 2) * d3))
    (h2_pos : 0 < (d0 * d1 - ((s + 1) / 2) * d0 * d2 - ((s ^ 2 + 1) / 2) * (d1 * d3 + d0 * d3)) +
      w4 * (((s ^ 2 + s + 2) / 2) * d0 - s ^ 2 * d1 - ((s + 1) ^ 2 / 2) * d2 - d3))
    (hL2 : ((s ^ 2 + s + 2) / 2) * d0 - s ^ 2 * d1 - ((s + 1) ^ 2 / 2) * d2 - d3 < 0) :
    False := by
  have hs0 : 0 < s := by linarith
  let P10 : ℝ := (s ^ 2 + s + 1) * d2 * d3 - ((s ^ 2 + 1) / 2) * d0 * d2 - ((s + 1) / 2) * d1 * d3 - d0 * d3
  let P20 : ℝ := d0 * d1 - ((s + 1) / 2) * d0 * d2 - ((s ^ 2 + 1) / 2) * (d1 * d3 + d0 * d3)
  let L1 : ℝ := -((s ^ 2 + 1) / 2) * d0 - (s + 1) * d1 + s * d2 + ((2 * s ^ 2 + s + 1) / 2) * d3
  have hwL2 : w4 * (((s ^ 2 + s + 2) / 2) * d0 - s ^ 2 * d1 - ((s + 1) ^ 2 / 2) * d2 - d3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw4_nn hL2.le
  have hP20_pos : 0 < P20 := by dsimp only [P20]; linarith
  have hd0d1_pos : 0 < d0 * d1 := by
    have h1 : 0 ≤ ((s + 1) / 2) * d0 * d2 := by positivity
    have h2 : 0 ≤ ((s ^ 2 + 1) / 2) * (d1 * d3 + d0 * d3) := by positivity
    dsimp only [P20] at hP20_pos; linarith
  have hd0_pos : 0 < d0 := by
    rcases lt_or_eq_of_le hd0 with h | h; · exact h
    · rw [← h, zero_mul] at hd0d1_pos; linarith
  have hd1_pos : 0 < d1 := by
    rcases lt_or_eq_of_le hd1 with h | h; · exact h
    · rw [← h, mul_zero] at hd0d1_pos; linarith
  have hP10_neg : P10 < 0 := by
    by_cases hd23 : d2 * d3 = 0
    · by_cases hd30 : d3 = 0
      · by_cases hd20 : d2 = 0
        · exfalso
          have hP0 : P10 = 0 := by dsimp only [P10]; rw [hd20, hd30]; ring
          have hL1_neg : L1 < 0 := by
            have h1 : 0 < ((s ^ 2 + 1) / 2) * d0 := by positivity
            have h2 : 0 < (s + 1) * d1 := by positivity
            dsimp only [L1]; rw [hd20, hd30]; linarith
          have hwL1 : w4 * L1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw4_nn hL1_neg.le
          change 0 < P10 + w4 * L1 at h1_pos
          linarith
        · have hd2_pos : 0 < d2 := lt_of_le_of_ne hd2 (Ne.symm hd20)
          have hpos : 0 < ((s ^ 2 + 1) / 2) * d0 * d2 := by positivity
          dsimp only [P10]; rw [hd30]; linarith
      · have hd3_pos : 0 < d3 := lt_of_le_of_ne hd3 (Ne.symm hd30)
        have hpos : 0 < d0 * d3 := mul_pos hd0_pos hd3_pos
        have h1 : 0 ≤ ((s ^ 2 + 1) / 2) * d0 * d2 := by positivity
        have h2 : 0 ≤ ((s + 1) / 2) * d1 * d3 := by positivity
        dsimp only [P10]; rw [mul_assoc, hd23]; linarith
    · have hd23_pos : 0 < d2 * d3 := lt_of_le_of_ne (mul_nonneg hd2 hd3) (Ne.symm hd23)
      have hA_gt : ((s + 1) / 2) * d0 * d2 + ((s ^ 2 + 1) / 2) * d1 * d3 < d0 * d1 := by
        have : 0 ≤ ((s ^ 2 + 1) / 2) * (d0 * d3) := by positivity
        dsimp only [P20] at hP20_pos; linarith
      have hA_nn : 0 ≤ ((s + 1) / 2) * d0 * d2 + ((s ^ 2 + 1) / 2) * d1 * d3 := by positivity
      have ham1 : (s + 1) * (s ^ 2 + 1) * (d0 * d1) * (d2 * d3) ≤
          (((s + 1) / 2) * d0 * d2 + ((s ^ 2 + 1) / 2) * d1 * d3) ^ 2 := by
        have hsq : 0 ≤ (((s + 1) / 2) * d0 * d2 - ((s ^ 2 + 1) / 2) * d1 * d3) ^ 2 := sq_nonneg _
        have hid : (((s + 1) / 2) * d0 * d2 + ((s ^ 2 + 1) / 2) * d1 * d3) ^ 2 -
            (s + 1) * (s ^ 2 + 1) * (d0 * d1) * (d2 * d3) =
            (((s + 1) / 2) * d0 * d2 - ((s ^ 2 + 1) / 2) * d1 * d3) ^ 2 := by ring
        linarith
      have hA_sq : (((s + 1) / 2) * d0 * d2 + ((s ^ 2 + 1) / 2) * d1 * d3) ^ 2 < (d0 * d1) ^ 2 := by
        have h1 : (((s + 1) / 2) * d0 * d2 + ((s ^ 2 + 1) / 2) * d1 * d3) *
            (((s + 1) / 2) * d0 * d2 + ((s ^ 2 + 1) / 2) * d1 * d3) < (d0 * d1) * (d0 * d1) :=
          mul_lt_mul'' hA_gt hA_gt hA_nn hA_nn
        simpa [sq] using h1
      have hlt_sq : (s + 1) * (s ^ 2 + 1) * (d2 * d3) * (d0 * d1) < (d0 * d1) * (d0 * d1) := by
        have : (s + 1) * (s ^ 2 + 1) * (d0 * d1) * (d2 * d3) = (s + 1) * (s ^ 2 + 1) * (d2 * d3) * (d0 * d1) := by ring
        linarith [show (d0 * d1) ^ 2 = (d0 * d1) * (d0 * d1) by ring]
      have hd01_gt : (s + 1) * (s ^ 2 + 1) * (d2 * d3) < d0 * d1 := lt_of_mul_lt_mul_right hlt_sq hd0d1_pos.le
      have ham2 : (s ^ 2 + 1) * (s + 1) * (d0 * d1) * (d2 * d3) ≤
          (((s ^ 2 + 1) / 2) * d0 * d2 + ((s + 1) / 2) * d1 * d3) ^ 2 := by
        have hsq : 0 ≤ (((s ^ 2 + 1) / 2) * d0 * d2 - ((s + 1) / 2) * d1 * d3) ^ 2 := sq_nonneg _
        have hid : (((s ^ 2 + 1) / 2) * d0 * d2 + ((s + 1) / 2) * d1 * d3) ^ 2 -
            (s ^ 2 + 1) * (s + 1) * (d0 * d1) * (d2 * d3) =
            (((s ^ 2 + 1) / 2) * d0 * d2 - ((s + 1) / 2) * d1 * d3) ^ 2 := by ring
        linarith
      have hfac_pos : 0 < (s ^ 2 + 1) * (s + 1) * (d2 * d3) := by positivity
      have hB_gt : ((s ^ 2 + 1) * (s + 1) * (d2 * d3)) ^ 2 <
          (((s ^ 2 + 1) / 2) * d0 * d2 + ((s + 1) / 2) * d1 * d3) ^ 2 := by
        have hmul := mul_lt_mul_of_pos_left hd01_gt hfac_pos
        have hid1 : (s ^ 2 + 1) * (s + 1) * (d2 * d3) * ((s + 1) * (s ^ 2 + 1) * (d2 * d3)) =
            ((s ^ 2 + 1) * (s + 1) * (d2 * d3)) ^ 2 := by ring
        have hid2 : (s ^ 2 + 1) * (s + 1) * (d2 * d3) * (d0 * d1) =
            (s ^ 2 + 1) * (s + 1) * (d0 * d1) * (d2 * d3) := by ring
        linarith
      have hB_lin : (s ^ 2 + 1) * (s + 1) * (d2 * d3) <
          ((s ^ 2 + 1) / 2) * d0 * d2 + ((s + 1) / 2) * d1 * d3 := by
        by_contra hle; push Not at hle
        have hnn : 0 ≤ ((s ^ 2 + 1) / 2) * d0 * d2 + ((s + 1) / 2) * d1 * d3 := by positivity
        have hsq := mul_le_mul hle hle hnn hfac_pos.le
        simp only [← sq] at hsq; linarith
      have hcoef_gt : (s ^ 2 + s + 1) * (d2 * d3) < (s ^ 2 + 1) * (s + 1) * (d2 * d3) := by
        have : s ^ 2 + s + 1 < (s ^ 2 + 1) * (s + 1) := by
          have hs3 : 0 < s ^ 3 := by positivity
          linarith [show (s ^ 2 + 1) * (s + 1) - (s ^ 2 + s + 1) = s ^ 3 by ring]
        exact mul_lt_mul_of_pos_right this hd23_pos
      have h3 : 0 ≤ d0 * d3 := by positivity
      dsimp only [P10]; linarith
  have hL1_le : L1 ≤ 0 := by
    have hd1_gt : ((s + 1) / 2) * d2 + ((s ^ 2 + 1) / 2) * d3 < d1 := by
      have h1 : 0 ≤ ((s ^ 2 + 1) / 2) * (d1 * d3) := by positivity
      have h2 : d0 * (((s + 1) / 2) * d2 + ((s ^ 2 + 1) / 2) * d3) < d0 * d1 := by
        dsimp only [P20] at hP20_pos; linarith
      exact lt_of_mul_lt_mul_left h2 hd0_pos.le
    have hd0_gt : ((s ^ 2 + 1) / 2) * d3 < d0 := by
      have h1 : 0 ≤ ((s + 1) / 2) * d0 * d2 := by positivity
      have h2 : 0 ≤ ((s ^ 2 + 1) / 2) * (d0 * d3) := by positivity
      have h3 : d1 * (((s ^ 2 + 1) / 2) * d3) < d1 * d0 := by
        dsimp only [P20] at hP20_pos; linarith
      exact lt_of_mul_lt_mul_left h3 hd1_pos.le
    have hsub1 : -((s ^ 2 + 1) / 2) * d0 < -((s ^ 2 + 1) / 2) * (((s ^ 2 + 1) / 2) * d3) := by
      have hmul := mul_lt_mul_of_pos_left hd0_gt (by positivity : 0 < (s ^ 2 + 1) / 2)
      linarith
    have hsub2 : -(s + 1) * d1 < -(s + 1) * (((s + 1) / 2) * d2 + ((s ^ 2 + 1) / 2) * d3) := by
      have hmul := mul_lt_mul_of_pos_left hd1_gt (by positivity : 0 < s + 1)
      linarith
    have hbd : -((s ^ 2 + 1) / 2) * (((s ^ 2 + 1) / 2) * d3) -
        (s + 1) * (((s + 1) / 2) * d2 + ((s ^ 2 + 1) / 2) * d3) +
        s * d2 + ((2 * s ^ 2 + s + 1) / 2) * d3 =
        -((s ^ 2 + 1) / 2) * d2 - ((s ^ 4 + 2 * s ^ 3 + 1) / 4) * d3 := by ring
    have hc1 : 0 ≤ ((s ^ 2 + 1) / 2) * d2 := by positivity
    have hc2 : 0 ≤ ((s ^ 4 + 2 * s ^ 3 + 1) / 4) * d3 := by positivity
    dsimp only [L1]; linarith
  have hwL1 : w4 * L1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw4_nn hL1_le
  change 0 < P10 + w4 * L1 at h1_pos
  linarith

private lemma c5_pePhi_exists (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) {s : ℝ} (hs : 1 < s) :
    ∃ γ : Fin 5 → ℝ, (∀ i, 1 ≤ γ i ∧ γ i ≤ s ^ 2) ∧ pePhi c5Digraph w s γ ≤ 0 := by
  obtain ⟨kmin, _, hkmin⟩ := Finset.exists_min_image Finset.univ w ⟨0, Finset.mem_univ 0⟩
  let σ : Fin 5 ≃ Fin 5 := finRot5 kmin
  have hσ_iso : ∀ u v : Fin 5, c5Digraph.adj u v = c5Digraph.adj (σ u) (σ v) := fun u v => by
    dsimp only [σ]; fin_cases u <;> fin_cases v <;> fin_cases kmin <;> decide
  let w' : Fin 5 → ℝ := fun a => w (σ.symm a)
  have hw' : ∀ a, 0 ≤ w' a := fun a => hw (σ.symm a)
  have hσ4 : σ.symm 4 = kmin := by dsimp only [σ]; fin_cases kmin <;> decide
  have hw'4_min : ∀ a : Fin 5, w' 4 ≤ w' a := fun a => by
    dsimp only [w']; rw [hσ4]; exact hkmin (σ.symm a) (Finset.mem_univ _)
  suffices h' : ∃ γ : Fin 5 → ℝ, (∀ i, 1 ≤ γ i ∧ γ i ≤ s ^ 2) ∧ pePhi c5Digraph w' s γ ≤ 0 by
    obtain ⟨γ, hγ, hle⟩ := h'
    refine ⟨fun u => γ (σ u), fun u => hγ (σ u), ?_⟩
    rw [pePhi_iso c5Digraph c5Digraph σ hσ_iso w s γ]; exact hle
  let w4 := w' 4
  let d0 := w' 0 - w4
  let d1 := w' 1 - w4
  let d2 := w' 2 - w4
  let d3 := w' 3 - w4
  let t := s - 1
  have hw4_nn : 0 ≤ w4 := hw' 4
  have hd0 : 0 ≤ d0 := sub_nonneg.mpr (hw'4_min 0)
  have hd1 : 0 ≤ d1 := sub_nonneg.mpr (hw'4_min 1)
  have hd2 : 0 ≤ d2 := sub_nonneg.mpr (hw'4_min 2)
  have hd3 : 0 ≤ d3 := sub_nonneg.mpr (hw'4_min 3)
  have ht_pos : 0 < t := sub_pos.mpr hs
  have hs_ge1 : 1 ≤ s := hs.le
  have hs2_ge1 : 1 ≤ s ^ 2 := one_le_pow₀ hs_ge1
  have hs_le_s2 : s ≤ s ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hs_ge1
  let γ0 : Fin 5 → ℝ := ![1, 1, 1, 1, 1]
  let γ1 : Fin 5 → ℝ := ![1, s, s ^ 2, 1, 1]
  let γ2 : Fin 5 → ℝ := ![1, 1, s, s ^ 2, s ^ 2]
  have hγ0_ok : ∀ i, 1 ≤ γ0 i ∧ γ0 i ≤ s ^ 2 := fun i => by fin_cases i <;> exact ⟨le_rfl, hs2_ge1⟩
  have hγ1_ok : ∀ i, 1 ≤ γ1 i ∧ γ1 i ≤ s ^ 2 := fun i => by
    fin_cases i
    · exact ⟨le_rfl, hs2_ge1⟩
    · exact ⟨hs_ge1, hs_le_s2⟩
    · exact ⟨hs2_ge1, le_rfl⟩
    · exact ⟨le_rfl, hs2_ge1⟩
    · exact ⟨le_rfl, hs2_ge1⟩
  have hγ2_ok : ∀ i, 1 ≤ γ2 i ∧ γ2 i ≤ s ^ 2 := fun i => by
    fin_cases i
    · exact ⟨le_rfl, hs2_ge1⟩
    · exact ⟨le_rfl, hs2_ge1⟩
    · exact ⟨hs_ge1, hs_le_s2⟩
    · exact ⟨hs2_ge1, le_rfl⟩
    · exact ⟨hs2_ge1, le_rfl⟩
  let h_val : ℝ := d0 * d1 + d1 * d2 + d2 * d3 - d0 * d2 - d1 * d3 - d0 * d3
  let P10 : ℝ := (s ^ 2 + s + 1) * d2 * d3 - ((s ^ 2 + 1) / 2) * d0 * d2 - ((s + 1) / 2) * d1 * d3 - d0 * d3
  let P20 : ℝ := d0 * d1 - ((s + 1) / 2) * d0 * d2 - ((s ^ 2 + 1) / 2) * (d1 * d3 + d0 * d3)
  let L1 : ℝ := -((s ^ 2 + 1) / 2) * d0 - (s + 1) * d1 + s * d2 + ((2 * s ^ 2 + s + 1) / 2) * d3
  let L2 : ℝ := ((s ^ 2 + s + 2) / 2) * d0 - s ^ 2 * d1 - ((s + 1) ^ 2 / 2) * d2 - d3
  have hw0 : w' 0 = w4 + d0 := by dsimp only [d0]; ring
  have hw1 : w' 1 = w4 + d1 := by dsimp only [d1]; ring
  have hw2 : w' 2 = w4 + d2 := by dsimp only [d2]; ring
  have hw3 : w' 3 = w4 + d3 := by dsimp only [d3]; ring
  have hφ0 : pePhi c5Digraph w' s γ0 = t * h_val := by
    rw [c5_pePhi_formula, hw0, hw1, hw2, hw3]
    simp only [γ0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h_val, t]; ring
  have hφ1 : pePhi c5Digraph w' s γ1 = t * (P10 + w4 * L1) := by
    rw [c5_pePhi_formula, hw0, hw1, hw2, hw3]
    simp only [γ1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, P10, L1, t]; ring
  have hφ2 : pePhi c5Digraph w' s γ2 = t * (P20 + w4 * L2) := by
    rw [c5_pePhi_formula, hw0, hw1, hw2, hw3]
    simp only [γ2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, P20, L2, t]; ring
  by_contra hall
  push Not at hall
  have hh_pos : 0 < h_val := pos_of_mul_pos_right (hφ0 ▸ hall γ0 hγ0_ok) ht_pos.le
  have h1_pos : 0 < P10 + w4 * L1 := pos_of_mul_pos_right (hφ1 ▸ hall γ1 hγ1_ok) ht_pos.le
  have h2_pos : 0 < P20 + w4 * L2 := pos_of_mul_pos_right (hφ2 ▸ hall γ2 hγ2_ok) ht_pos.le
  by_cases hL2 : 0 ≤ L2
  · exact c5_pePhi_step3 s w4 d0 d1 d2 d3 hs hw4_nn hd1 hd2 hd3 hh_pos h1_pos hL2
  · exact c5_pePhi_step12 s w4 d0 d1 d2 d3 hs hw4_nn hd0 hd1 hd2 hd3 h1_pos h2_pos (lt_of_not_ge hL2)

/-- **Theorem `V77-2B(ii)` (12-Line Full `PE` on ALL Weighted `C_5` — First Odd-Cycle Non-Bipartite `QFree(4)` Full `PE` Closure!):**
    For EVERY nonnegative weight vector `w : Fin 5 → ℝ`, `ParabolicEnvelopeHolds c5Digraph w` holds! -/
theorem parabolicEnvelope_all_weighted_C5 (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ParabolicEnvelopeHolds c5Digraph w := by
  apply pePhi_nonpos_implies_parabolicEnvelope.2 c5Digraph w hw
  intro s hs
  refine ⟨c5_pePhi_exists w hw hs, ?_⟩
  let ρ : Fin 5 ≃ Fin 5 :=
    { toFun := fun i => ⟨4 - i.val, by omega⟩
      invFun := fun i => ⟨4 - i.val, by omega⟩
      left_inv := fun i => by fin_cases i <;> decide
      right_inv := fun i => by fin_cases i <;> decide }
  have hρ : ∀ u v : Fin 5, (revOriented c5Digraph).adj u v = c5Digraph.adj (ρ u) (ρ v) := fun u v => by
    fin_cases u <;> fin_cases v <;> decide
  obtain ⟨γ, hγ, hle⟩ := c5_pePhi_exists (fun a => w (ρ.symm a)) (fun a => hw _) hs
  refine ⟨fun u => γ (ρ u), fun u => hγ (ρ u), ?_⟩
  rw [pePhi_iso c5Digraph (revOriented c5Digraph) ρ hρ w s γ]; exact hle

/-- **Theorem `V77-2B(iii)` (Exact Lexicographic Bilinear Decomposition, Nonpositive-Core `PE` Lift,
    & Arbitrary-Weight Full `PE` on ALL `C_4[K̄_s]` & `C_5[K̄_s]`):**
    Let `D : OrientedDigraph n` be any lexicographic substitution of `H : OrientedDigraph L` along
    a surjective block projection `proj : Fin n → Fin L`. Then:
    1. For ANY weights `w`, block sums `W a := ∑_{proj u = a} w u`, and block-constant potential
       `γ u = γBar (proj u)`:
       `pePhi D w s (γBar ∘ proj) = (s - 1) * ∑ a, γBar a * (∑_{u, v ∈ B_a} w_u D.symCoreMat_{uv} w_v) + pePhi H W s γBar`.
    2. Whenever every intra-block quadratic form is `≤ 0` (automatic for independent-set blowups!),
       `ParabolicEnvelopeHolds` lifts from `H` to `D`!
    3. In particular, **Full `PE` holds unconditionally for ALL arbitrary vertex weights `w ≥ 0`**
       on EVERY independent-set blowup `C_4[K̄_{s_0}, ..., K̄_{s_3}]` and `C_5[K̄_{s_0}, ..., K̄_{s_4}]`! -/
theorem parabolicEnvelope_lex_nonpositiveCore_lift :
    (∀ {n L : ℕ} (D : OrientedDigraph n) (H : OrientedDigraph L) (proj : Fin n → Fin L),
      Function.Surjective proj →
      (∀ u v : Fin n, proj u ≠ proj v → (D.adj u v = true ↔ H.adj (proj u) (proj v) = true)) →
      ∀ (w : Fin n → ℝ) (s : ℝ) (γBar : Fin L → ℝ),
        let W : Fin L → ℝ := fun a => ∑ u ∈ Finset.univ.filter (fun u => proj u = a), w u
        pePhi D w s (fun u => γBar (proj u)) =
          (s - 1) * (∑ a : Fin L, γBar a *
            ∑ u ∈ Finset.univ.filter (fun u => proj u = a),
              ∑ v ∈ Finset.univ.filter (fun v => proj v = a), w u * D.symCoreMat u v * w v) +
          pePhi H W s γBar) ∧
    (∀ {n : ℕ} (D : OrientedDigraph n) (proj : Fin n → Fin 4),
      Function.Surjective proj →
      (∀ u v : Fin n, D.adj u v = true ↔ c4Digraph.adj (proj u) (proj v) = true) →
      ∀ w : Fin n → ℝ, (∀ u, 0 ≤ w u) → ParabolicEnvelopeHolds D w) ∧
    (∀ {n : ℕ} (D : OrientedDigraph n) (proj : Fin n → Fin 5),
      Function.Surjective proj →
      (∀ u v : Fin n, D.adj u v = true ↔ c5Digraph.adj (proj u) (proj v) = true) →
      ∀ w : Fin n → ℝ, (∀ u, 0 ≤ w u) → ParabolicEnvelopeHolds D w) := by
  have hDecomp : ∀ {n L : ℕ} (D : OrientedDigraph n) (H : OrientedDigraph L) (proj : Fin n → Fin L),
      Function.Surjective proj →
      (∀ u v : Fin n, proj u ≠ proj v → (D.adj u v = true ↔ H.adj (proj u) (proj v) = true)) →
      ∀ (w : Fin n → ℝ) (s : ℝ) (γBar : Fin L → ℝ),
        let W : Fin L → ℝ := fun a => ∑ u ∈ Finset.univ.filter (fun u => proj u = a), w u
        pePhi D w s (fun u => γBar (proj u)) =
          (s - 1) * (∑ a : Fin L, γBar a *
            ∑ u ∈ Finset.univ.filter (fun u => proj u = a),
              ∑ v ∈ Finset.univ.filter (fun v => proj v = a), w u * D.symCoreMat u v * w v) +
          pePhi H W s γBar := by
    intro n L D H proj hsurj hlex w s γBar W
    -- Cross-block `N_2` exact characterization: for `proj u ≠ proj v`, `(u, v) ∈ N_2(D) ↔ (proj u, proj v) ∈ N_2(H)`!
    have hN2_cross : ∀ u v : Fin n, proj u ≠ proj v →
        ((D.cumBall 2 u v = true ∧ D.adj u v = false) ↔
         (H.cumBall 2 (proj u) (proj v) = true ∧ H.adj (proj u) (proj v) = false)) := fun u v hne => by
      have hna : D.adj u v = false ↔ H.adj (proj u) (proj v) = false := by
        simp only [Bool.eq_false_iff]; exact not_congr (hlex u v hne)
      constructor
      · rintro ⟨hcb, hf⟩
        have hHf := hna.mp hf
        obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 u v).mp hcb
        have : t = 1 ∨ t = 2 := by omega
        rcases this with rfl | rfl
        · obtain ⟨z, h1, h2⟩ := hw; change z = v at h2; subst z; rw [h1] at hf; cases hf
        · obtain ⟨z, huz, y, hzv, hy⟩ := hw; change y = v at hy; subst y
          have hzu : proj z ≠ proj u := fun heq => by
            have := (hlex z v (heq.symm ▸ hne)).mp hzv; rw [heq, hHf] at this; cases this
          have hzv' : proj z ≠ proj v := fun heq => by
            have := (hlex u z (heq.symm ▸ hne)).mp huz; rw [heq, hHf] at this; cases this
          exact ⟨(H.cumBall_eq_true_iff 2 (proj u) (proj v)).mpr
            ⟨2, by omega, le_rfl, proj z, (hlex u z hzu.symm).mp huz, proj v, (hlex z v hzv').mp hzv, rfl⟩, hHf⟩
      · rintro ⟨hcb, hHf⟩
        have hf := hna.mpr hHf
        obtain ⟨t, ht1, ht2, hw⟩ := (H.cumBall_eq_true_iff 2 (proj u) (proj v)).mp hcb
        have : t = 1 ∨ t = 2 := by omega
        rcases this with rfl | rfl
        · obtain ⟨c, h1, h2⟩ := hw; change c = proj v at h2; subst h2; rw [h1] at hHf; cases hHf
        · obtain ⟨c, hac, b, hcb', hb⟩ := hw; change b = proj v at hb; subst hb
          obtain ⟨z, rfl⟩ := hsurj c
          have hzu : proj u ≠ proj z := fun heq => by rw [heq, H.irrefl] at hac; cases hac
          have hzv : proj z ≠ proj v := fun heq => by rw [heq, H.irrefl] at hcb'; cases hcb'
          exact ⟨(D.cumBall_eq_true_iff 2 u v).mpr
            ⟨2, by omega, le_rfl, z, (hlex u z hzu).mpr hac, v, (hlex z v hzv).mpr hcb', rfl⟩, hf⟩
    -- Partition any double sum `∑ u, ∑ v, f u v` into `∑ a, ∑ b, ∑ u ∈ B_a, ∑ v ∈ B_b, f u v`!
    have hpart : ∀ f : Fin n → Fin n → ℝ,
        (∑ u : Fin n, ∑ v : Fin n, f u v) =
        ∑ a : Fin L, ∑ b : Fin L,
          ∑ u ∈ Finset.univ.filter (fun u => proj u = a),
            ∑ v ∈ Finset.univ.filter (fun v => proj v = b), f u v := fun f => by
      rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      have h1 : ∀ u, (∑ v : Fin n, f u v) =
          ∑ b : Fin L, ∑ v ∈ Finset.univ.filter (fun v => proj v = b), f u v := fun u =>
        (Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ => Finset.mem_univ _) _).symm
      rw [Finset.sum_comm]; simp_rw [h1]; exact Finset.sum_comm
    -- Intra-block identity: for `a = b`, `∑_{u, v ∈ B_a} (A_{uv} - N2_{uv}) w_u w_v = ∑_{u, v ∈ B_a} w_u E_{uv} w_v`!
    have hintra : ∀ a : Fin L,
        (∑ u ∈ Finset.univ.filter (fun u => proj u = a),
          ∑ v ∈ Finset.univ.filter (fun v => proj v = a),
            ((if D.adj u v = true then w u * w v * (s * γBar (proj u) - γBar (proj v)) else 0) -
             ((s - 1) / 2) * (if D.cumBall 2 u v = true ∧ D.adj u v = false then w u * w v * (γBar (proj u) + γBar (proj v)) else 0))) =
        (s - 1) * γBar a * ∑ u ∈ Finset.univ.filter (fun u => proj u = a),
          ∑ v ∈ Finset.univ.filter (fun v => proj v = a), w u * D.symCoreMat u v * w v := fun a => by
      set Ba := Finset.univ.filter (fun u : Fin n => proj u = a)
      have hE_pt : ∀ u v : Fin n, D.symCoreMat u v =
          (1 / 2) * (if D.adj u v = true then (1 : ℝ) else 0) +
          (1 / 2) * (if D.adj v u = true then (1 : ℝ) else 0) -
          (1 / 2) * (if D.cumBall 2 u v = true ∧ D.adj u v = false then (1 : ℝ) else 0) -
          (1 / 2) * (if D.cumBall 2 v u = true ∧ D.adj v u = false then (1 : ℝ) else 0) := fun u v => by
        simp only [OrientedDigraph.symCoreMat, OrientedDigraph.adjMat, OrientedDigraph.twoBallMat,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
          Matrix.of_apply, smul_eq_mul]
        have hcb_of_adj : ∀ x y : Fin n, D.adj x y = true → D.cumBall 2 x y = true := fun x y hxy =>
          (D.cumBall_eq_true_iff 2 x y).mpr ⟨1, le_rfl, by omega, y, hxy, rfl⟩
        by_cases h1 : D.adj u v = true <;> by_cases h2 : D.adj v u = true
        · exfalso; rw [D.antisymm u v h1] at h2; cases h2
        · have hc1 := hcb_of_adj u v h1
          by_cases hc2 : D.cumBall 2 v u = true <;> simp [h1, h2, hc1, hc2] <;> ring
        · have hc2 := hcb_of_adj v u h2
          by_cases hc1 : D.cumBall 2 u v = true <;> simp [h1, h2, hc1, hc2] <;> ring
        · have h1f : D.adj u v = false := Bool.eq_false_iff.mpr h1
          have h2f : D.adj v u = false := Bool.eq_false_iff.mpr h2
          by_cases hc1 : D.cumBall 2 u v = true <;> by_cases hc2 : D.cumBall 2 v u = true <;>
            simp [h1f, h2f, hc1, hc2]; ring
      have hsym : ∑ u ∈ Ba, ∑ v ∈ Ba, w u * D.symCoreMat u v * w v =
          ∑ u ∈ Ba, ∑ v ∈ Ba,
            ((if D.adj u v = true then w u * w v else 0) -
             (if D.cumBall 2 u v = true ∧ D.adj u v = false then w u * w v else 0)) := by
        simp_rw [hE_pt]
        have hsp : ∀ u v : Fin n, w u * ((1 / 2) * (if D.adj u v = true then (1 : ℝ) else 0) +
              (1 / 2) * (if D.adj v u = true then (1 : ℝ) else 0) -
              (1 / 2) * (if D.cumBall 2 u v = true ∧ D.adj u v = false then (1 : ℝ) else 0) -
              (1 / 2) * (if D.cumBall 2 v u = true ∧ D.adj v u = false then (1 : ℝ) else 0)) * w v =
            (1 / 2) * (if D.adj u v = true then w u * w v else 0) +
            (1 / 2) * (if D.adj v u = true then w u * w v else 0) -
            (1 / 2) * (if D.cumBall 2 u v = true ∧ D.adj u v = false then w u * w v else 0) -
            (1 / 2) * (if D.cumBall 2 v u = true ∧ D.adj v u = false then w u * w v else 0) := fun u v => by
          split_ifs <;> ring
        simp_rw [hsp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hs1 : (∑ u ∈ Ba, ∑ v ∈ Ba, (1 / 2) * (if D.adj v u = true then w u * w v else 0)) =
            ∑ u ∈ Ba, ∑ v ∈ Ba, (1 / 2) * (if D.adj u v = true then w u * w v else 0) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
            split_ifs <;> ring
        have hs2 : (∑ u ∈ Ba, ∑ v ∈ Ba, (1 / 2) * (if D.cumBall 2 v u = true ∧ D.adj v u = false then w u * w v else 0)) =
            ∑ u ∈ Ba, ∑ v ∈ Ba, (1 / 2) * (if D.cumBall 2 u v = true ∧ D.adj u v = false then w u * w v else 0) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
            split_ifs <;> ring
        rw [hs1, hs2]
        have hcomb : ∀ (f g : Fin n → Fin n → ℝ),
            (∑ u ∈ Ba, ∑ v ∈ Ba, f u v) + (∑ u ∈ Ba, ∑ v ∈ Ba, f u v) -
            (∑ u ∈ Ba, ∑ v ∈ Ba, g u v) - (∑ u ∈ Ba, ∑ v ∈ Ba, g u v) =
            (∑ u ∈ Ba, ∑ v ∈ Ba, 2 * f u v) - (∑ u ∈ Ba, ∑ v ∈ Ba, 2 * g u v) := fun f g => by
          have hf : (∑ u ∈ Ba, ∑ v ∈ Ba, f u v) + (∑ u ∈ Ba, ∑ v ∈ Ba, f u v) = ∑ u ∈ Ba, ∑ v ∈ Ba, 2 * f u v := by
            simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
          have hg : (∑ u ∈ Ba, ∑ v ∈ Ba, g u v) + (∑ u ∈ Ba, ∑ v ∈ Ba, g u v) = ∑ u ∈ Ba, ∑ v ∈ Ba, 2 * g u v := by
            simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
          linarith
        rw [hcomb]
        congr 1 <;> refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [hsym, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hpu : proj u = a := (Finset.mem_filter.mp hu).2
      have hpv : proj v = a := (Finset.mem_filter.mp hv).2
      rw [hpu, hpv]; split_ifs <;> ring
    -- Combine both sums in `pePhi D` using `hpart` and split each `(a, b)` into `a = b` vs `a ≠ b`!
    unfold pePhi
    have hcombD : (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then w u * w v * (s * γBar (proj u) - γBar (proj v)) else 0) -
        ((s - 1) / 2) * (∑ i : Fin n, ∑ j : Fin n,
          if D.cumBall 2 i j = true ∧ D.adj i j = false then w i * w j * (γBar (proj i) + γBar (proj j)) else 0) =
        ∑ u : Fin n, ∑ v : Fin n,
          ((if D.adj u v = true then w u * w v * (s * γBar (proj u) - γBar (proj v)) else 0) -
           ((s - 1) / 2) * (if D.cumBall 2 u v = true ∧ D.adj u v = false then w u * w v * (γBar (proj u) + γBar (proj v)) else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hcombH : (∑ a : Fin L, ∑ b : Fin L, if H.adj a b = true then W a * W b * (s * γBar a - γBar b) else 0) -
        ((s - 1) / 2) * (∑ a : Fin L, ∑ b : Fin L,
          if H.cumBall 2 a b = true ∧ H.adj a b = false then W a * W b * (γBar a + γBar b) else 0) =
        ∑ a : Fin L, ∑ b : Fin L,
          ((if H.adj a b = true then W a * W b * (s * γBar a - γBar b) else 0) -
           ((s - 1) / 2) * (if H.cumBall 2 a b = true ∧ H.adj a b = false then W a * W b * (γBar a + γBar b) else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hcombD, hcombH, hpart, Finset.mul_sum]
    have hRHS_pair : (∑ a : Fin L, (s - 1) * (γBar a * ∑ u ∈ Finset.univ.filter (fun u => proj u = a),
          ∑ v ∈ Finset.univ.filter (fun v => proj v = a), w u * D.symCoreMat u v * w v)) +
        ∑ a : Fin L, ∑ b : Fin L,
          ((if H.adj a b = true then W a * W b * (s * γBar a - γBar b) else 0) -
           ((s - 1) / 2) * (if H.cumBall 2 a b = true ∧ H.adj a b = false then W a * W b * (γBar a + γBar b) else 0)) =
        ∑ a : Fin L, ∑ b : Fin L,
          if a = b then
            (s - 1) * (γBar a * ∑ u ∈ Finset.univ.filter (fun u => proj u = a),
              ∑ v ∈ Finset.univ.filter (fun v => proj v = a), w u * D.symCoreMat u v * w v) +
            ((if H.adj a b = true then W a * W b * (s * γBar a - γBar b) else 0) -
             ((s - 1) / 2) * (if H.cumBall 2 a b = true ∧ H.adj a b = false then W a * W b * (γBar a + γBar b) else 0))
          else
            ((if H.adj a b = true then W a * W b * (s * γBar a - γBar b) else 0) -
             ((s - 1) / 2) * (if H.cumBall 2 a b = true ∧ H.adj a b = false then W a * W b * (γBar a + γBar b) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hite : (s - 1) * (γBar a * ∑ u ∈ Finset.univ.filter (fun u => proj u = a),
            ∑ v ∈ Finset.univ.filter (fun v => proj v = a), w u * D.symCoreMat u v * w v) =
          ∑ b : Fin L, if a = b then
            (s - 1) * (γBar a * ∑ u ∈ Finset.univ.filter (fun u => proj u = a),
              ∑ v ∈ Finset.univ.filter (fun v => proj v = a), w u * D.symCoreMat u v * w v) else 0 := by
        rw [Finset.sum_ite_eq]; simp
      conv_lhs => arg 1; rw [hite]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    rw [hRHS_pair]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab
      have hHaa : H.adj a a = false := H.irrefl a
      have hHcb : H.cumBall 2 a a = false := by
        rw [Bool.eq_false_iff]; intro hcb
        exact H.not_hasDirectedCycleLe_two (by
          obtain ⟨t, ht1, ht2, hw⟩ := (H.cumBall_eq_true_iff 2 a a).mp hcb
          exact ⟨t, ht1, ht2, a, hw⟩)
      simp only [↓reduceIte, hHaa, hHcb, false_and, Bool.false_eq_true, mul_zero, sub_zero, add_zero]
      rw [hintra a]; ring
    · simp only [hab, ↓reduceIte]
      have hcross : ∀ u ∈ Finset.univ.filter (fun u => proj u = a),
          ∀ v ∈ Finset.univ.filter (fun v => proj v = b),
            ((if D.adj u v = true then w u * w v * (s * γBar (proj u) - γBar (proj v)) else 0) -
             ((s - 1) / 2) * (if D.cumBall 2 u v = true ∧ D.adj u v = false then w u * w v * (γBar (proj u) + γBar (proj v)) else 0)) =
            w u * w v * ((if H.adj a b = true then s * γBar a - γBar b else 0) -
              ((s - 1) / 2) * (if H.cumBall 2 a b = true ∧ H.adj a b = false then γBar a + γBar b else 0)) := fun u hu v hv => by
        have hpu : proj u = a := (Finset.mem_filter.mp hu).2
        have hpv : proj v = b := (Finset.mem_filter.mp hv).2
        have hne : proj u ≠ proj v := by rw [hpu, hpv]; exact hab
        have hadj_iff := hlex u v hne
        have hn2_iff := hN2_cross u v hne
        rw [hpu, hpv] at hadj_iff hn2_iff ⊢
        by_cases h1 : H.adj a b = true <;> by_cases h2 : H.cumBall 2 a b = true ∧ H.adj a b = false
        · exfalso; rw [h1] at h2; cases h2.2
        · have hd1 := hadj_iff.mpr h1
          have hd2 : ¬(D.cumBall 2 u v = true ∧ D.adj u v = false) := fun h => h2 (hn2_iff.mp h)
          rw [ite_eq_left hd1, ite_eq_right hd2, ite_eq_left h1, ite_eq_right h2]; ring
        · have hd1 : ¬(D.adj u v = true) := fun h => h1 (hadj_iff.mp h)
          have hd2 := hn2_iff.mpr h2
          rw [ite_eq_right hd1, ite_eq_left hd2, ite_eq_right h1, ite_eq_left h2]; ring
        · have hd1 : ¬(D.adj u v = true) := fun h => h1 (hadj_iff.mp h)
          have hd2 : ¬(D.cumBall 2 u v = true ∧ D.adj u v = false) := fun h => h2 (hn2_iff.mp h)
          rw [ite_eq_right hd1, ite_eq_right hd2, ite_eq_right h1, ite_eq_right h2]; ring
      rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hcross u hu v hv]
      have hfac : ∀ C : ℝ, (∑ u ∈ Finset.univ.filter (fun u => proj u = a),
            ∑ v ∈ Finset.univ.filter (fun v => proj v = b), w u * w v * C) = W a * W b * C := fun C => by
        dsimp only [W]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac]; split_ifs <;> ring
  have hIndep_lift : ∀ {n L : ℕ} (D : OrientedDigraph n) (H : OrientedDigraph L) (proj : Fin n → Fin L),
      Function.Surjective proj →
      (∀ u v : Fin n, D.adj u v = true ↔ H.adj (proj u) (proj v) = true) →
      (∀ W : Fin L → ℝ, (∀ a, 0 ≤ W a) → ∀ s : ℝ, 1 < s →
        (∃ γ : Fin L → ℝ, (∀ a, 1 ≤ γ a ∧ γ a ≤ s ^ 2) ∧ pePhi H W s γ ≤ 0) ∧
        (∃ γ : Fin L → ℝ, (∀ a, 1 ≤ γ a ∧ γ a ≤ s ^ 2) ∧ pePhi (revOriented H) W s γ ≤ 0)) →
      ∀ w : Fin n → ℝ, (∀ u, 0 ≤ w u) → ParabolicEnvelopeHolds D w := by
    intro n L D H proj hsurj hind hH w hw
    apply pePhi_nonpos_implies_parabolicEnvelope.2 D w hw
    intro s hs
    let W : Fin L → ℝ := fun a => ∑ u ∈ Finset.univ.filter (fun u => proj u = a), w u
    have hW_nn : ∀ a, 0 ≤ W a := fun a => Finset.sum_nonneg fun u _ => hw u
    have hD_intra0 : ∀ (G : OrientedDigraph n) (K : OrientedDigraph L),
        (∀ u v : Fin n, G.adj u v = true ↔ K.adj (proj u) (proj v) = true) →
        ∀ a : Fin L, ∀ u ∈ Finset.univ.filter (fun u => proj u = a),
          ∀ v ∈ Finset.univ.filter (fun v => proj v = a), G.symCoreMat u v = 0 := fun G K hGK a u hu v hv => by
      have hpu : proj u = a := (Finset.mem_filter.mp hu).2
      have hpv : proj v = a := (Finset.mem_filter.mp hv).2
      have hadj : ∀ x y : Fin n, proj x = a → proj y = a → G.adj x y = false := fun x y hx hy => by
        rw [Bool.eq_false_iff]; intro h; have := (hGK x y).mp h; rw [hx, hy, K.irrefl] at this; cases this
      have hcb : ∀ x y : Fin n, proj x = a → proj y = a → G.cumBall 2 x y = false := fun x y hx hy => by
        rw [Bool.eq_false_iff]; intro h
        obtain ⟨t, ht1, ht2, hwk⟩ := (G.cumBall_eq_true_iff 2 x y).mp h
        have : t = 1 ∨ t = 2 := by omega
        rcases this with rfl | rfl
        · obtain ⟨z, h1, h2⟩ := hwk; change z = y at h2; subst z; rw [hadj x y hx hy] at h1; cases h1
        · obtain ⟨z, h1, y', h2, h3⟩ := hwk; change y' = y at h3; subst y'
          have h1' := (hGK x z).mp h1; have h2' := (hGK z y).mp h2
          rw [hx] at h1'; rw [hy] at h2'
          rw [K.antisymm a (proj z) h1'] at h2'; cases h2'
      simp only [OrientedDigraph.symCoreMat, OrientedDigraph.adjMat, OrientedDigraph.twoBallMat,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.of_apply, smul_eq_mul, hadj u v hpu hpv, hadj v u hpv hpu,
        hcb u v hpu hpv, hcb v u hpv hpu, Bool.false_eq_true, ↓reduceIte]
      ring
    constructor
    · obtain ⟨γBar, hγBar, hle⟩ := (hH W hW_nn s hs).1
      refine ⟨fun u => γBar (proj u), fun u => hγBar (proj u), ?_⟩
      rw [hDecomp D H proj hsurj (fun u v _ => hind u v) w s γBar]
      have hz : ∑ a : Fin L, γBar a * ∑ u ∈ Finset.univ.filter (fun u => proj u = a),
            ∑ v ∈ Finset.univ.filter (fun v => proj v = a), w u * D.symCoreMat u v * w v = 0 :=
        Finset.sum_eq_zero fun a _ => by
          rw [Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
            rw [hD_intra0 D H hind a u hu v hv]; ring, mul_zero]
      rw [hz, mul_zero, zero_add]; exact hle
    · obtain ⟨γBar, hγBar, hle⟩ := (hH W hW_nn s hs).2
      refine ⟨fun u => γBar (proj u), fun u => hγBar (proj u), ?_⟩
      have hind_rev : ∀ u v : Fin n, (revOriented D).adj u v = true ↔ (revOriented H).adj (proj u) (proj v) = true :=
        fun u v => hind v u
      rw [hDecomp (revOriented D) (revOriented H) proj hsurj (fun u v _ => hind_rev u v) w s γBar]
      have hz : ∑ a : Fin L, γBar a * ∑ u ∈ Finset.univ.filter (fun u => proj u = a),
            ∑ v ∈ Finset.univ.filter (fun v => proj v = a), w u * (revOriented D).symCoreMat u v * w v = 0 :=
        Finset.sum_eq_zero fun a _ => by
          rw [Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
            rw [hD_intra0 (revOriented D) (revOriented H) hind_rev a u hu v hv]; ring, mul_zero]
      rw [hz, mul_zero, zero_add]; exact hle
  refine ⟨hDecomp, ?_, ?_⟩
  · intro n D proj hsurj hind w hw
    refine hIndep_lift D c4Digraph proj hsurj hind (fun W hW s hs => ⟨c4_pePhi_exists W hW hs, ?_⟩) w hw
    let ρ : Fin 4 ≃ Fin 4 :=
      { toFun := fun i => ⟨3 - i.val, by omega⟩, invFun := fun i => ⟨3 - i.val, by omega⟩,
        left_inv := fun i => by fin_cases i <;> decide, right_inv := fun i => by fin_cases i <;> decide }
    have hρ : ∀ u v : Fin 4, (revOriented c4Digraph).adj u v = c4Digraph.adj (ρ u) (ρ v) := fun u v => by
      fin_cases u <;> fin_cases v <;> decide
    obtain ⟨γ, hγ, hle⟩ := c4_pePhi_exists (fun a => W (ρ.symm a)) (fun a => hW _) hs
    exact ⟨fun u => γ (ρ u), fun u => hγ (ρ u), by rw [pePhi_iso c4Digraph (revOriented c4Digraph) ρ hρ W s γ]; exact hle⟩
  · intro n D proj hsurj hind w hw
    refine hIndep_lift D c5Digraph proj hsurj hind (fun W hW s hs => ⟨c5_pePhi_exists W hW hs, ?_⟩) w hw
    let ρ : Fin 5 ≃ Fin 5 :=
      { toFun := fun i => ⟨4 - i.val, by omega⟩, invFun := fun i => ⟨4 - i.val, by omega⟩,
        left_inv := fun i => by fin_cases i <;> decide, right_inv := fun i => by fin_cases i <;> decide }
    have hρ : ∀ u v : Fin 5, (revOriented c5Digraph).adj u v = c5Digraph.adj (ρ u) (ρ v) := fun u v => by
      fin_cases u <;> fin_cases v <;> decide
    obtain ⟨γ, hγ, hle⟩ := c5_pePhi_exists (fun a => W (ρ.symm a)) (fun a => hW _) hs
    exact ⟨fun u => γ (ρ u), fun u => hγ (ρ u), by rw [pePhi_iso c5Digraph (revOriented c5Digraph) ρ hρ W s γ]; exact hle⟩

/-- The `W50`-maximal 3-orbit staircase family `D21(m, h) = stair(3; 1, 2; m, h)` on `3 * h` vertices
    (`m ≥ 1, h ≥ 3 * m + 1`), encoding vertex `(z, i) ∈ Fin h × Fin 3` as `3 * z + i`. -/
def d21Digraph (m h : ℕ) (hm : 1 ≤ m) (hh : 3 * m + 1 ≤ h) : OrientedDigraph (3 * h) where
  adj u v :=
    let zu := u.val / 3; let iu := u.val % 3
    let zv := v.val / 3; let iv := v.val % 3
    let dz := (zv + h - zu) % h
    decide ((zu = zv ∧ iv = iu + 1) ∨ (1 ≤ dz ∧ dz ≤ m ∧ iv < iu + 2))
  irrefl u := by
    simp only [decide_eq_false_iff_not, not_or, not_and]
    refine ⟨fun _ => by omega, fun h1 _ _ => ?_⟩
    have hmod : (u.val / 3 + h - u.val / 3) % h = 0 := by
      rw [show u.val / 3 + h - u.val / 3 = h by omega, Nat.mod_self]
    omega
  antisymm u v huv := by
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_or, not_and] at huv ⊢
    have hu : u.val / 3 < h := by have := u.isLt; omega
    have hv : v.val / 3 < h := by have := v.isLt; omega
    have hsum : (v.val / 3 + h - u.val / 3) % h + (u.val / 3 + h - v.val / 3) % h = if u.val / 3 = v.val / 3 then 0 else h := by
      split_ifs with heq
      · rw [heq, show v.val / 3 + h - v.val / 3 = h by omega, Nat.mod_self]
      · by_cases hlt : u.val / 3 < v.val / 3
        · have h1 : (v.val / 3 + h - u.val / 3) % h = v.val / 3 - u.val / 3 := by
            rw [show v.val / 3 + h - u.val / 3 = (v.val / 3 - u.val / 3) + h by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (u.val / 3 + h - v.val / 3) % h = u.val / 3 + h - v.val / 3 :=
            Nat.mod_eq_of_lt (by omega)
          rw [h1, h2]; omega
        · have h1 : (v.val / 3 + h - u.val / 3) % h = v.val / 3 + h - u.val / 3 :=
            Nat.mod_eq_of_lt (by omega)
          have h2 : (u.val / 3 + h - v.val / 3) % h = u.val / 3 - v.val / 3 := by
            rw [show u.val / 3 + h - v.val / 3 = (u.val / 3 - v.val / 3) + h by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2]; omega
    rcases huv with ⟨heq, hinc⟩ | ⟨h1, h2, _⟩
    · refine ⟨fun _ => by omega, fun h1' _ _ => ?_⟩
      rw [heq, show v.val / 3 + h - v.val / 3 = h by omega, Nat.mod_self] at h1'; omega
    · have hne : u.val / 3 ≠ v.val / 3 := fun heq => by
        rw [heq, show v.val / 3 + h - v.val / 3 = h by omega, Nat.mod_self] at h1; omega
      have hne' : v.val / 3 ≠ u.val / 3 := hne.symm
      rw [ite_eq_right hne] at hsum
      exact ⟨fun h => absurd h hne', fun _ h2' _ => by omega⟩

/-- **Theorem `V77-2C` (Exact `QFree(3)` & Closed-Form 3-Orbit `M(c)` Dual for ALL `D21(m, h)`):**
    For EVERY `m ≥ 1` and `h ≥ 3 * m + 1`:
    1. `d21Digraph m h hm hh` is unconditionally `QFree(3)`;
    2. For EVERY `c ∈ [1/2, 3/2]`, the explicit nonnegative 3-orbit probability vector
       `y_orb(c) ∝ (2c - 1, (2c - 1) m, 2c + 1)` replicated across all `h` blocks satisfies
       `((d21Digraph m h hm hh).eLambdaMat c)ᵀ y ≤ 0` everywhere (closing BOTH `Live Gate 8`
       `M_avg^(3)` at `c = 3/2` AND `CH(4)` `M(1)` at `c = 1`)! -/
theorem d21_mC_closedForm_threeOrbit_dual (m h : ℕ) (hm : 1 ≤ m) (hh : 3 * m + 1 ≤ h) :
    ¬(d21Digraph m h hm hh).hasDirectedCycleLe 3 ∧
    ∀ c : ℝ, 1 / 2 ≤ c → c ≤ 3 / 2 →
      ∃ y : Fin (3 * h) → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
        ∀ j : Fin (3 * h), ((d21Digraph m h hm hh).eLambdaMat c).transpose.mulVec y j ≤ 0 := by
  let D := d21Digraph m h hm hh
  have hQ3 : ¬D.hasDirectedCycleLe 3 := by
    rintro ⟨t, ht1, ht2, v, hw⟩
    -- Along every arc `a → b`, `dz(a, b) ≤ m` and `dz = 0 ⇒ a % 3 < b % 3`!
    have harc_step : ∀ a b : Fin (3 * h), D.adj a b = true →
        ((b.val / 3 + h - a.val / 3) % h ≤ m) ∧
        ((b.val / 3 + h - a.val / 3) % h = 0 → a.val / 3 = b.val / 3 ∧ a.val % 3 < b.val % 3) := fun a b hab => by
      simp only [D, d21Digraph, decide_eq_true_eq] at hab
      rcases hab with ⟨heq, hinc⟩ | ⟨h1, h2, _⟩
      · have hz0 : (b.val / 3 + h - a.val / 3) % h = 0 := by
          rw [heq, show b.val / 3 + h - b.val / 3 = h by omega, Nat.mod_self]
        exact ⟨by omega, fun _ => ⟨heq, by omega⟩⟩
      · exact ⟨h2, fun h0 => by omega⟩
    have hwalk_sum : ∀ (r : ℕ) (a b : Fin (3 * h)), D.hasWalk r a b →
        ∃ S : ℕ, S ≤ r * m ∧ (a.val / 3 + S) % h = b.val / 3 ∧ (S = 0 → r = 0 ∨ a.val % 3 < b.val % 3) := by
      intro r; induction r with
      | zero =>
          intro a b h; change a = b at h; subst h
          exact ⟨0, by omega, by rw [Nat.add_zero, Nat.mod_eq_of_lt (by have := a.isLt; omega)], fun _ => Or.inl rfl⟩
      | succ r ih =>
          intro a b ⟨z, haz, hzb⟩
          obtain ⟨S', hS'le, hS'mod, hS'0⟩ := ih z b hzb
          obtain ⟨hdz_le, hdz0⟩ := harc_step a z haz
          let dz := (z.val / 3 + h - a.val / 3) % h
          have haz_mod : (a.val / 3 + dz) % h = z.val / 3 := by
            have ha := a.isLt; have hz := z.isLt
            dsimp only [dz]
            rw [Nat.add_mod_mod, show a.val / 3 + (z.val / 3 + h - a.val / 3) = z.val / 3 + h by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hdz_le' : dz ≤ m := hdz_le
          refine ⟨dz + S', by nlinarith, ?_, fun h0 => Or.inr ?_⟩
          · rw [← add_assoc, Nat.add_mod, haz_mod, Nat.add_mod_mod, hS'mod]
          · have hdz_zero : dz = 0 := by omega
            have hS'_zero : S' = 0 := by omega
            have h1 := (hdz0 hdz_zero).2
            rcases hS'0 hS'_zero with hr0 | h2
            · subst hr0; change z = b at hzb; subst hzb; exact h1
            · omega
    obtain ⟨S, hSle, hSmod, hS0⟩ := hwalk_sum t v v hw
    have hS_lt : S < h := by nlinarith
    have hv_lt : v.val / 3 < h := by have := v.isLt; omega
    have hS_zero : S = 0 := by
      by_cases hlt : v.val / 3 + S < h
      · rw [Nat.mod_eq_of_lt hlt] at hSmod; omega
      · have h2 : (v.val / 3 + S) % h = v.val / 3 + S - h := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2] at hSmod; omega
    rcases hS0 hS_zero with ht0 | hlt
    · omega
    · omega
  refine ⟨hQ3, fun c hc1 hc2 => ?_⟩
  -- Compute exact `D.cumBall 2 u v` characterization in terms of `dz := (zv + h - zu) % h` and `(iu, iv)`!
  have hcb_iff : ∀ u v : Fin (3 * h), D.cumBall 2 u v = true ↔
      let dz := (v.val / 3 + h - u.val / 3) % h
      (dz = 0 ∧ u.val % 3 < v.val % 3) ∨ (1 ≤ dz ∧ dz ≤ 2 * m) := fun u v => by
    have hu_lt : u.val / 3 < h := by have := u.isLt; omega
    have hv_lt : v.val / 3 < h := by have := v.isLt; omega
    rw [D.cumBall_eq_true_iff]
    constructor
    · rintro ⟨t, ht1, ht2, hw⟩
      have : t = 1 ∨ t = 2 := by omega
      rcases this with rfl | rfl
      · obtain ⟨z, h1, h2⟩ := hw; change z = v at h2; subst z
        simp only [D, d21Digraph, decide_eq_true_eq] at h1
        rcases h1 with ⟨heq, hinc⟩ | ⟨h1', h2', _⟩
        · left; rw [heq, show v.val / 3 + h - v.val / 3 = h by omega, Nat.mod_self]; exact ⟨rfl, by omega⟩
        · right; omega
      · obtain ⟨k, h1, y, h2, h3⟩ := hw; change y = v at h3; subst y
        simp only [D, d21Digraph, decide_eq_true_eq] at h1 h2
        let d1 := (k.val / 3 + h - u.val / 3) % h
        let d2 := (v.val / 3 + h - k.val / 3) % h
        have hd1_le : d1 ≤ m := by
          rcases h1 with ⟨heq, _⟩ | ⟨_, hle, _⟩
          · dsimp only [d1]; rw [heq, show k.val / 3 + h - k.val / 3 = h by omega, Nat.mod_self]; omega
          · exact hle
        have hd2_le : d2 ≤ m := by
          rcases h2 with ⟨heq, _⟩ | ⟨_, hle, _⟩
          · dsimp only [d2]; rw [heq, show v.val / 3 + h - v.val / 3 = h by omega, Nat.mod_self]; omega
          · exact hle
        have hsum_mod : (v.val / 3 + h - u.val / 3) % h = d1 + d2 := by
          have hk_lt : k.val / 3 < h := by have := k.isLt; omega
          have hadd1 : (u.val / 3 + d1) % h = k.val / 3 := by
            dsimp only [d1]; rw [Nat.add_mod_mod, show u.val / 3 + (k.val / 3 + h - u.val / 3) = k.val / 3 + h by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hk_lt]
          have hadd2 : (k.val / 3 + d2) % h = v.val / 3 := by
            dsimp only [d2]; rw [Nat.add_mod_mod, show k.val / 3 + (v.val / 3 + h - k.val / 3) = v.val / 3 + h by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
          have htot : (u.val / 3 + (d1 + d2)) % h = v.val / 3 := by
            rw [← add_assoc, Nat.add_mod, hadd1, Nat.add_mod_mod, hadd2]
          have hsub : (v.val / 3 + h - u.val / 3) % h = ((u.val / 3 + (d1 + d2)) % h + h - u.val / 3) % h := by rw [htot]
          by_cases hlt : u.val / 3 + (d1 + d2) < h
          · rw [Nat.mod_eq_of_lt hlt] at htot
            rw [← htot, show u.val / 3 + (d1 + d2) + h - u.val / 3 = (d1 + d2) + h by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hv_eq : v.val / 3 = u.val / 3 + (d1 + d2) - h := by
              rw [show u.val / 3 + (d1 + d2) = (u.val / 3 + (d1 + d2) - h) + h by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at htot
              exact htot.symm
            rw [hv_eq, show u.val / 3 + (d1 + d2) - h + h - u.val / 3 = d1 + d2 by omega,
              Nat.mod_eq_of_lt (by omega)]
        rw [hsum_mod]
        by_cases h0 : d1 + d2 = 0
        · left; refine ⟨h0, ?_⟩
          have hd10 : d1 = 0 := by omega
          have hd20 : d2 = 0 := by omega
          rcases h1 with ⟨_, hinc1⟩ | ⟨ha, _, _⟩
          · rcases h2 with ⟨_, hinc2⟩ | ⟨hb, _, _⟩
            · omega
            · omega
          · omega
        · right; omega
    · rintro (⟨hdz0, hinc⟩ | ⟨hdz1, hdz2⟩)
      · have heq : u.val / 3 = v.val / 3 := by
          by_contra hne
          by_cases hlt : u.val / 3 < v.val / 3
          · rw [show v.val / 3 + h - u.val / 3 = (v.val / 3 - u.val / 3) + h by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hdz0; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hdz0; omega
        by_cases h1 : v.val % 3 = u.val % 3 + 1
        · exact ⟨1, le_rfl, by omega, v, by simp only [D, d21Digraph, decide_eq_true_eq]; exact Or.inl ⟨heq, h1⟩, rfl⟩
        · have hu0 : u.val % 3 = 0 := by omega
          have hv2 : v.val % 3 = 2 := by omega
          let mid : Fin (3 * h) := ⟨3 * (u.val / 3) + 1, by omega⟩
          have hmid_div : mid.val / 3 = u.val / 3 := by dsimp only [mid]; omega
          have hmid_mod : mid.val % 3 = 1 := by dsimp only [mid]; omega
          exact ⟨2, by omega, le_rfl, mid,
            by simp only [D, d21Digraph, decide_eq_true_eq]; exact Or.inl ⟨hmid_div.symm, by omega⟩,
            v, by simp only [D, d21Digraph, decide_eq_true_eq]; exact Or.inl ⟨by rw [hmid_div, heq], by omega⟩, rfl⟩
      · -- `1 ≤ dz ≤ 2 * m`: pick 2-step path via `(zu + s1) % h` and orbit `1` (or `0` when `s1 = 0` & `iu = 0`)!
        set dz := (v.val / 3 + h - u.val / 3) % h
        by_cases hle_m : dz ≤ m
        · -- `1 ≤ dz ≤ m`: if `v % 3 < u % 3 + 2`, direct arc! Otherwise `u % 3 = 0, v % 3 = 2`, use `(zu, 0) → (zu, 1) → (zv, 2)`!
          by_cases hcr : v.val % 3 < u.val % 3 + 2
          · exact ⟨1, le_rfl, by omega, v, by simp only [D, d21Digraph, decide_eq_true_eq]; exact Or.inr ⟨hdz1, hle_m, hcr⟩, rfl⟩
          · have hu0 : u.val % 3 = 0 := by omega
            let mid : Fin (3 * h) := ⟨3 * (u.val / 3) + 1, by omega⟩
            have hmid_div : mid.val / 3 = u.val / 3 := by dsimp only [mid]; omega
            have hmid_mod : mid.val % 3 = 1 := by dsimp only [mid]; omega
            exact ⟨2, by omega, le_rfl, mid,
              by simp only [D, d21Digraph, decide_eq_true_eq]; exact Or.inl ⟨hmid_div.symm, by omega⟩,
              v, by simp only [D, d21Digraph, decide_eq_true_eq]; rw [hmid_div, hmid_mod]; exact Or.inr ⟨hdz1, hle_m, by omega⟩, rfl⟩
        · -- `m + 1 ≤ dz ≤ 2 * m`: split `dz = m + (dz - m)` with `1 ≤ dz - m ≤ m`, midpoint at orbit `1`!
          let s1 := m
          let s2 := dz - m
          let zk := (u.val / 3 + s1) % h
          let mid : Fin (3 * h) := ⟨3 * zk + 1, by have : zk < h := Nat.mod_lt _ (by omega); omega⟩
          have hmid_div : mid.val / 3 = zk := by dsimp only [mid]; omega
          have hmid_mod : mid.val % 3 = 1 := by dsimp only [mid]; omega
          have hd1_eq : (zk + h - u.val / 3) % h = s1 := by
            dsimp only [zk, s1]
            by_cases hlt : u.val / 3 + m < h
            · rw [Nat.mod_eq_of_lt hlt, show u.val / 3 + m + h - u.val / 3 = m + h by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hm1 : (u.val / 3 + m) % h = u.val / 3 + m - h := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hm1, show u.val / 3 + m - h + h - u.val / 3 = m by omega, Nat.mod_eq_of_lt (by omega)]
          have hd2_eq : (v.val / 3 + h - zk) % h = s2 := by
            have hv_from_dz : (u.val / 3 + dz) % h = v.val / 3 := by
              dsimp only [dz]; rw [Nat.add_mod_mod, show u.val / 3 + (v.val / 3 + h - u.val / 3) = v.val / 3 + h by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
            have hzk_s2 : (zk + s2) % h = v.val / 3 := by
              dsimp only [zk, s1, s2]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, show m + (dz - m) = dz by omega, hv_from_dz]
            have hzk_lt : zk < h := Nat.mod_lt _ (by omega)
            by_cases hlt : zk + s2 < h
            · rw [Nat.mod_eq_of_lt hlt] at hzk_s2
              rw [← hzk_s2, show zk + s2 + h - zk = s2 + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hv_eq : v.val / 3 = zk + s2 - h := by
                rw [show zk + s2 = (zk + s2 - h) + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hzk_s2
                exact hzk_s2.symm
              rw [hv_eq, show zk + s2 - h + h - zk = s2 by omega, Nat.mod_eq_of_lt (by omega)]
          exact ⟨2, by omega, le_rfl, mid,
            by simp only [D, d21Digraph, decide_eq_true_eq]; rw [hmid_div, hmid_mod, hd1_eq]; exact Or.inr ⟨by omega, le_rfl, by omega⟩,
            v, by simp only [D, d21Digraph, decide_eq_true_eq]; rw [hmid_div, hmid_mod, hd2_eq]; exact Or.inr ⟨by omega, by omega, by omega⟩, rfl⟩
  -- Define the explicit 3-orbit probability vector `y`!
  let y0 : Fin 3 → ℝ := ![2 * c - 1, (2 * c - 1) * (m : ℝ), 2 * c + 1]
  let Z : ℝ := (h : ℝ) * ((2 * c - 1) * ((m : ℝ) + 1) + (2 * c + 1))
  have hZ_pos : 0 < Z := by
    have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : 0 ≤ (2 * c - 1) * ((m : ℝ) + 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 < (2 * c - 1) * ((m : ℝ) + 1) + (2 * c + 1) := by linarith
    exact mul_pos hhR h2
  let y : Fin (3 * h) → ℝ := fun i => y0 ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩ / Z
  have hy0_nn : ∀ o : Fin 3, 0 ≤ y0 o := fun o => by
    fin_cases o
    · change 0 ≤ 2 * c - 1; linarith
    · change 0 ≤ (2 * c - 1) * (m : ℝ); nlinarith [Nat.cast_nonneg (α := ℝ) m]
    · change 0 ≤ 2 * c + 1; linarith
  have hy_nn : ∀ i, 0 ≤ y i := fun i => div_nonneg (hy0_nn _) hZ_pos.le
  -- Factor `∑ i : Fin (3 * h), f i = ∑ z : Fin h, ∑ o : Fin 3, f ⟨3 * z + o, _⟩`!
  let pack : Fin h × Fin 3 ≃ Fin (3 * h) :=
    { toFun := fun p => ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun i => (⟨i.val / 3, by have := i.isLt; omega⟩, ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨z, o⟩ => Prod.ext (Fin.ext (by have := o.isLt; dsimp; omega)) (Fin.ext (by have := o.isLt; dsimp; omega))
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  have hy_sum : ∑ i : Fin (3 * h), y i = 1 := by
    rw [← Equiv.sum_comp pack, Fintype.sum_prod_type]
    have hblk : ∀ z : Fin h, ∑ o : Fin 3, y (pack (z, o)) = ((2 * c - 1) * ((m : ℝ) + 1) + (2 * c + 1)) / Z := fun z => by
      have hmod : ∀ o : Fin 3, (pack (z, o)).val % 3 = o.val := fun o => by have := o.isLt; dsimp [pack]; omega
      simp only [y, Fin.sum_univ_three, hmod, Fin.eta, y0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    simp_rw [hblk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_assoc']; exact div_self hZ_pos.ne'
  -- Helper counting blocks `z : Fin h` with `(zv + h - z) % h ∈ [1, k]` (equals `k` whenever `k < h`)!
  have hcnt_bwd : ∀ (zv : Fin h) (k : ℕ), k < h →
      (∑ z : Fin h, if 1 ≤ (zv.val + h - z.val) % h ∧ (zv.val + h - z.val) % h ≤ k then (1 : ℝ) else 0) = (k : ℝ) := by
    intro zv k hkh
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hcard : (Finset.univ.filter fun z : Fin h => 1 ≤ (zv.val + h - z.val) % h ∧ (zv.val + h - z.val) % h ≤ k).card =
        (Finset.Icc 1 k).card := by
      refine Finset.card_bij (fun z _ => (zv.val + h - z.val) % h)
        (fun z hz => Finset.mem_Icc.mpr (Finset.mem_filter.mp hz).2)
        (fun z1 _ z2 _ heq => ?_)
        (fun r hr => ?_)
      · have hz1 := z1.isLt; have hz2 := z2.isLt; have hzv := zv.isLt
        have h1 : (z1.val + (zv.val + h - z1.val) % h) % h = zv.val := by
          rw [Nat.add_mod_mod, show z1.val + (zv.val + h - z1.val) = zv.val + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hzv]
        have h2 : (z2.val + (zv.val + h - z2.val) % h) % h = zv.val := by
          rw [Nat.add_mod_mod, show z2.val + (zv.val + h - z2.val) = zv.val + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hzv]
        rw [heq] at h1
        set d := (zv.val + h - z2.val) % h
        have hd : d < h := Nat.mod_lt _ (by omega)
        have hsum_eq : (z1.val + d) % h = (z2.val + d) % h := h1.trans h2.symm
        apply Fin.ext
        by_cases c1 : z1.val + d < h <;> by_cases c2 : z2.val + d < h
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hsum_eq; omega
        · rw [Nat.mod_eq_of_lt c1, show z2.val + d = (z2.val + d - h) + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsum_eq; omega
        · rw [Nat.mod_eq_of_lt c2, show z1.val + d = (z1.val + d - h) + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsum_eq; omega
        · rw [show z1.val + d = (z1.val + d - h) + h by omega, show z2.val + d = (z2.val + d - h) + h by omega,
            Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsum_eq; omega
      · obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
        let z0 : Fin h := ⟨(zv.val + h - r) % h, Nat.mod_lt _ (by omega)⟩
        have hzv := zv.isLt
        have hdz : (zv.val + h - z0.val) % h = r := by
          dsimp only [z0]
          by_cases hle : r ≤ zv.val
          · have hm1 : (zv.val + h - r) % h = zv.val - r := by
              rw [show zv.val + h - r = (zv.val - r) + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm1, show zv.val + h - (zv.val - r) = r + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hm1 : (zv.val + h - r) % h = zv.val + h - r := Nat.mod_eq_of_lt (by omega)
            rw [hm1, show zv.val + h - (zv.val + h - r) = r by omega, Nat.mod_eq_of_lt (by omega)]
        exact ⟨z0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hdz⟩
    rw [hcard, Nat.card_Icc]; omega
  have hcnt_fwd : ∀ (zv : Fin h) (k : ℕ), k < h →
      (∑ z : Fin h, if 1 ≤ (z.val + h - zv.val) % h ∧ (z.val + h - zv.val) % h ≤ k then (1 : ℝ) else 0) = (k : ℝ) := by
    intro zv k hkh
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hcard : (Finset.univ.filter fun z : Fin h => 1 ≤ (z.val + h - zv.val) % h ∧ (z.val + h - zv.val) % h ≤ k).card =
        (Finset.Icc 1 k).card := by
      refine Finset.card_bij (fun z _ => (z.val + h - zv.val) % h)
        (fun z hz => Finset.mem_Icc.mpr (Finset.mem_filter.mp hz).2)
        (fun z1 _ z2 _ heq => ?_)
        (fun r hr => ?_)
      · have hz1 := z1.isLt; have hz2 := z2.isLt; have hzv := zv.isLt
        have h1 : (zv.val + (z1.val + h - zv.val) % h) % h = z1.val := by
          rw [Nat.add_mod_mod, show zv.val + (z1.val + h - zv.val) = z1.val + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz1]
        have h2 : (zv.val + (z2.val + h - zv.val) % h) % h = z2.val := by
          rw [Nat.add_mod_mod, show zv.val + (z2.val + h - zv.val) = z2.val + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz2]
        rw [heq] at h1; exact Fin.ext (h1.symm.trans h2)
      · obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
        let z0 : Fin h := ⟨(zv.val + r) % h, Nat.mod_lt _ (by omega)⟩
        have hzv := zv.isLt
        have hdz : (z0.val + h - zv.val) % h = r := by
          dsimp only [z0]
          by_cases hlt : zv.val + r < h
          · rw [Nat.mod_eq_of_lt hlt, show zv.val + r + h - zv.val = r + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hm1 : (zv.val + r) % h = zv.val + r - h := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hm1, show zv.val + r - h + h - zv.val = r by omega, Nat.mod_eq_of_lt (by omega)]
        exact ⟨z0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hdz⟩
    rw [hcard, Nat.card_Icc]; omega
  refine ⟨y, hy_nn, hy_sum, fun j => ?_⟩
  let zj : Fin h := ⟨j.val / 3, by have := j.isLt; omega⟩
  let oj : Fin 3 := ⟨j.val % 3, Nat.mod_lt _ (by omega)⟩
  have hj_eq : pack (zj, oj) = j := Fin.ext (by dsimp [pack, zj, oj]; omega)
  have hrow_sum : ((D.eLambdaMat c).transpose.mulVec y) j =
      (∑ o : Fin 3, (y0 o / Z) * ∑ z : Fin h, D.eLambdaMat c (pack (z, o)) (pack (zj, oj))) := by
    rw [← hj_eq]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Equiv.sum_comp pack, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
    have hmo : (pack (z, o)).val % 3 = o.val := by have := o.isLt; dsimp [pack]; omega
    simp only [y, hmo, Fin.eta]; ring
  -- Evaluate the block-summed `3 × 3` orbit matrix `M_orb(c)[o, oj] = ∑ z : Fin h, D.eLambdaMat c (z, o) (zj, oj)`!
  have horb_mat : ∀ o oj' : Fin 3,
      (∑ z : Fin h, D.eLambdaMat c (pack (z, o)) (pack (zj, oj'))) =
        (c + 1) * ((if oj'.val = o.val + 1 then (1 : ℝ) else 0) + (if oj'.val < o.val + 2 then (m : ℝ) else 0)) -
        (c - 1) * ((if o.val = oj'.val + 1 then (1 : ℝ) else 0) + (if o.val < oj'.val + 2 then (m : ℝ) else 0)) -
        (1 / 2) * ((if o.val < oj'.val then (1 : ℝ) else 0) + (2 * m : ℝ)) -
        (1 / 2) * ((if oj'.val < o.val then (1 : ℝ) else 0) + (2 * m : ℝ)) := fun o oj' => by
    have hpt : ∀ z : Fin h, D.eLambdaMat c (pack (z, o)) (pack (zj, oj')) =
        (c + 1) * (if D.adj (pack (z, o)) (pack (zj, oj')) = true then (1 : ℝ) else 0) -
        (c - 1) * (if D.adj (pack (zj, oj')) (pack (z, o)) = true then (1 : ℝ) else 0) -
        (1 / 2) * (if D.cumBall 2 (pack (z, o)) (pack (zj, oj')) = true then (1 : ℝ) else 0) -
        (1 / 2) * (if D.cumBall 2 (pack (zj, oj')) (pack (z, o)) = true then (1 : ℝ) else 0) := fun z => by
      simp only [OrientedDigraph.eLambdaMat, OrientedDigraph.symCoreMat, OrientedDigraph.adjMat,
        OrientedDigraph.twoBallMat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiv : ∀ (z : Fin h) (o' : Fin 3), (pack (z, o')).val / 3 = z.val := fun z o' => by have := o'.isLt; dsimp [pack]; omega
    have hmod : ∀ (z : Fin h) (o' : Fin 3), (pack (z, o')).val % 3 = o'.val := fun z o' => by have := o'.isLt; dsimp [pack]; omega
    have hA1 : (∑ z : Fin h, if D.adj (pack (z, o)) (pack (zj, oj')) = true then (1 : ℝ) else 0) =
        (if oj'.val = o.val + 1 then (1 : ℝ) else 0) + (if oj'.val < o.val + 2 then (m : ℝ) else 0) := by
      have hsp : ∀ z : Fin h, (if D.adj (pack (z, o)) (pack (zj, oj')) = true then (1 : ℝ) else 0) =
          (if z = zj ∧ oj'.val = o.val + 1 then (1 : ℝ) else 0) +
          (if 1 ≤ (zj.val + h - z.val) % h ∧ (zj.val + h - z.val) % h ≤ m ∧ oj'.val < o.val + 2 then (1 : ℝ) else 0) := fun z => by
        simp only [D, d21Digraph, decide_eq_true_eq, hdiv, hmod]
        by_cases heq : z = zj
        · subst heq; have h0 : (zj.val + h - zj.val) % h = 0 := by rw [show zj.val + h - zj.val = h by omega, Nat.mod_self]
          rw [h0]; by_cases h1 : oj'.val = o.val + 1 <;> simp [h1]
        · have hne : z.val ≠ zj.val := fun h => heq (Fin.ext h)
          by_cases h2 : 1 ≤ (zj.val + h - z.val) % h ∧ (zj.val + h - z.val) % h ≤ m ∧ oj'.val < o.val + 2 <;>
            simp [heq, hne, h2]
      simp_rw [hsp, Finset.sum_add_distrib]
      have hs1 : (∑ z : Fin h, if z = zj ∧ oj'.val = o.val + 1 then (1 : ℝ) else 0) =
          if oj'.val = o.val + 1 then (1 : ℝ) else 0 := by
        by_cases h1 : oj'.val = o.val + 1 <;> simp [h1]
      have hs2 : (∑ z : Fin h, if 1 ≤ (zj.val + h - z.val) % h ∧ (zj.val + h - z.val) % h ≤ m ∧ oj'.val < o.val + 2 then (1 : ℝ) else 0) =
          if oj'.val < o.val + 2 then (m : ℝ) else 0 := by
        by_cases h2 : oj'.val < o.val + 2
        · simp only [h2, and_true, ↓reduceIte]; exact hcnt_bwd zj m (by omega)
        · simp [h2]
      rw [hs1, hs2]
    have hA2 : (∑ z : Fin h, if D.adj (pack (zj, oj')) (pack (z, o)) = true then (1 : ℝ) else 0) =
        (if o.val = oj'.val + 1 then (1 : ℝ) else 0) + (if o.val < oj'.val + 2 then (m : ℝ) else 0) := by
      have hsp : ∀ z : Fin h, (if D.adj (pack (zj, oj')) (pack (z, o)) = true then (1 : ℝ) else 0) =
          (if z = zj ∧ o.val = oj'.val + 1 then (1 : ℝ) else 0) +
          (if 1 ≤ (z.val + h - zj.val) % h ∧ (z.val + h - zj.val) % h ≤ m ∧ o.val < oj'.val + 2 then (1 : ℝ) else 0) := fun z => by
        simp only [D, d21Digraph, decide_eq_true_eq, hdiv, hmod]
        by_cases heq : z = zj
        · subst heq; have h0 : (zj.val + h - zj.val) % h = 0 := by rw [show zj.val + h - zj.val = h by omega, Nat.mod_self]
          rw [h0]; by_cases h1 : o.val = oj'.val + 1 <;> simp [h1]
        · have hne : zj.val ≠ z.val := fun h => heq (Fin.ext h.symm)
          by_cases h2 : 1 ≤ (z.val + h - zj.val) % h ∧ (z.val + h - zj.val) % h ≤ m ∧ o.val < oj'.val + 2 <;>
            simp [heq, hne, h2]
      simp_rw [hsp, Finset.sum_add_distrib]
      have hs1 : (∑ z : Fin h, if z = zj ∧ o.val = oj'.val + 1 then (1 : ℝ) else 0) =
          if o.val = oj'.val + 1 then (1 : ℝ) else 0 := by
        by_cases h1 : o.val = oj'.val + 1 <;> simp [h1]
      have hs2 : (∑ z : Fin h, if 1 ≤ (z.val + h - zj.val) % h ∧ (z.val + h - zj.val) % h ≤ m ∧ o.val < oj'.val + 2 then (1 : ℝ) else 0) =
          if o.val < oj'.val + 2 then (m : ℝ) else 0 := by
        by_cases h2 : o.val < oj'.val + 2
        · simp only [h2, and_true, ↓reduceIte]; exact hcnt_fwd zj m (by omega)
        · simp [h2]
      rw [hs1, hs2]
    have hH1 : (∑ z : Fin h, if D.cumBall 2 (pack (z, o)) (pack (zj, oj')) = true then (1 : ℝ) else 0) =
        (if o.val < oj'.val then (1 : ℝ) else 0) + (2 * m : ℝ) := by
      have hsp : ∀ z : Fin h, (if D.cumBall 2 (pack (z, o)) (pack (zj, oj')) = true then (1 : ℝ) else 0) =
          (if z = zj ∧ o.val < oj'.val then (1 : ℝ) else 0) +
          (if 1 ≤ (zj.val + h - z.val) % h ∧ (zj.val + h - z.val) % h ≤ 2 * m then (1 : ℝ) else 0) := fun z => by
        simp only [hcb_iff, hdiv, hmod]
        by_cases heq : z = zj
        · subst heq; have h0 : (zj.val + h - zj.val) % h = 0 := by rw [show zj.val + h - zj.val = h by omega, Nat.mod_self]
          rw [h0]; by_cases h1 : o.val < oj'.val <;> simp [h1]
        · have hdz_pos : (zj.val + h - z.val) % h ≠ 0 := by
            have hz := z.isLt; have hzj := zj.isLt; have hne : z.val ≠ zj.val := fun h => heq (Fin.ext h)
            by_cases hlt : z.val < zj.val
            · rw [show zj.val + h - z.val = (zj.val - z.val) + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          by_cases h2 : 1 ≤ (zj.val + h - z.val) % h ∧ (zj.val + h - z.val) % h ≤ 2 * m <;> simp [heq, hdz_pos, h2]
      simp_rw [hsp, Finset.sum_add_distrib]
      have hs1 : (∑ z : Fin h, if z = zj ∧ o.val < oj'.val then (1 : ℝ) else 0) =
          if o.val < oj'.val then (1 : ℝ) else 0 := by by_cases h1 : o.val < oj'.val <;> simp [h1]
      have hs2 := hcnt_bwd zj (2 * m) (by omega)
      rw [hs1, hs2]; push_cast; ring
    have hH2 : (∑ z : Fin h, if D.cumBall 2 (pack (zj, oj')) (pack (z, o)) = true then (1 : ℝ) else 0) =
        (if oj'.val < o.val then (1 : ℝ) else 0) + (2 * m : ℝ) := by
      have hsp : ∀ z : Fin h, (if D.cumBall 2 (pack (zj, oj')) (pack (z, o)) = true then (1 : ℝ) else 0) =
          (if z = zj ∧ oj'.val < o.val then (1 : ℝ) else 0) +
          (if 1 ≤ (z.val + h - zj.val) % h ∧ (z.val + h - zj.val) % h ≤ 2 * m then (1 : ℝ) else 0) := fun z => by
        simp only [hcb_iff, hdiv, hmod]
        by_cases heq : z = zj
        · subst heq; have h0 : (zj.val + h - zj.val) % h = 0 := by rw [show zj.val + h - zj.val = h by omega, Nat.mod_self]
          rw [h0]; by_cases h1 : oj'.val < o.val <;> simp [h1]
        · have hdz_pos : (z.val + h - zj.val) % h ≠ 0 := by
            have hz := z.isLt; have hzj := zj.isLt; have hne : z.val ≠ zj.val := fun h => heq (Fin.ext h)
            by_cases hlt : zj.val < z.val
            · rw [show z.val + h - zj.val = (z.val - zj.val) + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          by_cases h2 : 1 ≤ (z.val + h - zj.val) % h ∧ (z.val + h - zj.val) % h ≤ 2 * m <;> simp [heq, hdz_pos, h2]
      simp_rw [hsp, Finset.sum_add_distrib]
      have hs1 : (∑ z : Fin h, if z = zj ∧ oj'.val < o.val then (1 : ℝ) else 0) =
          if oj'.val < o.val then (1 : ℝ) else 0 := by by_cases h1 : oj'.val < o.val <;> simp [h1]
      have hs2 := hcnt_fwd zj (2 * m) (by omega)
      rw [hs1, hs2]; push_cast; ring
    rw [hA1, hA2, hH1, hH2]
  rw [hrow_sum]
  simp_rw [horb_mat, Fin.sum_univ_three]
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  rcases hfin3 oj with h0 | h1 | h2
  · rw [h0]
    conv_lhs =>
      simp only [y0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
    calc _ = ((m : ℝ) * (2 * c - 3) - (2 * c + 1)) / (2 * Z) := by ring
      _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  · rw [h1]
    conv_lhs =>
      simp only [y0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
    calc _ = (0 : ℝ) := by ring
      _ ≤ 0 := le_rfl
  · rw [h2]
    conv_lhs =>
      simp only [y0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
    calc _ = (-(2 * c - 1) * ((m : ℝ) + 1)) / (2 * Z) := by ring
      _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

/-! ==========================================================================
    Part 5 — Orbit-Neutral Generalized Pencil Invariance & Corrected
             `(SSG-EXACT-FIXED)` / Cyclic-Block `¬SSG(q)` / `δ^± ≥ 2`
             Exclusion (`V77` Thms 3A–3B)
    ========================================================================== -/

/-- **Theorem `V77-3A` (Orbit-Neutral Generalized Pencil Column-Scaling & `QFree(k)` Independent-Set Blowup Invariance):**
    1. **Positive-Weight Column-Scaling Invariance:** For EVERY `N, B ∈ ℝ^{n × n}`, `w > 0`, and `λ ∈ ℝ`,
       `∃ y ∈ Δ_n, ((N · diag(w) - λ B · diag(w)) y) ≥ 0  ↔  ∃ y ∈ Δ_n, ((N - λ B) y) ≥ 0`.
    2. **`QFree(k)` Independent-Set Blowup Invariance:** For EVERY `k ≥ 1`, `QFree(k)` host `H`, and
       surjective independent-set blowup `D` of `H`, the generalized `k`-ball pencil `(H_k - λ A)`
       has the EXACT same feasibility set on `D` and `H`! -/
theorem orbitNeutral_genPencil_scaling_and_indepBlowup_invariance :
    (∀ {n : ℕ} (N B : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ), (∀ i, 0 < w i) → ∀ lam : ℝ,
      (∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
        ∀ i, ((N * Matrix.diagonal w - lam • (B * Matrix.diagonal w)).mulVec y) i ≥ 0) ↔
      (∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
        ∀ i, ((N - lam • B).mulVec y) i ≥ 0)) ∧
    (∀ {n L k : ℕ}, 1 ≤ k → ∀ (D : OrientedDigraph n) (H : OrientedDigraph L) (proj : Fin n → Fin L),
      ¬H.hasDirectedCycleLe k → Function.Surjective proj →
      (∀ u v : Fin n, D.adj u v = true ↔ H.adj (proj u) (proj v) = true) →
      ∀ lam : ℝ,
        let HkD : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun u v => if D.cumBall k u v = true then 1 else 0
        let HkH : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun a b => if H.cumBall k a b = true then 1 else 0
        (∃ y : Fin n → ℝ, (∀ u, 0 ≤ y u) ∧ (∑ u, y u = 1) ∧ ∀ u, ((HkD - lam • D.adjMat).mulVec y) u ≥ 0) ↔
        (∃ Y : Fin L → ℝ, (∀ a, 0 ≤ Y a) ∧ (∑ a, Y a = 1) ∧ ∀ a, ((HkH - lam • H.adjMat).mulVec Y) a ≥ 0)) := by
  constructor
  · intro n N B w hw lam
    have hmul_diag : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (i : Fin n),
        ((M * Matrix.diagonal w).mulVec y) i = (M.mulVec (fun j => w j * y j)) i := fun M y i => by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal]; exact Finset.sum_congr rfl fun j _ => by ring
    constructor
    · rintro ⟨y, hynn, hysum, hfeas⟩
      set S : ℝ := ∑ j : Fin n, w j * y j
      have hS_pos : 0 < S := by
        have hex : ∃ j : Fin n, 0 < y j := by
          by_contra h0; push Not at h0
          have : ∑ j : Fin n, y j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (h0 j) (hynn j)
          linarith
        obtain ⟨j0, hj0⟩ := hex
        have h1 : 0 < w j0 * y j0 := mul_pos (hw j0) hj0
        have h2 : w j0 * y j0 ≤ S := Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (hynn j)) (Finset.mem_univ j0)
        linarith
      refine ⟨fun j => (w j * y j) / S, fun j => div_nonneg (mul_nonneg (hw j).le (hynn j)) hS_pos.le,
        by rw [← Finset.sum_div, div_self hS_pos.ne'], fun i => ?_⟩
      have hfi := hfeas i
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hmul_diag] at hfi ⊢
      have hlin : ∀ M : Matrix (Fin n) (Fin n) ℝ, (M.mulVec (fun j => w j * y j / S)) i =
          (M.mulVec (fun j => w j * y j)) i / S := fun M => by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hlin N, hlin B]
      have : (N.mulVec (fun j => w j * y j)) i / S - lam * ((B.mulVec (fun j => w j * y j)) i / S) =
          ((N.mulVec (fun j => w j * y j)) i - lam * (B.mulVec (fun j => w j * y j)) i) / S := by ring
      rw [this]; exact div_nonneg hfi hS_pos.le
    · rintro ⟨y, hynn, hysum, hfeas⟩
      set S : ℝ := ∑ j : Fin n, y j / w j
      have hS_pos : 0 < S := by
        have hex : ∃ j : Fin n, 0 < y j := by
          by_contra h0; push Not at h0
          have : ∑ j : Fin n, y j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (h0 j) (hynn j)
          linarith
        obtain ⟨j0, hj0⟩ := hex
        have h1 : 0 < y j0 / w j0 := div_pos hj0 (hw j0)
        have h2 : y j0 / w j0 ≤ S := Finset.single_le_sum (fun j _ => div_nonneg (hynn j) (hw j).le) (Finset.mem_univ j0)
        linarith
      refine ⟨fun j => (y j / w j) / S, fun j => div_nonneg (div_nonneg (hynn j) (hw j).le) hS_pos.le,
        by rw [← Finset.sum_div, div_self hS_pos.ne'], fun i => ?_⟩
      have hfi := hfeas i
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hmul_diag] at hfi ⊢
      have hvec : (fun j => w j * (y j / w j / S)) = fun j => y j / S := funext fun j => by
        field_simp [(hw j).ne', hS_pos.ne']
      rw [hvec]
      have hlin : ∀ M : Matrix (Fin n) (Fin n) ℝ, (M.mulVec (fun j => y j / S)) i =
          (M.mulVec y) i / S := fun M => by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hlin N, hlin B]
      have : (N.mulVec y) i / S - lam * ((B.mulVec y) i / S) = ((N.mulVec y) i - lam * (B.mulVec y) i) / S := by ring
      rw [this]; exact div_nonneg hfi hS_pos.le
  · intro n L k hk D H proj hQ hsurj hind lam HkD HkH
    have hwalk : ∀ t (u v : Fin n), 1 ≤ t → (D.hasWalk t u v ↔ H.hasWalk t (proj u) (proj v)) := fun t => by
      induction t with
      | zero => intro _ _ ht; omega
      | succ t ih =>
          intro u v _
          cases t with
          | zero =>
              constructor
              · rintro ⟨z, huz, hzv⟩; change z = v at hzv; subst z; exact ⟨proj v, (hind u v).mp huz, rfl⟩
              · rintro ⟨c, hac, hcb⟩; change c = proj v at hcb; subst c; exact ⟨v, (hind u v).mpr hac, rfl⟩
          | succ t' =>
              constructor
              · rintro ⟨z, huz, hzv⟩; exact ⟨proj z, (hind u z).mp huz, (ih z v (by omega)).mp hzv⟩
              · rintro ⟨c, hac, hcb⟩
                obtain ⟨z, rfl⟩ := hsurj c
                exact ⟨z, (hind u z).mpr hac, (ih z v (by omega)).mpr hcb⟩
    have hcb : ∀ u v : Fin n, D.cumBall k u v = true ↔ H.cumBall k (proj u) (proj v) = true := fun u v => by
      rw [D.cumBall_eq_true_iff, H.cumBall_eq_true_iff]
      exact ⟨fun ⟨t, ht1, ht2, hw⟩ => ⟨t, ht1, ht2, (hwalk t u v ht1).mp hw⟩,
             fun ⟨t, ht1, ht2, hw⟩ => ⟨t, ht1, ht2, (hwalk t u v ht1).mpr hw⟩⟩
    have _ := hQ
    have hrow_eq : ∀ (y : Fin n → ℝ) (u : Fin n),
        ((HkD - lam • D.adjMat).mulVec y) u =
        ((HkH - lam • H.adjMat).mulVec (fun b => ∑ v ∈ Finset.univ.filter (fun v => proj v = b), y v)) (proj u) := fun y u => by
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, HkD, HkH,
        OrientedDigraph.adjMat, Matrix.of_apply, smul_eq_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hpv : proj v = b := (Finset.mem_filter.mp hv).2
      have h1 := hcb u v; have h2 := hind u v
      rw [hpv] at h1 h2
      by_cases hc : H.cumBall k (proj u) b = true <;> by_cases ha : H.adj (proj u) b = true
      · simp only [hc, ha, h1.mpr hc, h2.mpr ha, ↓reduceIte]
      · have hna : ¬(D.adj u v = true) := fun h => ha (h2.mp h)
        simp only [hc, ha, h1.mpr hc, hna, ↓reduceIte]
      · have hnc : ¬(D.cumBall k u v = true) := fun h => hc (h1.mp h)
        simp only [hc, ha, hnc, h2.mpr ha, ↓reduceIte]
      · have hnc : ¬(D.cumBall k u v = true) := fun h => hc (h1.mp h)
        have hna : ¬(D.adj u v = true) := fun h => ha (h2.mp h)
        simp only [hc, ha, hnc, hna]
    constructor
    · rintro ⟨y, hynn, hysum, hfeas⟩
      let Y : Fin L → ℝ := fun b => ∑ v ∈ Finset.univ.filter (fun v => proj v = b), y v
      refine ⟨Y, fun b => Finset.sum_nonneg fun v _ => hynn v, ?_, fun a => ?_⟩
      · dsimp only [Y]; rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]; exact hysum
      · obtain ⟨u, rfl⟩ := hsurj a; rw [← hrow_eq y u]; exact hfeas u
    · rintro ⟨Y, hYnn, hYsum, hfeas⟩
      have hsz_pos : ∀ b : Fin L, (0 : ℝ) < ((Finset.univ.filter (fun v : Fin n => proj v = b)).card : ℝ) := fun b => by
        obtain ⟨v, hv⟩ := hsurj b
        exact_mod_cast Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      let y : Fin n → ℝ := fun v => Y (proj v) / ((Finset.univ.filter (fun w : Fin n => proj w = proj v)).card : ℝ)
      have hblk_sum : ∀ b : Fin L, (∑ v ∈ Finset.univ.filter (fun v => proj v = b), y v) = Y b := fun b => by
        have hpt : ∀ v ∈ Finset.univ.filter (fun v : Fin n => proj v = b),
            y v = Y b / ((Finset.univ.filter (fun w : Fin n => proj w = b)).card : ℝ) := fun v hv => by
          have hpv : proj v = b := (Finset.mem_filter.mp hv).2; dsimp only [y]; rw [hpv]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
        field_simp [(hsz_pos b).ne']
      refine ⟨y, fun v => div_nonneg (hYnn _) (hsz_pos _).le, ?_, fun u => ?_⟩
      · rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ => Finset.mem_univ _)]
        simp_rw [hblk_sum]; exact hYsum
      · rw [hrow_eq y u]
        have hfun : (fun b => ∑ v ∈ Finset.univ.filter (fun v => proj v = b), y v) = Y := funext hblk_sum
        rw [hfun]; exact hfeas (proj u)

/-- **Theorem `V77-3B` (Corrected `(SSG-EXACT-FIXED)` Identity & Out-Twin Closure Monotonicity):**
    1. **Exact `(SSG-EXACT-FIXED)` integer identity** (incorporating the `-|B|` audit correction!):
       `((k - 1) |U| + |C| - k |B| : ℤ) = |C \ B| + |B ∩ C| - |B| - (k - 1) |B \ U| + (k - 1) |U \ B|`.
    2. **Out-Twin Closure Monotonicity:** If `D.outNbrs u = D.outNbrs v`, `u ∈ U`, and `v ∉ U`,
       then `N^+(U ∪ {v}) = N^+(U)`, `C_k(U ∪ {v}) = C_k(U)`, and `M_k(U ∪ {v}) = M_k(U) + (k - 1)`! -/
theorem ssg_exact_shortcut_capture_fixed_and_twin_monotone {n : ℕ} (D : OrientedDigraph n) (k : ℕ) :
    (∀ U : Finset (Fin n),
      let B := D.kOutImage U
      let C := D.kOutShellUnion k U
      ((k : ℤ) - 1) * (U.card : ℤ) + (C.card : ℤ) - (k : ℤ) * (B.card : ℤ) =
        ((C \ B).card : ℤ) + ((B ∩ C).card : ℤ) - (B.card : ℤ) -
        ((k : ℤ) - 1) * ((B \ U).card : ℤ) + ((k : ℤ) - 1) * ((U \ B).card : ℤ)) ∧
    (∀ (U : Finset (Fin n)) (u v : Fin n),
      D.outNbrs u = D.outNbrs v → u ∈ U → v ∉ U →
      D.kOutImage (insert v U) = D.kOutImage U ∧
      D.kOutShellUnion k (insert v U) = D.kOutShellUnion k U ∧
      ((k : ℤ) - 1) * ((insert v U).card : ℤ) + ((D.kOutShellUnion k (insert v U)).card : ℤ) -
        (k : ℤ) * ((D.kOutImage (insert v U)).card : ℤ) =
      (((k : ℤ) - 1) * (U.card : ℤ) + ((D.kOutShellUnion k U).card : ℤ) -
        (k : ℤ) * ((D.kOutImage U).card : ℤ)) + ((k : ℤ) - 1)) := by
  constructor
  · intro U B C
    have hU : (U.card : ℤ) = ((U ∩ B).card : ℤ) + ((U \ B).card : ℤ) := by
      exact_mod_cast (Finset.card_inter_add_card_sdiff U B).symm
    have hB : (B.card : ℤ) = ((B ∩ U).card : ℤ) + ((B \ U).card : ℤ) := by
      exact_mod_cast (Finset.card_inter_add_card_sdiff B U).symm
    have hC : (C.card : ℤ) = ((C ∩ B).card : ℤ) + ((C \ B).card : ℤ) := by
      exact_mod_cast (Finset.card_inter_add_card_sdiff C B).symm
    have hBU : (B ∩ U).card = (U ∩ B).card := by rw [Finset.inter_comm]
    have hCB : (C ∩ B).card = (B ∩ C).card := by rw [Finset.inter_comm]
    rw [hBU] at hB; rw [hCB] at hC
    rw [hU, hB, hC]; ring
  · intro U u v htwin huU hvU
    have hadj_eq : ∀ w : Fin n, D.adj v w = true ↔ D.adj u w = true := fun w => by
      have := Finset.ext_iff.mp htwin w
      simpa [OrientedDigraph.outNbrs] using this.symm
    have hB_eq : D.kOutImage (insert v U) = D.kOutImage U := by
      ext w; simp only [OrientedDigraph.kOutImage, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨x, rfl | hxU, hxw⟩
        · exact ⟨u, huU, (hadj_eq w).mp hxw⟩
        · exact ⟨x, hxU, hxw⟩
      · rintro ⟨x, hxU, hxw⟩; exact ⟨x, Or.inr hxU, hxw⟩
    have hC_eq : D.kOutShellUnion k (insert v U) = D.kOutShellUnion k U := by
      ext w; simp only [OrientedDigraph.kOutShellUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨x, rfl | hxU, t, ht1, ht2, hw⟩
        · cases t with
          | zero => omega
          | succ t' =>
              obtain ⟨z, hxz, hzw⟩ := hw
              exact ⟨u, huU, t' + 1, ht1, ht2, z, (hadj_eq z).mp hxz, hzw⟩
        · exact ⟨x, hxU, t, ht1, ht2, hw⟩
      · rintro ⟨x, hxU, t, ht1, ht2, hw⟩; exact ⟨x, Or.inr hxU, t, ht1, ht2, hw⟩
    refine ⟨hB_eq, hC_eq, ?_⟩
    rw [hB_eq, hC_eq, Finset.card_insert_of_notMem hvU]
    push_cast; ring

/-- **Theorem `V77-3B(i)` (10-Line Universal Cyclic-Block Blowup `¬StrictSubsetGrowthK q` Closure):**
    For EVERY `q ≥ 2`, `m ≥ 1`, `L := m * q + 1`, and EVERY cyclic-block blowup `D` of `C_L^{1..m}`
    along a surjective projection `proj : Fin n → Fin L` where each block `B_r` is EITHER an
    independent set OR satisfies `δ⁻(B_r) ≥ 1` (covering ALL sawtooths `S_q`, `W13-Om3-80`, `D_66`,
    `C_4[C_4]`, `C_4[C_7^{1,2}]`, `C_4[K̄_s]`!), summing the refutation margins over all `L` blocks gives
    `∑_{r=0}^{L-1} M_q(B_r) ≥ (q - 2) ∑_{r ∈ A_0} |B_r| ≥ 0`, unconditionally proving `¬StrictSubsetGrowthK q D`! -/
theorem not_ssg_of_cyclicBlockBlowup_allQ {n q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (D : OrientedDigraph n) (proj : Fin n → Fin (m * q + 1)) (hsurj : Function.Surjective proj)
    (hcross : ∀ u v : Fin n, proj u ≠ proj v →
      (D.adj u v = true ↔
        1 ≤ ((proj v).val + (m * q + 1) - (proj u).val) % (m * q + 1) ∧
        ((proj v).val + (m * q + 1) - (proj u).val) % (m * q + 1) ≤ m))
    (hblock : ∀ r : Fin (m * q + 1),
      (∀ u v : Fin n, proj u = r → proj v = r → D.adj u v = false) ∨
      (∀ v : Fin n, proj v = r → ∃ u : Fin n, proj u = r ∧ D.adj u v = true)) :
    ¬StrictSubsetGrowthK q D := by
  intro hSSG
  let L := m * q + 1
  have hL_ge3 : 3 ≤ L := by dsimp only [L]; nlinarith
  have hm_lt_L : m < L := by dsimp only [L]; nlinarith
  have hmq_lt_L : m * q < L := by dsimp only [L]; omega
  have hsub_add_mod : ∀ (x d : ℕ), x < L → d < L → ((x + d) % L + L - x) % L = d := fun x d hx hd => by
    by_cases hlt : x + d < L
    · rw [Nat.mod_eq_of_lt hlt, show x + d + L - x = d + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
    · have hm1 : (x + d) % L = x + d - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm1, show x + d - L + L - x = d by omega, Nat.mod_eq_of_lt hd]
  let U : Fin L → Finset (Fin n) := fun r => Finset.univ.filter fun v => proj v = r
  have hU_ne : ∀ r : Fin L, (U r).Nonempty := fun r => by
    obtain ⟨v, hv⟩ := hsurj r; exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hU_proper : ∀ r : Fin L, U r ≠ Finset.univ := fun r heq => by
    let r' : Fin L := ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hne : r' ≠ r := fun h => by
      have hv := congrArg Fin.val h; dsimp only [r'] at hv; have hr := r.isLt
      by_cases hlt : r.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show r.val + 1 = L by omega, Nat.mod_self] at hv; omega
    obtain ⟨v, hv⟩ := hsurj r'
    have hmem : v ∈ U r := by rw [heq]; exact Finset.mem_univ v
    exact hne (hv.symm.trans (Finset.mem_filter.mp hmem).2)
  have hM_neg : ∀ r : Fin L,
      ((q : ℤ) - 1) * ((U r).card : ℤ) + ((D.kOutShellUnion q (U r)).card : ℤ) -
        (q : ℤ) * ((D.kOutImage (U r)).card : ℤ) < 0 := fun r => by
    have h := hSSG (U r) (hU_ne r) (hU_proper r)
    have hZ : (((q - 1) * (U r).card + (D.kOutShellUnion q (U r)).card : ℕ) : ℤ) <
        ((q * (D.kOutImage (U r)).card : ℕ) : ℤ) := by exact_mod_cast h
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hZ
    linarith
  -- Helper: any step jump `j ∈ [2, m * q]` decomposes as a sum of `t ∈ [2, q]` jumps in `[1, m]`!
  have hreach_cross : ∀ (r : Fin L) (j : ℕ), 2 ≤ j → j ≤ m * q →
      ∀ v : Fin n, (proj v).val = (r.val + j) % L → v ∈ D.kOutShellUnion q (U r) := by
    intro r j hj1 hj2 v hv
    have hdecomp : ∀ (t s : ℕ), 2 ≤ t → t ≤ s → s ≤ t * m →
        ∀ (a : Fin L) (x : Fin n), (proj x).val = (a.val + s) % L →
          ∃ u ∈ U a, D.hasWalk t u x := by
      intro t; induction t with
      | zero => intro _ _ ht; omega
      | succ t ih =>
          intro s ht2 hts hstm a x hx
          by_cases ht1 : t = 1
          · subst ht1
            let step1 := min m (s - 1)
            let step2 := s - step1
            have hs1_1 : 1 ≤ step1 := by dsimp only [step1]; omega
            have hs1_m : step1 ≤ m := min_le_left _ _
            have hs2_1 : 1 ≤ step2 := by dsimp only [step2, step1]; omega
            have hs2_m : step2 ≤ m := by dsimp only [step2, step1]; omega
            obtain ⟨u, hu⟩ := hsurj a
            let b : Fin L := ⟨(a.val + step1) % L, Nat.mod_lt _ (by omega)⟩
            obtain ⟨z, hz⟩ := hsurj b
            have hab : a ≠ b := fun h => by
              have hval := congrArg Fin.val h; dsimp only [b] at hval; have ha := a.isLt
              by_cases hlt : a.val + step1 < L
              · rw [Nat.mod_eq_of_lt hlt] at hval; omega
              · rw [show a.val + step1 = (a.val + step1 - L) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
            have hbx : b ≠ proj x := fun h => by
              have hval := congrArg Fin.val h; rw [hx] at hval; dsimp only [b] at hval; have ha := a.isLt
              have hsub : ((a.val + s) % L + L - (a.val + step1) % L) % L = step2 := by
                have htot : ((a.val + step1) % L + step2) % L = (a.val + s) % L := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, show step1 + step2 = s by omega]
                set x1 := (a.val + step1) % L
                have hx1 : x1 < L := Nat.mod_lt _ (by omega)
                by_cases hlt : x1 + step2 < L
                · rw [Nat.mod_eq_of_lt hlt] at htot; rw [← htot, show x1 + step2 + L - x1 = step2 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · rw [show x1 + step2 = (x1 + step2 - L) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at htot
                  rw [← htot, show x1 + step2 - L + L - x1 = step2 by omega, Nat.mod_eq_of_lt (by omega)]
              rw [hval, show (a.val + s) % L + L - (a.val + s) % L = L by omega, Nat.mod_self] at hsub; omega
            have huz : D.adj u z = true := by
              rw [hcross u z (by rw [hu, hz]; exact hab), hu, hz]
              have hd : (b.val + L - a.val) % L = step1 := hsub_add_mod a.val step1 a.isLt (by omega)
              rw [hd]; exact ⟨hs1_1, hs1_m⟩
            have hzx : D.adj z x = true := by
              rw [hcross z x (by rw [hz]; exact hbx), hz, hx]
              have hd : ((a.val + s) % L + L - b.val) % L = step2 := by
                dsimp only [b]
                have htot : ((a.val + step1) % L + step2) % L = (a.val + s) % L := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, show step1 + step2 = s by omega]
                set x1 := (a.val + step1) % L
                have hx1 : x1 < L := Nat.mod_lt _ (by omega)
                by_cases hlt : x1 + step2 < L
                · rw [Nat.mod_eq_of_lt hlt] at htot; rw [← htot, show x1 + step2 + L - x1 = step2 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · rw [show x1 + step2 = (x1 + step2 - L) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at htot
                  rw [← htot, show x1 + step2 - L + L - x1 = step2 by omega, Nat.mod_eq_of_lt (by omega)]
              rw [hd]; exact ⟨hs2_1, hs2_m⟩
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, z, huz, x, hzx, rfl⟩
          · have ht_ge2 : 2 ≤ t := by omega
            let step1 := min m (s - t)
            let s' := s - step1
            have hs1_1 : 1 ≤ step1 := by dsimp only [step1]; omega
            have hs1_m : step1 ≤ m := min_le_left _ _
            have hs'_lo : t ≤ s' := by dsimp only [s', step1]; omega
            have hs'_hi : s' ≤ t * m := by
              dsimp only [s', step1]
              rcases le_total m (s - t) with hle | hle
              · rw [min_eq_left hle]
                have hsub : s - m + m = s := Nat.sub_add_cancel (by omega)
                nlinarith
              · rw [min_eq_right hle]
                have hsub : s - (s - t) = t := by omega
                rw [hsub]; nlinarith
            let b : Fin L := ⟨(a.val + step1) % L, Nat.mod_lt _ (by omega)⟩
            have hx' : (proj x).val = (b.val + s') % L := by
              rw [hx]; dsimp only [b, s']; symm
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, show step1 + (s - step1) = s by omega]
            obtain ⟨z, hzU, hzx⟩ := ih s' ht_ge2 hs'_lo hs'_hi b x hx'
            have hz : proj z = b := (Finset.mem_filter.mp hzU).2
            obtain ⟨u, hu⟩ := hsurj a
            have hab : a ≠ b := fun h => by
              have hval := congrArg Fin.val h; dsimp only [b] at hval; have ha := a.isLt
              by_cases hlt : a.val + step1 < L
              · rw [Nat.mod_eq_of_lt hlt] at hval; omega
              · rw [show a.val + step1 = (a.val + step1 - L) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
            have huz : D.adj u z = true := by
              rw [hcross u z (by rw [hu, hz]; exact hab), hu, hz]
              have hd : (b.val + L - a.val) % L = step1 := hsub_add_mod a.val step1 a.isLt (by omega)
              rw [hd]; exact ⟨hs1_1, hs1_m⟩
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, z, huz, hzx⟩
    -- Choose `t ∈ [2, q]` with `t ≤ j ≤ t * m`: `t := max 2 ((j + m - 1) / m)`!
    let t := max 2 ((j + m - 1) / m)
    have ht2 : 2 ≤ t := le_max_left _ _
    have hpred : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hjm_sub : j + m - 1 + 1 = j + m := Nat.sub_add_cancel (by omega)
    have htq : t ≤ q := max_le hq (by rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith)
    have htj : t ≤ j := max_le hj1 (by
      have h1 : (j + m - 1) / m ≤ j := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
      exact h1)
    have hjtm : j ≤ t * m := by
      have h1 : (j + m - 1) / m ≤ t := le_max_right _ _
      have h1m : m * ((j + m - 1) / m) ≤ m * t := Nat.mul_le_mul_left m h1
      have hdiv := Nat.div_add_mod (j + m - 1) m
      have hmod := Nat.mod_lt (j + m - 1) (by omega : 0 < m)
      nlinarith
    obtain ⟨u, hu, hwalk⟩ := hdecomp t j ht2 htj hjtm r v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, t, ht2, htq, hwalk⟩
  -- Define `isIndep r` (block `r` is independent vs `δ⁻ ≥ 1`) and `shift r j := ⟨(r + j) % L, _⟩`!
  let sh : Fin L → ℕ → Fin L := fun r j => ⟨(r.val + j) % L, Nat.mod_lt _ (by omega)⟩
  let isIndep : Fin L → Prop := fun r => ∀ u v : Fin n, proj u = r → proj v = r → D.adj u v = false
  have hsum_U : ∑ r : Fin L, ((U r).card : ℤ) = (n : ℤ) := by
    have hN : ∑ r : Fin L, (U r).card = n := by
      rw [← Finset.card_biUnion (fun r1 _ r2 _ hne => Finset.disjoint_left.mpr fun v h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      have hun : Finset.univ.biUnion U = Finset.univ := by ext v; simp [U]
      rw [hun, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hN
  -- Exact margin lower bound for each block `r`:
  have hM_lb : ∀ r : Fin L,
      (if isIndep r then
        (n : ℤ) + ((q : ℤ) - 2) * ((U r).card : ℤ) -
        (if isIndep (sh r 1) then ((U (sh r 1)).card : ℤ) else 0) -
        (q : ℤ) * ∑ j ∈ Finset.Icc 1 m, ((U (sh r j)).card : ℤ)
      else
        (n : ℤ) - ((U r).card : ℤ) - (q : ℤ) * ∑ j ∈ Finset.Icc 1 m, ((U (sh r j)).card : ℤ)) ≤
      ((q : ℤ) - 1) * ((U r).card : ℤ) + ((D.kOutShellUnion q (U r)).card : ℤ) -
        (q : ℤ) * ((D.kOutImage (U r)).card : ℤ) := fun r => by
    have hsh_inj : Set.InjOn (fun j => sh r j) (Finset.Icc 0 m) := fun j1 hj1 j2 hj2 heq => by
      obtain ⟨_, hj1'⟩ := Finset.mem_Icc.mp hj1; obtain ⟨_, hj2'⟩ := Finset.mem_Icc.mp hj2
      have hv := congrArg Fin.val heq; dsimp only [sh] at hv
      have h1 : ((r.val + j1) % L + L - r.val) % L = j1 := hsub_add_mod r.val j1 r.isLt (by omega)
      have h2 : ((r.val + j2) % L + L - r.val) % L = j2 := hsub_add_mod r.val j2 r.isLt (by omega)
      rw [← h1, ← h2, hv]
    have hU_disj : ∀ j1 j2 : ℕ, j1 ∈ Finset.Icc 0 m → j2 ∈ Finset.Icc 0 m → j1 ≠ j2 → Disjoint (U (sh r j1)) (U (sh r j2)) :=
      fun j1 j2 hj1 hj2 hne => Finset.disjoint_left.mpr fun v h1 h2 =>
        hne (hsh_inj hj1 hj2 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hsh0 : sh r 0 = r := Fin.ext (by dsimp only [sh]; rw [Nat.add_zero, Nat.mod_eq_of_lt r.isLt])
    have hB_card_ind : isIndep r → (D.kOutImage (U r)).card = ∑ j ∈ Finset.Icc 1 m, (U (sh r j)).card := fun hind => by
      have hBeq : D.kOutImage (U r) = (Finset.Icc 1 m).biUnion (fun j => U (sh r j)) := by
        ext v; simp only [OrientedDigraph.kOutImage, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, U]
        constructor
        · rintro ⟨u, hu, huv⟩
          have hne : proj u ≠ proj v := fun heq => by
            have := hind u v hu (heq.symm.trans hu); rw [this] at huv; cases huv
          obtain ⟨h1, h2⟩ := (hcross u v hne).mp huv
          rw [hu] at h1 h2
          set d := ((proj v).val + L - r.val) % L
          refine ⟨d, Finset.mem_Icc.mpr ⟨h1, h2⟩, Fin.ext ?_⟩
          dsimp only [sh, d]; rw [Nat.add_mod_mod, show r.val + ((proj v).val + L - r.val) = (proj v).val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (proj v).isLt]
        · rintro ⟨j, hj, hpv⟩
          obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
          obtain ⟨u, hu⟩ := hsurj r
          have hne : proj u ≠ proj v := fun heq => by
            have h0 : sh r 0 = sh r j := hsh0.trans (hu.symm.trans (heq.trans hpv))
            have := hsh_inj (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, hjm⟩) h0; omega
          refine ⟨u, hu, (hcross u v hne).mpr ?_⟩
          rw [hu, hpv]; dsimp only [sh]
          have hd : ((r.val + j) % L + L - r.val) % L = j := hsub_add_mod r.val j r.isLt (by omega)
          rw [hd]; exact ⟨hj1, hjm⟩
      rw [hBeq, Finset.card_biUnion (fun j1 hj1 j2 hj2 hne =>
        hU_disj j1 j2 (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj1).2⟩)
          (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj2).2⟩) hne)]
    have hB_card_nonind : ¬isIndep r → (D.kOutImage (U r)).card ≤ (U r).card + ∑ j ∈ Finset.Icc 1 m, (U (sh r j)).card := fun _ => by
      have hBsub : D.kOutImage (U r) ⊆ U r ∪ (Finset.Icc 1 m).biUnion (fun j => U (sh r j)) := fun v hv => by
        obtain ⟨u, hu, huv⟩ := (Finset.mem_filter.mp hv).2
        have hpu : proj u = r := (Finset.mem_filter.mp hu).2
        by_cases hvp : proj v = r
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩)
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
          obtain ⟨h1, h2⟩ := (hcross u v (by rw [hpu]; exact Ne.symm hvp)).mp huv
          rw [hpu] at h1 h2
          set d := ((proj v).val + L - r.val) % L
          refine ⟨d, Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩⟩
          dsimp only [sh, d]; rw [Nat.add_mod_mod, show r.val + ((proj v).val + L - r.val) = (proj v).val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (proj v).isLt]
      calc (D.kOutImage (U r)).card ≤ (U r ∪ (Finset.Icc 1 m).biUnion (fun j => U (sh r j))).card := Finset.card_le_card hBsub
        _ ≤ (U r).card + ((Finset.Icc 1 m).biUnion (fun j => U (sh r j))).card := Finset.card_union_le _ _
        _ = (U r).card + ∑ j ∈ Finset.Icc 1 m, (U (sh r j)).card := by
            rw [Finset.card_biUnion (fun j1 hj1 j2 hj2 hne =>
              hU_disj j1 j2 (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj1).2⟩)
                (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj2).2⟩) hne)]
    -- Cross-reach for all `v` with `proj v ≠ r` and `proj v ≠ sh r 1`!
    have hC_other : ∀ v : Fin n, proj v ≠ r → proj v ≠ sh r 1 → v ∈ D.kOutShellUnion q (U r) := fun v hvr hv1 => by
      set d := ((proj v).val + L - r.val) % L
      have hd_lt : d ≤ m * q := by have : d < L := Nat.mod_lt _ (by omega); omega
      have hd_ne0 : d ≠ 0 := by
        intro h0; apply hvr; apply Fin.ext
        have h1 : (r.val + d) % L = (proj v).val := by
          dsimp only [d]; rw [Nat.add_mod_mod, show r.val + ((proj v).val + L - r.val) = (proj v).val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (proj v).isLt]
        rw [h0, Nat.add_zero, Nat.mod_eq_of_lt r.isLt] at h1; exact h1.symm
      have hd_ne1 : d ≠ 1 := by
        intro h1; apply hv1; apply Fin.ext; dsimp only [sh]
        have h2 : (r.val + d) % L = (proj v).val := by
          dsimp only [d]; rw [Nat.add_mod_mod, show r.val + ((proj v).val + L - r.val) = (proj v).val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (proj v).isLt]
        rw [h1] at h2; exact h2.symm
      refine hreach_cross r d (by omega) hd_lt v ?_
      dsimp only [d]; rw [Nat.add_mod_mod, show r.val + ((proj v).val + L - r.val) = (proj v).val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (proj v).isLt]
    split_ifs with hI hI1
    · -- `r ∈ A_0` and `r + 1 ∈ A_0`: `C ⊇ univ \ (U r ∪ U (sh r 1))`!
      have hsub : (Finset.univ \ (U r ∪ U (sh r 1))) ⊆ D.kOutShellUnion q (U r) := fun v hv => by
        have hnot := (Finset.mem_sdiff.mp hv).2
        rw [Finset.mem_union, not_or] at hnot
        exact hC_other v (fun h => hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          (fun h => hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hdisj : Disjoint (U r) (U (sh r 1)) := by
        simpa only [hsh0] using hU_disj 0 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, hm⟩) (by omega)
      have hC_ge : n - (U r).card - (U (sh r 1)).card ≤ (D.kOutShellUnion q (U r)).card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_union_of_disjoint hdisj] at h1
        omega
      have hle_n : (U r).card + (U (sh r 1)).card ≤ n := by
        have := Finset.card_le_univ (U r ∪ U (sh r 1))
        rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this; exact this
      have hC_Z : (n : ℤ) - ((U r).card : ℤ) - ((U (sh r 1)).card : ℤ) ≤ ((D.kOutShellUnion q (U r)).card : ℤ) := by
        have hR : ((n - (U r).card - (U (sh r 1)).card : ℕ) : ℤ) ≤ ((D.kOutShellUnion q (U r)).card : ℤ) := by exact_mod_cast hC_ge
        omega
      have hB_Z : ((D.kOutImage (U r)).card : ℤ) = ∑ j ∈ Finset.Icc 1 m, ((U (sh r j)).card : ℤ) := by
        rw [hB_card_ind hI]; exact_mod_cast rfl
      have hq_id : ((q : ℤ) - 1) * ((U r).card : ℤ) = ((q : ℤ) - 2) * ((U r).card : ℤ) + ((U r).card : ℤ) := by ring
      rw [hB_Z, hq_id]; linarith
    · -- `r ∈ A_0` and `r + 1 ∈ A_1`: `U (sh r 1) ⊆ N^2(U r)`, so `C ⊇ univ \ U r`!
      have hδ1 : ∀ v : Fin n, proj v = sh r 1 → ∃ u : Fin n, proj u = sh r 1 ∧ D.adj u v = true :=
        (hblock (sh r 1)).resolve_left hI1
      have hsub : (Finset.univ \ U r) ⊆ D.kOutShellUnion q (U r) := fun v hv => by
        have hvr : proj v ≠ r := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        by_cases hv1 : proj v = sh r 1
        · obtain ⟨w, hw1, hwv⟩ := hδ1 v hv1
          obtain ⟨u, hu⟩ := hsurj r
          have hne : proj u ≠ proj w := fun heq => by
            have h0 : sh r 0 = sh r 1 := hsh0.trans (hu.symm.trans (heq.trans hw1))
            have := hsh_inj (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, hm⟩) h0; omega
          have huw : D.adj u w = true := by
            rw [hcross u w hne, hu, hw1]; dsimp only [sh]
            have hd : ((r.val + 1) % L + L - r.val) % L = 1 := hsub_add_mod r.val 1 r.isLt (by omega)
            rw [hd]; exact ⟨le_rfl, hm⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
            2, le_rfl, hq, w, huw, v, hwv, rfl⟩
        · exact hC_other v hvr hv1
      have hC_ge : n - (U r).card ≤ (D.kOutShellUnion q (U r)).card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at h1; exact h1
      have hle_n : (U r).card ≤ n := by have := Finset.card_le_univ (U r); rwa [Fintype.card_fin] at this
      have hC_Z : (n : ℤ) - ((U r).card : ℤ) ≤ ((D.kOutShellUnion q (U r)).card : ℤ) := by
        have hR : ((n - (U r).card : ℕ) : ℤ) ≤ ((D.kOutShellUnion q (U r)).card : ℤ) := by exact_mod_cast hC_ge
        omega
      have hB_Z : ((D.kOutImage (U r)).card : ℤ) = ∑ j ∈ Finset.Icc 1 m, ((U (sh r j)).card : ℤ) := by
        rw [hB_card_ind hI]; exact_mod_cast rfl
      have hq_id : ((q : ℤ) - 1) * ((U r).card : ℤ) = ((q : ℤ) - 2) * ((U r).card : ℤ) + ((U r).card : ℤ) := by ring
      rw [hB_Z, hq_id]; linarith
    · -- `r ∈ A_1`: `δ⁻(B_r) ≥ 1` gives `U r ⊆ N^2(U r)` AND `U (sh r 1) ⊆ N^2(U r)`, so `C = univ`!
      have hδr : ∀ v : Fin n, proj v = r → ∃ u : Fin n, proj u = r ∧ D.adj u v = true :=
        (hblock r).resolve_left hI
      have hC_univ : D.kOutShellUnion q (U r) = Finset.univ := by
        ext v; simp only [Finset.mem_univ, iff_true]
        by_cases hvr : proj v = r
        · obtain ⟨w, hwr, hwv⟩ := hδr v hvr
          obtain ⟨u, hur, huw⟩ := hδr w hwr
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur⟩,
            2, le_rfl, hq, w, huw, v, hwv, rfl⟩
        · by_cases hv1 : proj v = sh r 1
          · obtain ⟨w, hwr⟩ := hsurj r
            obtain ⟨u, hur, huw⟩ := hδr w hwr
            have hne : proj w ≠ proj v := fun heq => by
              have h0 : sh r 0 = sh r 1 := hsh0.trans (hwr.symm.trans (heq.trans hv1))
              have := hsh_inj (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, hm⟩) h0; omega
            have hwv : D.adj w v = true := by
              rw [hcross w v hne, hwr, hv1]; dsimp only [sh]
              have hd : ((r.val + 1) % L + L - r.val) % L = 1 := hsub_add_mod r.val 1 r.isLt (by omega)
              rw [hd]; exact ⟨le_rfl, hm⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur⟩,
              2, le_rfl, hq, w, huw, v, hwv, rfl⟩
          · exact hC_other v hvr hv1
      have hC_card : ((D.kOutShellUnion q (U r)).card : ℤ) = (n : ℤ) := by
        rw [hC_univ, Finset.card_univ, Fintype.card_fin]
      have hB_Z : ((D.kOutImage (U r)).card : ℤ) ≤ ((U r).card : ℤ) + ∑ j ∈ Finset.Icc 1 m, ((U (sh r j)).card : ℤ) := by
        have h1 : ((D.kOutImage (U r)).card : ℤ) ≤ (((U r).card + ∑ j ∈ Finset.Icc 1 m, (U (sh r j)).card : ℕ) : ℤ) := by
          exact_mod_cast hB_card_nonind hI
        simpa [Nat.cast_add, Nat.cast_sum] using h1
      have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
      nlinarith
  -- Sum `hM_lb` over all `r : Fin L` and simplify!
  have hsum_neg : ∑ r : Fin L,
      (((q : ℤ) - 1) * ((U r).card : ℤ) + ((D.kOutShellUnion q (U r)).card : ℤ) -
        (q : ℤ) * ((D.kOutImage (U r)).card : ℤ)) < 0 :=
    Finset.sum_neg (fun r _ => hM_neg r) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsh_sum : ∀ j : ℕ, ∑ r : Fin L, ((U (sh r j)).card : ℤ) = (n : ℤ) := fun j => by
    let e : Fin L ≃ Fin L :=
      { toFun := fun r => sh r j
        invFun := fun r => ⟨(r.val + (L - j % L)) % L, Nat.mod_lt _ (by omega)⟩
        left_inv := fun r => Fin.ext (by
          dsimp only [sh]; have hr := r.isLt; have hjm := Nat.mod_lt j (by omega : 0 < L)
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.add_mod,
            show (j + (L - j % L)) % L = 0 by rw [Nat.add_mod, Nat.add_mod_mod,
              show j % L + (L - j % L) = L by omega, Nat.mod_self],
            add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hr])
        right_inv := fun r => Fin.ext (by
          dsimp only [sh]; have hr := r.isLt; have hjm := Nat.mod_lt j (by omega : 0 < L)
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.add_mod,
            show ((L - j % L) + j) % L = 0 by rw [add_comm, Nat.add_mod, Nat.add_mod_mod,
              show j % L + (L - j % L) = L by omega, Nat.mod_self],
            add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hr]) }
    have h1 := Equiv.sum_comp e (fun r : Fin L => ((U r).card : ℤ))
    exact h1.trans hsum_U
  have hsum_lb_nonneg : (0 : ℤ) ≤ ∑ r : Fin L,
      (if isIndep r then
        (n : ℤ) + ((q : ℤ) - 2) * ((U r).card : ℤ) -
        (if isIndep (sh r 1) then ((U (sh r 1)).card : ℤ) else 0) -
        (q : ℤ) * ∑ j ∈ Finset.Icc 1 m, ((U (sh r j)).card : ℤ)
      else
        (n : ℤ) - ((U r).card : ℤ) - (q : ℤ) * ∑ j ∈ Finset.Icc 1 m, ((U (sh r j)).card : ℤ)) := by
    have hrew : ∀ r : Fin L,
        (if isIndep r then
          (n : ℤ) + ((q : ℤ) - 2) * ((U r).card : ℤ) -
          (if isIndep (sh r 1) then ((U (sh r 1)).card : ℤ) else 0) -
          (q : ℤ) * ∑ j ∈ Finset.Icc 1 m, ((U (sh r j)).card : ℤ)
        else
          (n : ℤ) - ((U r).card : ℤ) - (q : ℤ) * ∑ j ∈ Finset.Icc 1 m, ((U (sh r j)).card : ℤ)) =
        ((n : ℤ) - (q : ℤ) * ∑ j ∈ Finset.Icc 1 m, ((U (sh r j)).card : ℤ)) +
        ((if isIndep r then ((q : ℤ) - 1) * ((U r).card : ℤ) else 0) -
          (if isIndep r ∧ isIndep (sh r 1) then ((U (sh r 1)).card : ℤ) else 0) - ((U r).card : ℤ)) := fun r => by
      by_cases h1 : isIndep r <;> by_cases h2 : isIndep (sh r 1) <;>
        simp only [h1, h2, and_true, and_false, ↓reduceIte] <;> ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hA : ∑ _r : Fin L, (n : ℤ) = (L : ℤ) * (n : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hB : ∑ r : Fin L, ∑ j ∈ Finset.Icc 1 m, ((U (sh r j)).card : ℤ) = (m : ℤ) * (n : ℤ) := by
      rw [Finset.sum_comm]
      simp_rw [hsh_sum, Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul]
    have hL_eq : (L : ℤ) = (m : ℤ) * (q : ℤ) + 1 := by dsimp only [L]; push_cast; ring
    have hC_le : (∑ r : Fin L, if isIndep r ∧ isIndep (sh r 1) then ((U (sh r 1)).card : ℤ) else 0) ≤
        ∑ r : Fin L, if isIndep r then ((U r).card : ℤ) else 0 := by
      have h1 : (∑ r : Fin L, if isIndep r ∧ isIndep (sh r 1) then ((U (sh r 1)).card : ℤ) else 0) ≤
          ∑ r : Fin L, if isIndep (sh r 1) then ((U (sh r 1)).card : ℤ) else 0 :=
        Finset.sum_le_sum fun r _ => by
          by_cases ha : isIndep r <;> by_cases hb : isIndep (sh r 1) <;> simp [ha, hb]
      let e1 : Fin L ≃ Fin L :=
        { toFun := fun r => sh r 1
          invFun := fun r => ⟨(r.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩
          left_inv := fun r => Fin.ext (by
            dsimp only [sh]; have hr := r.isLt
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, show 1 + (L - 1) = L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr])
          right_inv := fun r => Fin.ext (by
            dsimp only [sh]; have hr := r.isLt
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, show L - 1 + 1 = L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]) }
      have h2 : (∑ r : Fin L, if isIndep (sh r 1) then ((U (sh r 1)).card : ℤ) else 0) =
          ∑ r : Fin L, if isIndep r then ((U r).card : ℤ) else 0 :=
        Equiv.sum_comp e1 (fun r : Fin L => if isIndep r then ((U r).card : ℤ) else 0)
      linarith
    have hD_ge : ∑ r : Fin L, (if isIndep r then ((U r).card : ℤ) else 0) ≤
        ∑ r : Fin L, if isIndep r then ((q : ℤ) - 1) * ((U r).card : ℤ) else 0 :=
      Finset.sum_le_sum fun r _ => by
        by_cases h1 : isIndep r
        · simp only [h1, ↓reduceIte]
          have hq2 : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
          have hnn : (0 : ℤ) ≤ ((U r).card : ℤ) := Nat.cast_nonneg _
          nlinarith
        · simp [h1]
    rw [hA, hB, hsum_U, hL_eq]
    linarith
  have hsum_le := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hM_lb r
  linarith

/-- **Theorem `V77-3B(iii)` (10-Line Universal `δ⁺(D) ≥ 2` AND `δ⁻(D) ≥ 2` Exclusion for `Live Gate 5`):**
    On EVERY finite `QFree(k)` oriented digraph `D` (`k ≥ 3`) with `δ⁺(D) ≥ 1` and `δ⁻(D) ≥ 1`,
    `StrictSubsetGrowthK k D` forces BOTH `∀ v, 2 ≤ (D.outNbrs v).card` AND `∀ v, 2 ≤ (D.inNbrs v).card`!
    *(Notice the `δ⁻ ≥ 2` proof works on ALL loopless oriented digraphs with `k ≥ 3` without even needing `QFree(k)`!)* -/
theorem ssg_minOutDeg_and_minInDeg_ge_two {n k : ℕ} (hk : 3 ≤ k) (D : OrientedDigraph n)
    (hQ : ¬D.hasDirectedCycleLe k)
    (hPosOut : ∀ v : Fin n, 1 ≤ (D.outNbrs v).card)
    (hPosIn : ∀ v : Fin n, 1 ≤ (D.inNbrs v).card)
    (hSSG : StrictSubsetGrowthK k D) :
    (∀ v : Fin n, 2 ≤ (D.outNbrs v).card) ∧ (∀ v : Fin n, 2 ≤ (D.inNbrs v).card) := by
  cases n with
  | zero => exact ⟨fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩
  | succ n' =>
    have hn_ge2 : 2 ≤ n' + 1 := by
      by_contra hlt
      have hn'0 : n' = 0 := by omega
      subst hn'0
      have h0 : (D.outNbrs ⟨0, by omega⟩).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by
          have hvw : (⟨0, by omega⟩ : Fin 1) = w := Fin.ext (by have := w.isLt; omega)
          subst hvw; have := (Finset.mem_filter.mp hw).2; rw [D.irrefl] at this; cases this)
      have h1 := hPosOut ⟨0, by omega⟩; omega
    let n := n' + 1
    constructor
    · -- (1) `δ⁺(D) ≥ 2` via `U = {v}` and greedy `k`-walk!
      intro v; by_contra hlt
      have hdv1 : (D.outNbrs v).card = 1 := by have := hPosOut v; omega
      have hne : ({v} : Finset (Fin n)).Nonempty := Finset.singleton_nonempty v
      have hproper : ({v} : Finset (Fin n)) ≠ Finset.univ := fun heq => by
        have hcard := congrArg Finset.card heq
        rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard; omega
      let next : Fin n → Fin n := fun u => (Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hPosOut u))).choose
      have hnext : ∀ u : Fin n, D.adj u (next u) = true := fun u =>
        (Finset.mem_filter.mp (Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hPosOut u))).choose_spec).2
      let f : ℕ → Fin n := fun t => next^[t] v
      have hf_walk : ∀ a b : ℕ, a ≤ b → D.hasWalk (b - a) (f a) (f b) := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        rw [Nat.add_sub_cancel_left]
        induction d with
        | zero => rfl
        | succ d ih =>
            refine D.hasWalk_trans (ih (Nat.le_add_right a d)) ⟨f (a + d + 1), ?_, rfl⟩
            dsimp only [f]; rw [Function.iterate_succ_apply']
            exact hnext _
      have hf_inj : Set.InjOn f (Finset.Icc 2 k) := fun i hi j hj heq => by
        obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi; obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        by_contra hne_ij
        rcases lt_or_gt_of_ne hne_ij with hlt_ij | hgt_ij
        · exact hQ ⟨j - i, by omega, by omega, f i, heq ▸ hf_walk i j hlt_ij.le⟩
        · exact hQ ⟨i - j, by omega, by omega, f j, heq.symm ▸ hf_walk j i hgt_ij.le⟩
      have hsub : (Finset.Icc 2 k).image f ⊆ D.kOutShellUnion k {v} := fun x hx => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, Finset.mem_singleton_self v,
          t, ht1, ht2, by simpa [f] using hf_walk 0 t (by omega)⟩
      have hC_ge : k - 1 ≤ (D.kOutShellUnion k {v}).card := by
        calc k - 1 = (Finset.Icc 2 k).card := by rw [Nat.card_Icc]; omega
          _ = ((Finset.Icc 2 k).image f).card := (Finset.card_image_of_injOn hf_inj).symm
          _ ≤ (D.kOutShellUnion k {v}).card := Finset.card_le_card hsub
      have hB_eq : D.kOutImage {v} = D.outNbrs v := by
        ext w; simp [OrientedDigraph.kOutImage, OrientedDigraph.outNbrs]
      have hssg := hSSG {v} hne hproper
      rw [Finset.card_singleton, hB_eq, hdv1, mul_one, mul_one] at hssg
      omega
    · -- (2) `δ⁻(D) ≥ 2` via `U = univ \ {v}` where `I(w) = {v}` (works for ALL loopless `D` with `k ≥ 3`!)
      intro w; by_contra hlt
      have hdw1 : (D.inNbrs w).card = 1 := by have := hPosIn w; omega
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hdw1
      let U : Finset (Fin n) := Finset.univ.erase v
      have hU_card : U.card = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
      have hU_proper : U ≠ Finset.univ := fun heq => by
        have : v ∈ U := by rw [heq]; exact Finset.mem_univ v
        exact (Finset.mem_erase.mp this).1 rfl
      have hw_notB : w ∉ D.kOutImage U := fun hwB => by
        obtain ⟨u, huU, huw⟩ := (Finset.mem_filter.mp hwB).2
        have huI : u ∈ D.inNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
        rw [hv_eq, Finset.mem_singleton] at huI
        exact (Finset.mem_erase.mp huU).1 huI
      have hB_le : (D.kOutImage U).card ≤ n - 1 := by
        have hsub : D.kOutImage U ⊆ Finset.univ.erase w := fun z hz =>
          Finset.mem_erase.mpr ⟨fun hzw => hw_notB (hzw ▸ hz), Finset.mem_univ z⟩
        calc (D.kOutImage U).card ≤ (Finset.univ.erase w).card := Finset.card_le_card hsub
          _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
      have hC_univ : D.kOutShellUnion k U = Finset.univ := by
        ext z; simp only [Finset.mem_univ, iff_true]
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hPosIn z))
        have hyz : D.adj y z = true := (Finset.mem_filter.mp hy).2
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hPosIn y))
        have hxy : D.adj x y = true := (Finset.mem_filter.mp hx).2
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hPosIn x))
        have htx : D.adj t x = true := (Finset.mem_filter.mp ht).2
        have htx_ne : t ≠ x := fun h => by subst h; rw [D.irrefl] at htx; cases htx
        by_cases hxv : x = v
        · have htv : t ≠ v := by rwa [← hxv]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, Finset.mem_erase.mpr ⟨htv, Finset.mem_univ _⟩,
            3, by omega, hk, x, htx, y, hxy, z, hyz, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩,
            2, le_rfl, by omega, y, hxy, z, hyz, rfl⟩
      have hC_card : (D.kOutShellUnion k U).card = n := by rw [hC_univ, Finset.card_univ, Fintype.card_fin]
      have hssg := hSSG U hU_ne hU_proper
      rw [hU_card, hC_card] at hssg
      have hmul : k * (D.kOutImage U).card ≤ k * (n - 1) := Nat.mul_le_mul_left k hB_le
      have hlin : (k - 1) * (n - 1) + n = k * (n - 1) + 1 := by
        cases k with | zero => omega | succ k' => dsimp only [n]; simp; ring
      omega

end DATG.Capstone
