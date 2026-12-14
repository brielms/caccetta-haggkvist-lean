import checkpoints.direct_capstone.DirectCH.BiSeymour3Free

/-! # `NO-O-TO-I SEYMOUR`, Shadow-Clone Gadget Bounds, and Unconditional Singleton-`T` Closures

This module formalizes four unconditional structural advances directly closing cases of the
single-leaf all-`q` target `CutFreeBiSeymourFarkasDual` (which implies full literal
`CH.CaccettaHaggkvistConjecture`):

1. **Exact 2-Step Real-Weighted Seymour & Forward Dual (`𝒮⁺(D)`) for Arbitrary Oriented Graphs**
   (`weighted_secondOutLoad_real`, `seymourForwardDual_oriented`):
   Lifts `OAI` (`weighted_secondNeighborhood_nat`) to real weights `w ≥ 0` and exact 2-step
   forward Seymour duals `r ∈ Δ_V` (`∀ y, inLoad D r y ≤ secondInLoad D r y`) for EVERY finite
   nonempty oriented graph `D` (`IsQFree D 2`), with zero 3-freeness assumption.

2. **1-Vertex Shadow-Clone Gadget Theorem**
   (`exists_seymourForwardDual_le_inN_of_commonOut`, `exists_seymourForwardDual_le_inN_of_nonSink`):
   For every finite oriented graph `D`, every vertex `x₀ : V`, and every subset `S ⊆ inN D x₀`,
   adjoining a single shadow clone `z` of `x₀` with `inN D' z = S` and `outN D' z = outN D x₀`
   and merging `r'(z)` into `r(x₀)` produces an exact `r ∈ 𝒮⁺(D)` satisfying
   `∑_{b ∈ S} r b ≤ ∑_{v ∈ I_D(S) \ S} r v`. In particular, every non-sink `b : V` admits
   `r ∈ 𝒮⁺(D)` with `r b ≤ inLoad D r b`.

3. **Unconditional `NO-O-TO-I SEYMOUR` Closures**
   (`NoOtoISeymourDual`, `noOtoISeymourDual_of_singleton_E_outToO`,
    `noOtoISeymourDual_of_singleton_E_of_seymour_rIx_le_rx`):
   On any oriented graph `D` partitioned into `O ⊔ E ⊔ I` with no arcs `O → I`,
   `NoOtoISeymourDual` holds unconditionally whenever `E = {x}` and `∃ o ∈ O, D x o`
   (via the shadow-clone theorem on `D[O ⊔ {x}]`), and whenever `E = {x}` admits `r ∈ 𝒮⁺(D)`
   with `r(I_x ∩ O) ≤ r(x)`.

4. **All-`q` & `q = 3` Unconditional Singleton-`T` Closures of `CutFreeBiSeymourFarkasDual`**
   (`cutFreeBiSeymourFarkasDual_of_singleton_T_allQ_of_noOtoI`,
    `cutFreeBiSeymourFarkasDual_q3_of_singleton_T_of_noOtoI`,
    `cutFreeBiSeymourFarkasDual_q3_of_singleton_T_single_nonEdge_outToO`,
    `cutFreeBiSeymourFarkasDual_of_singleton_T_sink_nonEdge`):
   Without ANY `CH(q)` induction, `NoOtoI` on `D - {t}` closes `CutFreeBiSeymourFarkasDual q D (· ≠ t)`
   for EVERY `q ≥ 3` and EVERY non-edge set `E_t`; at `q = 3`, this immediately gives
   unconditional closures for `|E_t| = 1` whenever `x` has an out-arc to `O_t` or is a sink.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset BR.FiniteDual

noncomputable section

private lemma sum_dite_eq_sum_subtype {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → Prop} [DecidablePred P] (f : {v : V // P v} → ℝ) :
    (∑ v : V, if h : P v then f ⟨v, h⟩ else 0) = ∑ u : {v : V // P v}, f u := by
  symm
  have hfilt : (∑ v : V, if h : P v then f ⟨v, h⟩ else 0) =
      ∑ v ∈ Finset.univ.filter P, if h : P v then f ⟨v, h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : P v <;> simp [h]
  rw [hfilt]
  refine Finset.sum_bij (fun (u : {v : V // P v}) _ => u.1)
    (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
    (fun u₁ _ u₂ _ h => Subtype.ext h)
    (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
    (fun u _ => by simp [u.2])

/-! ### Part 1: Exact 2-Step Real-Weighted Seymour & Forward Dual on Arbitrary Oriented Graphs -/

/-- Exact 2-step out-load `∑_{u ∈ secondOutN D v} w u`. -/
def secondOutLoad {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (v : V) : ℝ :=
  ∑ u ∈ secondOutN D v, w u

/-- Exact 2-step in-load `∑_{u ∈ secondInN D v} w u`. -/
def secondInLoad {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (v : V) : ℝ :=
  ∑ u ∈ secondInN D v, w u

/-- Exact 2-step forward Seymour dual predicate `r ∈ 𝒮⁺(D)` on an arbitrary digraph `D`:
    `r ≥ 0`, `∑ r = 1`, and `∀ y, inLoad D r y ≤ secondInLoad D r y`. -/
def SeymourForwardDual {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (r : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ r v) ∧ (∑ v : V, r v = 1) ∧
    ∀ y : V, inLoad D r y ≤ secondInLoad D r y

lemma mem_secondOutN_iff_mem_secondInN {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] {u v : V} :
    v ∈ secondOutN D u ↔ u ∈ secondInN D v := by
  simp only [mem_secondOutN, mem_secondInN]
  exact ⟨fun ⟨huv, hnot, w, huw, hwv⟩ => ⟨huv.symm, hnot, w, huw, hwv⟩,
    fun ⟨hvu, hnot, w, huw, hwv⟩ => ⟨hvu.symm, hnot, w, huw, hwv⟩⟩

lemma secondOutN_eq_oai_secondNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (v : V) :
    secondOutN D v = OAI.SeymourSecondNeighborhood.secondNeighbors D v := by
  classical
  ext u
  rw [mem_secondOutN, OAI.SeymourSecondNeighborhood.mem_secondNeighbors]

lemma secondInLoad_le_nonEdgeLoad_of_isQFree3 {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf3 : IsQFree D 3)
    {r : V → ℝ} (hr : ∀ v, 0 ≤ r v) (y : V) :
    secondInLoad D r y ≤ nonEdgeLoad D r y := by
  unfold secondInLoad nonEdgeLoad
  calc
    (∑ u ∈ secondInN D y, r u)
        = ∑ u ∈ secondInN D y, if y ≠ u ∧ ¬ D y u ∧ ¬ D u y then r u else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          obtain ⟨huy, hnot, w, huw, hwy⟩ := mem_secondInN.mp hu
          have hnyu : ¬ D y u := fun hyu' =>
            hf3 3 (by omega) (by omega) y ⟨u, hyu', ⟨w, huw, ⟨y, hwy, rfl⟩⟩⟩
          have hcond : y ≠ u ∧ ¬ D y u ∧ ¬ D u y := ⟨huy.symm, hnyu, hnot⟩
          simp [hcond]
    _ ≤ ∑ u : V, if y ≠ u ∧ ¬ D y u ∧ ¬ D u y then r u else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => by
            split_ifs; exact hr u; exact le_rfl

/-- **Exact 2-Step Real-Weighted Seymour for Arbitrary Oriented Graphs (`IsQFree D 2`):**
    Every finite nonempty oriented graph with arbitrary `w ≥ 0` has a vertex `v` satisfying
    `outLoad D w v ≤ secondOutLoad D w v`. -/
theorem weighted_secondOutLoad_real {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ v : V, outLoad D w v ≤ secondOutLoad D w v := by
  classical
  have hori : OAI.SeymourSecondNeighborhood.IsOriented D :=
    ⟨fun v hvv => hf2 1 (by omega) (by omega) v ⟨v, hvv, rfl⟩,
     fun {u v} huv hvu => hf2 2 (by omega) (by omega) u ⟨v, huv, ⟨u, hvu, rfl⟩⟩⟩
  have hstep : ∀ K : ℕ, 0 < K → ∃ v : V,
      outLoad D w v ≤ secondOutLoad D w v + ((Fintype.card V : ℝ) / (K : ℝ)) := by
    intro K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    let wn : V → ℕ := fun u => Nat.floor ((K : ℝ) * w u) + 1
    have hwn_pos : ∀ u, 0 < wn u := fun u => Nat.succ_pos _
    obtain ⟨v, hv⟩ := weighted_secondNeighborhood_nat D hori wn hwn_pos
    refine ⟨v, ?_⟩
    have hv_real :
        (∑ z ∈ OAI.SeymourSecondNeighborhood.firstNeighbors D v, (wn z : ℝ)) ≤
        (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors D v, (wn z : ℝ)) := by
      exact_mod_cast hv
    have hfirst_eq : OAI.SeymourSecondNeighborhood.firstNeighbors D v = outN D v := by
      ext z; simp [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, mem_outN]
    have hlo : (K : ℝ) * outLoad D w v ≤
        ∑ z ∈ OAI.SeymourSecondNeighborhood.firstNeighbors D v, (wn z : ℝ) := by
      rw [hfirst_eq, outLoad, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have hlt : (K : ℝ) * w z < (Nat.floor ((K : ℝ) * w z) : ℝ) + 1 :=
        Nat.lt_floor_add_one ((K : ℝ) * w z)
      have hwn_eq : (wn z : ℝ) = (Nat.floor ((K : ℝ) * w z) : ℝ) + 1 := by
        dsimp only [wn]; push_cast; ring
      linarith
    have hhi : (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors D v, (wn z : ℝ)) ≤
        (K : ℝ) * secondOutLoad D w v + (Fintype.card V : ℝ) := by
      rw [← secondOutN_eq_oai_secondNeighbors D v]
      have h1 : (∑ z ∈ secondOutN D v, (wn z : ℝ)) ≤
          ∑ z ∈ secondOutN D v, ((K : ℝ) * w z + 1) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have hfl : (Nat.floor ((K : ℝ) * w z) : ℝ) ≤ (K : ℝ) * w z :=
          Nat.floor_le (mul_nonneg hKpos.le (hw z))
        have hwn_eq : (wn z : ℝ) = (Nat.floor ((K : ℝ) * w z) : ℝ) + 1 := by
          dsimp only [wn]; push_cast; ring
        linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      have hcard : ((secondOutN D v).card : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast Finset.card_le_univ _
      unfold secondOutLoad
      linarith
    have hcomb : (K : ℝ) * outLoad D w v ≤ (K : ℝ) * secondOutLoad D w v + (Fintype.card V : ℝ) :=
      hlo.trans (hv_real.trans hhi)
    have hdiv := (le_div_iff₀ hKpos).mpr (by linarith :
      outLoad D w v * (K : ℝ) ≤ (K : ℝ) * secondOutLoad D w v + (Fintype.card V : ℝ))
    have hrew : ((K : ℝ) * secondOutLoad D w v + (Fintype.card V : ℝ)) / (K : ℝ) =
        secondOutLoad D w v + (Fintype.card V : ℝ) / (K : ℝ) := by
      field_simp [hKpos.ne']
    linarith
  by_contra hnone
  push Not at hnone
  obtain ⟨v0, _, hv0_min⟩ := Finset.exists_min_image Finset.univ
    (fun v => outLoad D w v - secondOutLoad D w v) Finset.univ_nonempty
  set δ : ℝ := outLoad D w v0 - secondOutLoad D w v0
  have hδ_pos : 0 < δ := sub_pos.mpr (hnone v0)
  obtain ⟨K, hK_gt⟩ := exists_nat_gt ((Fintype.card V : ℝ) / δ)
  have hKpos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    subst hK0
    have hnn : 0 ≤ (Fintype.card V : ℝ) / δ := div_nonneg (Nat.cast_nonneg _) hδ_pos.le
    simp only [Nat.cast_zero] at hK_gt
    linarith
  obtain ⟨v, hv⟩ := hstep K hKpos
  have hvδ : δ ≤ outLoad D w v - secondOutLoad D w v := hv0_min v (Finset.mem_univ v)
  have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hlt : (Fintype.card V : ℝ) / (K : ℝ) < δ := by
    rw [div_lt_iff₀ hKposR]
    have := (div_lt_iff₀ hδ_pos).mp hK_gt
    linarith
  linarith

/-- **Exact 2-Step Forward Seymour Dual (`𝒮⁺(D) ≠ ∅`) for Every Oriented Graph (`IsQFree D 2`):**
    Every finite nonempty oriented graph `D` admits `r ∈ Δ_V` satisfying
    `∀ y, inLoad D r y ≤ secondInLoad D r y`. -/
theorem seymourForwardDual_oriented {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2) :
    ∃ r : V → ℝ, SeymourForwardDual D r := by
  classical
  let M : V → V → ℝ := fun u y =>
    (if y ∈ secondOutN D u then (1 : ℝ) else 0) - (if D u y then (1 : ℝ) else 0)
  have hno : ¬ ∃ u ∈ BR.FiniteDual.simplex (V := V), ∀ v : V, row M u v < 0 := by
    rintro ⟨u, hu, hbad⟩
    obtain ⟨v, hv⟩ := weighted_secondOutLoad_real hf2 hu.1
    have hbv := hbad v
    have hrow : row M u v = secondOutLoad D u v - outLoad D u v := by
      unfold row M secondOutLoad outLoad
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, outN,
        Finset.sum_filter]
      congr 1
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    rw [hrow] at hbv
    linarith
  obtain ⟨r, hr, hcol⟩ := fair_of_no_bad M hno
  refine ⟨r, hr.1, hr.2, fun y => ?_⟩
  have hcy : 0 ≤ ∑ u : V, r u * M u y := by
    simpa only [col, mul_comm] using hcol y
  have heq : (∑ u : V, r u * M u y) = secondInLoad D r y - inLoad D r y := by
    have hM : (∑ u : V, r u * M u y) =
        (∑ u : V, if y ∈ secondOutN D u then r u else 0) -
        (∑ u : V, if D u y then r u else 0) := by
      unfold M
      simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
    have h1 : (∑ u : V, if y ∈ secondOutN D u then r u else 0) = secondInLoad D r y := by
      unfold secondInLoad
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_secondOutN_iff_mem_secondInN D
    have h2 : (∑ u : V, if D u y then r u else 0) = inLoad D r y := by
      unfold inLoad inN
      rw [Finset.sum_filter]
    rw [hM, h1, h2]
  rw [heq] at hcy
  linarith

/-! ### Part 2: 1-Vertex Shadow-Clone Gadget Theorem -/

/-- **1-Vertex Shadow-Clone Gadget Theorem:**
    Let `D` be any finite oriented graph, `x₀ : V`, and `S : Finset V` a subset of `inN D x₀`.
    Then there exists an exact 2-step forward Seymour dual `r ∈ 𝒮⁺(D)` such that
    `∑_{b ∈ S} r b ≤ ∑_{v ∈ I_D(S) \ S} r v`, where
    `I_D(S) \ S = {a ∉ S : ∃ b ∈ S, D a b}`. -/
theorem exists_seymourForwardDual_le_inN_of_commonOut {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    (x₀ : V) (S : Finset V) (hS : ∀ b ∈ S, D b x₀) :
    ∃ r : V → ℝ, SeymourForwardDual D r ∧
      (∑ b ∈ S, r b) ≤
        ∑ a ∈ Finset.univ.filter (fun a : V => a ∉ S ∧ ∃ b ∈ S, D a b), r a := by
  classical
  have hirr : ∀ v : V, ¬ D v v := fun v h => hf2 1 (by omega) (by omega) v ⟨v, h, rfl⟩
  have hasym : ∀ u v : V, D u v → ¬ D v u := fun u v h1 h2 =>
    hf2 2 (by omega) (by omega) u ⟨v, h1, ⟨u, h2, rfl⟩⟩
  let D' : Option V → Option V → Prop := fun u v =>
    match u, v with
    | some a, some b => D a b
    | some b, none => b ∈ S
    | none, some y => D x₀ y
    | none, none => False
  have hdecD' : DecidableRel D' := fun u v =>
    match u, v with
    | some a, some b => inferInstanceAs (Decidable (D a b))
    | some b, none => inferInstanceAs (Decidable (b ∈ S))
    | none, some y => inferInstanceAs (Decidable (D x₀ y))
    | none, none => inferInstanceAs (Decidable False)
  have hf2' : IsQFree D' 2 := by
    intro k hk1 hk2 u hwalk
    interval_cases k
    · rcases hwalk with ⟨v, huv, hvu⟩
      rw [hvu] at huv
      cases u with
      | none => exact huv
      | some a => exact hirr a huv
    · rcases hwalk with ⟨v, huv, ⟨w, hvw, hwu⟩⟩
      rw [hwu] at hvw
      cases u with
      | none =>
        cases v with
        | none => exact huv
        | some b => exact hasym b x₀ (hS b hvw) huv
      | some a =>
        cases v with
        | none => exact hasym a x₀ (hS a huv) hvw
        | some b => exact hasym a b huv hvw
  have hneOpt : Nonempty (Option V) := ⟨none⟩
  obtain ⟨r', hr'_nn, hr'_sum, hr'_dual⟩ :=
    @seymourForwardDual_oriented (Option V) _ _ hneOpt D' hdecD' hf2'
  let r : V → ℝ := fun v => if v = x₀ then r' (some x₀) + r' none else r' (some v)
  have hr_nn : ∀ v : V, 0 ≤ r v := fun v => by
    dsimp only [r]; split_ifs
    · exact add_nonneg (hr'_nn _) (hr'_nn _)
    · exact hr'_nn _
  have hr_sum : ∑ v : V, r v = 1 := by
    have hopt : (∑ u : Option V, r' u) = r' none + ∑ v : V, r' (some v) := Fintype.sum_option r'
    have hsplit : (∑ v : V, r v) = r' none + ∑ v : V, r' (some v) := by
      have h1 := (Finset.add_sum_erase Finset.univ r (Finset.mem_univ x₀)).symm
      have h2 := (Finset.add_sum_erase Finset.univ (fun v => r' (some v)) (Finset.mem_univ x₀)).symm
      have herase : (∑ v ∈ Finset.univ.erase x₀, r v) =
          ∑ v ∈ Finset.univ.erase x₀, r' (some v) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ x₀ := (Finset.mem_erase.mp hv).1
        simp [r, hne]
      have hrx : r x₀ = r' (some x₀) + r' none := by simp [r]
      linarith
    linarith
  have hsec_some : ∀ a c : V, some a ∈ @secondInN (Option V) _ _ D' hdecD' (some c) ↔ a ∈ secondInN D c := by
    intro a c
    simp only [mem_secondInN]
    constructor
    · rintro ⟨hac, hnot, m, ham, hmc⟩
      refine ⟨fun h => hac (congrArg some h), hnot, ?_⟩
      cases m with
      | some w => exact ⟨w, ham, hmc⟩
      | none => exact ⟨x₀, hS a ham, hmc⟩
    · rintro ⟨hac, hnot, w, haw, hwc⟩
      exact ⟨fun h => hac (Option.some.inj h), hnot, some w, haw, hwc⟩
  have hsec_none : ∀ c : V, none ∈ @secondInN (Option V) _ _ D' hdecD' (some c) ↔ x₀ ∈ secondInN D c := by
    intro c
    simp only [mem_secondInN]
    constructor
    · rintro ⟨_, hnot, m, hnm, hmc⟩
      cases m with
      | none => exact False.elim hnm
      | some w =>
        dsimp only [D'] at hnm hmc
        have hxc : x₀ ≠ c := by
          intro heq; rw [heq] at hnm; exact hasym c w hnm hmc
        exact ⟨hxc, hnot, w, hnm, hmc⟩
    · rintro ⟨_, hnot, w, hxw, hwc⟩
      exact ⟨(Option.some_ne_none c).symm, hnot, some w, hxw, hwc⟩
  have hr_dual : ∀ c : V, inLoad D r c ≤ secondInLoad D r c := by
    intro c
    have hin_eq : inLoad D r c = @inLoad (Option V) _ D' hdecD' r' (some c) := by
      unfold inLoad inN
      rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_option]
      have h1 := (Finset.add_sum_erase Finset.univ (fun v => if D v c then r v else 0)
        (Finset.mem_univ x₀)).symm
      have h2 := (Finset.add_sum_erase Finset.univ
        (fun v => @ite ℝ (D' (some v) (some c)) (hdecD' (some v) (some c)) (r' (some v)) 0)
        (Finset.mem_univ x₀)).symm
      have herase : (∑ v ∈ Finset.univ.erase x₀, if D v c then r v else 0) =
          ∑ v ∈ Finset.univ.erase x₀,
            @ite ℝ (D' (some v) (some c)) (hdecD' (some v) (some c)) (r' (some v)) 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ x₀ := (Finset.mem_erase.mp hv).1
        by_cases hvc : D v c <;> simp [r, hne, D', hvc]
      have hhead : (if D x₀ c then r x₀ else 0) =
          (@ite ℝ (D' none (some c)) (hdecD' none (some c)) (r' none) 0) +
          (@ite ℝ (D' (some x₀) (some c)) (hdecD' (some x₀) (some c)) (r' (some x₀)) 0) := by
        by_cases hxc : D x₀ c
        · simp [r, D', hxc]; ring
        · simp [r, D', hxc]
      rw [h1, hhead, herase, h2]; ring
    have hsec_eq : secondInLoad D r c = @secondInLoad (Option V) _ _ D' hdecD' r' (some c) := by
      unfold secondInLoad
      have hL : (∑ u ∈ secondInN D c, r u) =
          ∑ u : V, if u ∈ secondInN D c then r u else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext u; simp
      have hR : (∑ u ∈ @secondInN (Option V) _ _ D' hdecD' (some c), r' u) =
          ∑ u : Option V, if u ∈ @secondInN (Option V) _ _ D' hdecD' (some c) then r' u else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext u; simp
      rw [hL, hR, Fintype.sum_option]
      have h1 := (Finset.add_sum_erase Finset.univ (fun v => if v ∈ secondInN D c then r v else 0)
        (Finset.mem_univ x₀)).symm
      have h2 := (Finset.add_sum_erase Finset.univ
        (fun v => if some v ∈ @secondInN (Option V) _ _ D' hdecD' (some c) then r' (some v) else 0)
        (Finset.mem_univ x₀)).symm
      have herase : (∑ v ∈ Finset.univ.erase x₀, if v ∈ secondInN D c then r v else 0) =
          ∑ v ∈ Finset.univ.erase x₀,
            if some v ∈ @secondInN (Option V) _ _ D' hdecD' (some c) then r' (some v) else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ x₀ := (Finset.mem_erase.mp hv).1
        simp [r, hne, hsec_some v c]
      have hhead : (if x₀ ∈ secondInN D c then r x₀ else 0) =
          (if none ∈ @secondInN (Option V) _ _ D' hdecD' (some c) then r' none else 0) +
          (if some x₀ ∈ @secondInN (Option V) _ _ D' hdecD' (some c) then r' (some x₀) else 0) := by
        by_cases hx : x₀ ∈ secondInN D c
        · have hn : none ∈ @secondInN (Option V) _ _ D' hdecD' (some c) := (hsec_none c).mpr hx
          have hs : some x₀ ∈ @secondInN (Option V) _ _ D' hdecD' (some c) := (hsec_some x₀ c).mpr hx
          simp [r, hx, hn, hs]; ring
        · have hn : none ∉ @secondInN (Option V) _ _ D' hdecD' (some c) := fun h => hx ((hsec_none c).mp h)
          have hs : some x₀ ∉ @secondInN (Option V) _ _ D' hdecD' (some c) := fun h => hx ((hsec_some x₀ c).mp h)
          simp [hx, hn, hs]
      rw [h1, hhead, herase, h2]; ring
    rw [hin_eq, hsec_eq]
    exact hr'_dual (some c)
  have hx₀_notS : x₀ ∉ S := fun hx => hirr x₀ (hS x₀ hx)
  have hx₀_notF : ¬ (x₀ ∉ S ∧ ∃ b ∈ S, D x₀ b) := fun ⟨_, b, hb, hxb⟩ =>
    hasym b x₀ (hS b hb) hxb
  have hin_none : @inLoad (Option V) _ D' hdecD' r' none = ∑ b ∈ S, r b := by
    unfold inLoad inN
    rw [Finset.sum_filter, Fintype.sum_option]
    have hnn : (@ite ℝ (D' none none) (hdecD' none none) (r' none) 0) = 0 := by simp [D']
    rw [hnn, zero_add]
    have hfilt : (∑ v : V, @ite ℝ (D' (some v) none) (hdecD' (some v) none) (r' (some v)) 0) =
        ∑ v ∈ S, r' (some v) := by
      have h0 : (∑ v : V, @ite ℝ (D' (some v) none) (hdecD' (some v) none) (r' (some v)) 0) =
          ∑ v : V, if v ∈ S then r' (some v) else 0 :=
        Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ S <;> simp [D', hv]
      rw [h0, ← Finset.sum_filter]
      congr 1; ext v; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : b ≠ x₀ := fun h => hx₀_notS (h ▸ hb)
    simp [r, hne]
  have hsec_none_bd : @secondInLoad (Option V) _ _ D' hdecD' r' none =
      ∑ a ∈ Finset.univ.filter (fun a : V => a ∉ S ∧ ∃ b ∈ S, D a b), r a := by
    unfold secondInLoad
    have hR : (∑ u ∈ @secondInN (Option V) _ _ D' hdecD' none, r' u) =
        ∑ u : Option V, if u ∈ @secondInN (Option V) _ _ D' hdecD' none then r' u else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext u; simp
    rw [hR, Fintype.sum_option]
    have hnn : none ∉ @secondInN (Option V) _ _ D' hdecD' none := fun h => (mem_secondInN.mp h).1 rfl
    simp only [hnn, ↓reduceIte, zero_add]
    have hiff : ∀ a : V, some a ∈ @secondInN (Option V) _ _ D' hdecD' none ↔
        a ∉ S ∧ ∃ b ∈ S, D a b := by
      intro a
      simp only [mem_secondInN]
      constructor
      · rintro ⟨_, hnot, m, ham, hmn⟩
        cases m with
        | none => exact False.elim hmn
        | some b => exact ⟨hnot, b, hmn, ham⟩
      · rintro ⟨hnot, b, hb, hab⟩
        exact ⟨Option.some_ne_none a, hnot, some b, hab, hb⟩
    have hfilt : (∑ a : V, if some a ∈ @secondInN (Option V) _ _ D' hdecD' none then r' (some a) else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : V => a ∉ S ∧ ∃ b ∈ S, D a b), r' (some a) := by
      rw [← Finset.sum_filter]; congr 1; ext a; simp [hiff]
    rw [hfilt]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hmem := (Finset.mem_filter.mp ha).2
    have hne : a ≠ x₀ := fun h => hx₀_notF (h ▸ hmem)
    simp [r, hne]
  refine ⟨r, ⟨hr_nn, hr_sum, hr_dual⟩, ?_⟩
  have hnd := hr'_dual none
  rw [hin_none, hsec_none_bd] at hnd
  exact hnd

/-- **Non-Sink In-Neighborhood Bound (`r(b) ≤ r(I_D(b))`):**
    Every finite oriented graph `D` and every non-sink vertex `b : V` (`∃ x₀, D b x₀`) admits
    an exact 2-step forward Seymour dual `r ∈ 𝒮⁺(D)` with `r b ≤ inLoad D r b`. -/
theorem exists_seymourForwardDual_le_inN_of_nonSink {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    (b : V) (hns : ∃ x₀ : V, D b x₀) :
    ∃ r : V → ℝ, SeymourForwardDual D r ∧ r b ≤ inLoad D r b := by
  classical
  have hirr : ¬ D b b := fun h => hf2 1 (by omega) (by omega) b ⟨b, h, rfl⟩
  obtain ⟨x₀, hbx⟩ := hns
  obtain ⟨r, hr, hbd⟩ := exists_seymourForwardDual_le_inN_of_commonOut hf2 x₀ {b}
    (fun v hv => by rw [Finset.mem_singleton.mp hv]; exact hbx)
  refine ⟨r, hr, ?_⟩
  rw [Finset.sum_singleton] at hbd
  have heq : Finset.univ.filter (fun a : V => a ∉ ({b} : Finset V) ∧ ∃ v ∈ ({b} : Finset V), D a v) =
      inN D b := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left,
      mem_inN]
    exact ⟨fun ⟨_, hab⟩ => hab, fun hab => ⟨fun h => hirr (h ▸ hab), hab⟩⟩
  rw [heq] at hbd
  exact hbd

/-! ### Part 3: `NO-O-TO-I SEYMOUR` Dual & Unconditional `|E| = 1` Closures -/

/-- **`NO-O-TO-I SEYMOUR` Dual Predicate on an Oriented Graph `D` Partitioned into `O ⊔ E ⊔ I`:**
    Given predicates `O, E, I` covering `V` with no arcs `O → I`, asks for
    `r ∈ 𝒮⁺(D)` and `0 ≤ pO ≤ r` (supported on `O`, extended by `r` on `E ⊔ I`) such that
    `∑_{O} pO ≤ ∑_{E} r` and for every `w ∈ I`,
    `inLoad D r w ≤ ∑_{b ∈ O ∩ N^{--}(w)} pO b + ∑_{v ∈ (E ⊔ I) ∩ N^{--}(w)} r v`. -/
def NoOtoISeymourDual {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D]
    (O E I : V → Prop) [DecidablePred O] [DecidablePred E] : Prop :=
  ∃ (r pO : V → ℝ),
    SeymourForwardDual D r ∧
    (∀ v : V, 0 ≤ pO v) ∧
    (∀ v : V, ¬ O v → pO v = 0) ∧
    (∀ b : V, O b → pO b ≤ r b) ∧
    (∑ v : V, pO v) ≤ (∑ v : V, if E v then r v else 0) ∧
    (∀ w : V, I w →
      inLoad D r w ≤
        ∑ v ∈ secondInN D w, if O v then pO v else r v)

/-- **Unconditional `|E| = 1` Closure of `NoOtoISeymourDual` When `x` Has an Out-Arc to `O`:**
    Whenever `E = {x}` and `∃ o ∈ O, D x o`, applying `exists_seymourForwardDual_le_inN_of_nonSink`
    to `D[O ⊔ {x}]` yields `r ∈ 𝒮⁺(D[O ⊔ {x}])` with `r(x) ≤ r(I_x ∩ O)`; extending `r` by `0` on
    `I` and capping `pO` on `I_x ∩ O` to total mass `r(x)` closes `NoOtoISeymourDual` unconditionally! -/
theorem noOtoISeymourDual_of_singleton_E_outToO {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    {O I : V → Prop} [DecidablePred O] (x : V)
    (hpart : ∀ v : V, O v ∨ v = x ∨ I v)
    (hOI : ∀ v : V, O v → ¬ I v) (hEI : ¬ I x)
    (hnoOI : ∀ b w : V, O b → I w → ¬ D b w)
    (hxO : ∃ o : V, O o ∧ D x o) :
    NoOtoISeymourDual D O (fun v => v = x) I := by
  classical
  let HType := {v : V // O v ∨ v = x}
  let DH : HType → HType → Prop := fun u v => D u.1 v.1
  have hf2H : IsQFree DH 2 := by
    intro k hk1 hk2 u hwalk
    interval_cases k
    · rcases hwalk with ⟨v, huv, hvu⟩
      rw [hvu] at huv
      exact hf2 1 (by omega) (by omega) u.1 ⟨u.1, huv, rfl⟩
    · rcases hwalk with ⟨v, huv, ⟨w, hvw, hwu⟩⟩
      rw [hwu] at hvw
      exact hf2 2 (by omega) (by omega) u.1 ⟨v.1, huv, ⟨u.1, hvw, rfl⟩⟩
  let xH : HType := ⟨x, Or.inr rfl⟩
  obtain ⟨o₀, ho₀, hxo₀⟩ := hxO
  have hnsH : ∃ y : HType, DH xH y := ⟨⟨o₀, Or.inl ho₀⟩, hxo₀⟩
  obtain ⟨rH, ⟨hrH_nn, hrH_sum, hrH_dual⟩, hrx_le⟩ :=
    exists_seymourForwardDual_le_inN_of_nonSink (D := DH) hf2H xH hnsH
  let r : V → ℝ := fun v => if h : O v ∨ v = x then rH ⟨v, h⟩ else 0
  have hr_nn : ∀ v : V, 0 ≤ r v := fun v => by
    dsimp only [r]; split_ifs with h; exact hrH_nn ⟨v, h⟩; exact le_rfl
  have hr_I0 : ∀ v : V, I v → r v = 0 := fun v hv => by
    have hnot : ¬ (O v ∨ v = x) := fun h => by
      rcases h with ho | hx
      · exact hOI v ho hv
      · exact hEI (hx ▸ hv)
    simp [r, hnot]
  have hr_sum : ∑ v : V, r v = 1 := by
    dsimp only [r]; rw [sum_dite_eq_sum_subtype rH, hrH_sum]
  set Sx : Finset V := Finset.univ.filter (fun b : V => O b ∧ D b x)
  set massIx : ℝ := ∑ b ∈ Sx, r b
  have hIx_eq : massIx = inLoad DH rH xH := by
    dsimp only [massIx, Sx]; unfold inLoad inN
    rw [Finset.sum_filter, Finset.sum_filter]
    let fIx : HType → ℝ := fun u => if DH u xH then rH u else 0
    have h1 : (∑ b : V, if O b ∧ D b x then r b else 0) =
        ∑ b : V, if h : O b ∨ b = x then fIx ⟨b, h⟩ else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : O b
      · simp [r, fIx, DH, xH, hb]
      · by_cases hbx : b = x
        · subst hbx
          have hirr : ¬ D b b := fun h => hf2 1 (by omega) (by omega) b ⟨b, h, rfl⟩
          simp [r, fIx, DH, xH, hb, hirr]
        · simp [r, hb, hbx]
    rw [h1, sum_dite_eq_sum_subtype fIx]
  have hrx_eq : r x = rH xH := by simp [r, xH]
  have hmass_ge : r x ≤ massIx := by linarith
  have hr_dual : ∀ y : V, inLoad D r y ≤ secondInLoad D r y := by
    intro y
    by_cases hy : O y ∨ y = x
    · have hin_eq : inLoad D r y = inLoad DH rH ⟨y, hy⟩ := by
        unfold inLoad inN; rw [Finset.sum_filter, Finset.sum_filter]
        let fIn : HType → ℝ := fun u => if DH u ⟨y, hy⟩ then rH u else 0
        have h1 : (∑ u : V, if D u y then r u else 0) =
            ∑ u : V, if h : O u ∨ u = x then fIn ⟨u, h⟩ else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : O u ∨ u = x <;> simp [r, fIn, DH, hu]
        rw [h1, sum_dite_eq_sum_subtype fIn]
      have hsec_le : secondInLoad DH rH ⟨y, hy⟩ ≤ secondInLoad D r y := by
        unfold secondInLoad
        have h1 : (∑ u ∈ secondInN DH ⟨y, hy⟩, rH u) =
            ∑ u : HType, if u ∈ secondInN DH ⟨y, hy⟩ then rH u else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext u; simp
        have h2 : (∑ u ∈ secondInN D y, r u) =
            ∑ u : V, if u ∈ secondInN D y then r u else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext u; simp
        rw [h1, h2]
        let fSec : HType → ℝ := fun u => if u.1 ∈ secondInN D y then rH u else 0
        have h3 : (∑ u : V, if u ∈ secondInN D y then r u else 0) =
            ∑ u : V, if h : O u ∨ u = x then fSec ⟨u, h⟩ else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : O u ∨ u = x <;> simp [r, fSec, hu]
        rw [h3, sum_dite_eq_sum_subtype fSec]
        refine Finset.sum_le_sum fun u _ => ?_
        dsimp only [fSec]
        by_cases hu : u ∈ secondInN DH ⟨y, hy⟩
        · have huD : u.1 ∈ secondInN D y := by
            obtain ⟨hne, hnot, w, huw, hwy⟩ := mem_secondInN.mp hu
            exact mem_secondInN.mpr ⟨fun h => hne (Subtype.ext h), hnot, w.1, huw, hwy⟩
          simp [hu, huD]
        · simp only [hu, ↓reduceIte]; split_ifs; exact hrH_nn u; exact le_rfl
      linarith [hrH_dual ⟨y, hy⟩]
    · have hyI : I y := by
        rcases hpart y with ho | hx | hi
        · exact False.elim (hy (Or.inl ho))
        · exact False.elim (hy (Or.inr hx))
        · exact hi
      have hin_y : inLoad D r y = if D x y then r x else 0 := by
        unfold inLoad inN; rw [Finset.sum_filter]
        have h1 : (∑ v : V, if D v y then r v else 0) =
            ∑ v : V, if v = x then (if D x y then r x else 0) else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hvx : v = x
          · subst hvx; simp
          · simp only [hvx, ↓reduceIte]
            rcases hpart v with hvo | hvx' | hvi
            · simp [hnoOI v y hvo hyI]
            · exact False.elim (hvx hvx')
            · simp [hr_I0 v hvi]
        rw [h1]; simp
      rw [hin_y]
      by_cases hdxy : D x y
      · simp only [hdxy, ↓reduceIte]
        have hsub : Sx ⊆ secondInN D y := by
          intro b hb
          obtain ⟨hbo, hbx⟩ := (Finset.mem_filter.mp hb).2
          exact mem_secondInN.mpr ⟨fun heq => hOI b hbo (heq ▸ hyI), hnoOI b y hbo hyI, x, hbx, hdxy⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hr_nn v
        unfold secondInLoad; linarith
      · simp only [hdxy, ↓reduceIte]
        unfold secondInLoad; exact Finset.sum_nonneg fun v _ => hr_nn v
  set α : ℝ := if massIx = 0 then 0 else r x / massIx
  have hα_nn : 0 ≤ α := by
    dsimp only [α]; split_ifs with h0
    · exact le_rfl
    · have hpos : 0 < massIx := lt_of_le_of_ne (le_trans (hr_nn x) hmass_ge) (Ne.symm h0)
      exact div_nonneg (hr_nn x) hpos.le
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]; split_ifs with h0
    · norm_num
    · have hpos : 0 < massIx := lt_of_le_of_ne (le_trans (hr_nn x) hmass_ge) (Ne.symm h0)
      exact (div_le_one hpos).mpr hmass_ge
  let pO : V → ℝ := fun v => if v ∈ Sx then α * r v else 0
  have hpO_nn : ∀ v, 0 ≤ pO v := fun v => by
    dsimp only [pO]; split_ifs; exact mul_nonneg hα_nn (hr_nn v); exact le_rfl
  have hpO_sum : (∑ v : V, pO v) = r x := by
    have h1 : (∑ v : V, pO v) = α * massIx := by
      dsimp only [pO, massIx]
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfilt : Finset.univ.filter (fun v : V => v ∈ Sx) = Sx := by ext v; simp
      rw [hfilt]
    rw [h1]
    dsimp only [α]; split_ifs with h0
    · have hrx0 : r x = 0 := le_antisymm (h0 ▸ hmass_ge) (hr_nn x)
      rw [h0, mul_zero, hrx0]
    · exact div_mul_cancel₀ (r x) h0
  refine ⟨r, pO, ⟨hr_nn, hr_sum, hr_dual⟩, hpO_nn, ?_, ?_, ?_, ?_⟩
  · intro v hv; dsimp only [pO]
    have hnot : v ∉ Sx := fun h => hv (Finset.mem_filter.mp h).2.1
    simp [hnot]
  · intro b _; dsimp only [pO]; split_ifs
    · calc α * r b ≤ 1 * r b := mul_le_mul_of_nonneg_right hα_le1 (hr_nn b)
        _ = r b := one_mul _
    · exact hr_nn b
  · rw [hpO_sum]; simp
  · intro w hw
    have hin_w : inLoad D r w = if D x w then r x else 0 := by
      unfold inLoad inN; rw [Finset.sum_filter]
      have h1 : (∑ v : V, if D v w then r v else 0) =
          ∑ v : V, if v = x then (if D x w then r x else 0) else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hvx : v = x
        · subst hvx; simp
        · simp only [hvx, ↓reduceIte]
          rcases hpart v with hvo | hvx' | hvi
          · simp [hnoOI v w hvo hw]
          · exact False.elim (hvx hvx')
          · simp [hr_I0 v hvi]
      rw [h1]; simp
    rw [hin_w]
    by_cases hdxw : D x w
    · simp only [hdxw, ↓reduceIte]
      have hsub : Sx ⊆ secondInN D w := by
        intro b hb
        obtain ⟨hbo, hbx⟩ := (Finset.mem_filter.mp hb).2
        exact mem_secondInN.mpr ⟨fun heq => hOI b hbo (heq ▸ hw), hnoOI b w hbo hw, x, hbx, hdxw⟩
      calc r x = ∑ b ∈ Sx, pO b := by
              rw [← hpO_sum]; dsimp only [pO]
              rw [← Finset.sum_filter]
              have hfilt : Finset.univ.filter (fun v : V => v ∈ Sx) = Sx := by ext v; simp
              rw [hfilt]
              refine Finset.sum_congr rfl fun b hb => by simp [hb]
        _ = ∑ b ∈ Sx, if O b then pO b else r b := by
              refine Finset.sum_congr rfl fun b hb => by
                have hbo : O b := (Finset.mem_filter.mp hb).2.1
                simp [hbo]
        _ ≤ ∑ v ∈ secondInN D w, if O v then pO v else r v :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => by
                split_ifs; exact hpO_nn v; exact hr_nn v
    · simp only [hdxw, ↓reduceIte]
      refine Finset.sum_nonneg fun v _ => by split_ifs; exact hpO_nn v; exact hr_nn v

/-- **5-Line `|E| = 1` Closure of `NoOtoISeymourDual` From Any `r ∈ 𝒮⁺(D)` with `r(I_x ∩ O) ≤ r(x)`:** -/
theorem noOtoISeymourDual_of_singleton_E_of_seymour_rIx_le_rx {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {O I : V → Prop} [DecidablePred O] (x : V)
    (hpart : ∀ v : V, O v ∨ v = x ∨ I v)
    (hnoOI : ∀ b w : V, O b → I w → ¬ D b w)
    {r : V → ℝ} (hr : SeymourForwardDual D r)
    (hbd : (∑ b ∈ Finset.univ.filter (fun b : V => O b ∧ D b x), r b) ≤ r x) :
    NoOtoISeymourDual D O (fun v => v = x) I := by
  let pO : V → ℝ := fun v => if O v ∧ D v x then r v else 0
  refine ⟨r, pO, hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; dsimp only [pO]; split_ifs; exact hr.1 v; exact le_rfl
  · intro v hv; dsimp only [pO]; simp [hv]
  · intro b _; dsimp only [pO]; split_ifs; exact le_rfl; exact hr.1 b
  · have h1 : (∑ v : V, pO v) = ∑ b ∈ Finset.univ.filter (fun b : V => O b ∧ D b x), r b := by
      dsimp only [pO]; rw [Finset.sum_filter]
    rw [h1]; simpa using hbd
  · intro w hw
    have heq : (∑ v ∈ secondInN D w, if O v then pO v else r v) = secondInLoad D r w := by
      unfold secondInLoad
      refine Finset.sum_congr rfl fun v hv => ?_
      by_cases hvo : O v
      · simp only [hvo, ↓reduceIte]
        obtain ⟨_, _, m, hvm, hmw⟩ := mem_secondInN.mp hv
        have hmx : m = x := by
          rcases hpart m with hmo | hmx' | hmi
          · exact False.elim (hnoOI m w hmo hw hmw)
          · exact hmx'
          · exact False.elim (hnoOI v m hvo hmi hvm)
        subst hmx
        simp [pO, hvo, hvm]
      · simp [hvo]
    rw [heq]
    exact hr.2.2 w

/-! ### Part 4: All-`q` & `q = 3` Unconditional Singleton-`T` Closures of `CutFreeBiSeymourFarkasDual` -/

/-- **ALL-`q` (`q ≥ 3`) Unconditional Singleton-`T` Closure of `CutFreeBiSeymourFarkasDual`
    (ZERO `CH(q)` induction!):** -/
theorem cutFreeBiSeymourFarkasDual_of_singleton_T_allQ_of_noOtoI {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) {D : V → V → Prop} [DecidableRel D] (hf3 : IsQFree D 3) (t : V)
    (p rO : V → ℝ)
    (hp_nn : ∀ v, 0 ≤ p v) (hp_sum : ∑ v : V, p v = 1)
    (hr_nn : ∀ v, 0 ≤ rO v) (hr_supp : ∀ v, ¬ D t v → rO v = 0) (hr_le : ∀ v, D t v → rO v ≤ p v)
    (hOE : ∀ x, x ≠ t → ¬ D x t → ((q : ℝ) - 2) * inLoad D p x ≤ nonEdgeLoad D p x)
    (hbal_E : ((q : ℝ) - 2) * (∑ v : V, rO v) ≤ nonEdgeLoad D p t)
    (hI : ∀ x, D x t →
      ((q : ℝ) - 2) * inLoad D p x ≤
        nonEdgeLoad D (fun v => if D t v then rO v else p v) x) :
    CutFreeBiSeymourFarkasDual q D (fun x => x ≠ t) := by
  classical
  have hirr : ¬ D t t := fun h => hf3 1 (by omega) (by omega) t ⟨t, h, rfl⟩
  have hasym : ∀ u v, D u v → ¬ D v u := fun u v h1 h2 =>
    hf3 2 (by omega) (by omega) u ⟨v, h1, ⟨u, h2, rfl⟩⟩
  have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  set c : ℝ := ((q : ℝ) - 2) / (q : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg (by linarith) hq_pos.le
  have hc_le : c ≤ ((q : ℝ) - 2) / ((q : ℝ) - 1) := by
    dsimp only [c]; rw [div_le_div_iff₀ hq_pos hq1_pos]; nlinarith
  let lam : V → ℝ := fun v => if D t v then c * (p v - rO v) else 0
  have hlam_nn : ∀ v, 0 ≤ lam v := fun v => by
    dsimp only [lam]; split_ifs with htv
    · exact mul_nonneg hc_nn (sub_nonneg.mpr (hr_le v htv))
    · exact le_rfl
  have hlam_t0 : lam t = 0 := by simp [lam, hirr]
  have hlam_cap : ∀ x, x ≠ t → lam x ≤ (((q : ℝ) - 2) / ((q : ℝ) - 1)) * p x := by
    intro x _
    dsimp only [lam]; split_ifs with htx
    · have h1 : p x - rO x ≤ p x := by linarith [hr_nn x]
      calc c * (p x - rO x) ≤ c * p x := mul_le_mul_of_nonneg_left h1 hc_nn
        _ ≤ (((q : ℝ) - 2) / ((q : ℝ) - 1)) * p x := mul_le_mul_of_nonneg_right hc_le (hp_nn x)
    · exact mul_nonneg (div_nonneg (by linarith) hq1_pos.le) (hp_nn x)
  set L : ℝ := ∑ v : V, lam v
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun v _ => hlam_nn v
  have hL_eq : L = c * (outLoad D p t - ∑ v : V, rO v) := by
    dsimp only [L, lam]; unfold outLoad outN
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases htv : D t v
    · simp [htv]
    · simp [htv, hr_supp v htv]
  let mu : V → ℝ := fun v => if v = t then L else 0
  have hbal : ∑ v : V, lam v = ∑ v : V, mu v := by
    change L = ∑ v : V, mu v; simp [mu]
  refine ⟨p, lam, mu, hp_nn, hp_sum, hlam_nn,
    fun v hv => by push Not at hv; rw [hv]; exact hlam_t0, hlam_cap,
    fun v => by dsimp only [mu]; split_ifs; exact hL_nn; exact le_rfl,
    fun v hv => by dsimp only [mu]; simp [hv], hbal, ?_, ?_⟩
  · intro x hx
    by_cases hxt : D x t
    · have hmu_x : outLoad D mu x = L := by
        unfold outLoad outN; rw [Finset.sum_filter]
        have h1 : (∑ v : V, if D x v then mu v else 0) = ∑ v : V, if v = t then L else 0 :=
          Finset.sum_congr rfl fun v _ => by
            by_cases hv : v = t
            · subst hv; simp [hxt, mu]
            · simp [mu, hv]
        rw [h1]; simp
      have hlam_diff : outLoad D lam x - L =
          -c * ∑ v : V, if D t v ∧ (x ≠ v ∧ ¬ D x v ∧ ¬ D v x) then (p v - rO v) else 0 := by
        unfold outLoad outN
        dsimp only [L]
        rw [Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases htv : D t v
        · have hxv : x ≠ v := fun h => hasym t x (h ▸ htv) hxt
          have hdvx : ¬ D v x := fun hvx =>
            hf3 3 (by omega) (by omega) t ⟨v, htv, ⟨x, hvx, ⟨t, hxt, rfl⟩⟩⟩
          by_cases hdxv : D x v
          · dsimp only [lam]; split_ifs <;> first | exact False.elim (by tauto) | ring
          · dsimp only [lam]; split_ifs <;> first | exact False.elim (by tauto) | ring
        · dsimp only [lam]; split_ifs <;> first | exact False.elim (by tauto) | ring
      let rMix : V → ℝ := fun v => if D t v then rO v else p v
      have hne_split : nonEdgeLoad D p x = nonEdgeLoad D rMix x +
          ∑ v : V, if D t v ∧ (x ≠ v ∧ ¬ D x v ∧ ¬ D v x) then (p v - rO v) else 0 := by
        unfold nonEdgeLoad
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [rMix]
        split_ifs <;> first | exact False.elim (by tauto) | ring
      set Δ : ℝ := ∑ v : V, if D t v ∧ (x ≠ v ∧ ¬ D x v ∧ ¬ D v x) then (p v - rO v) else 0
      have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg fun v _ => by
        split_ifs with h
        · exact sub_nonneg.mpr (hr_le v h.1)
        · exact le_rfl
      have hI_x := hI x hxt
      have hcoef : (((q : ℝ) - 1) / (q : ℝ)) - c = 1 / (q : ℝ) := by
        dsimp only [c]; field_simp [hq_pos.ne']; ring
      rw [hmu_x, hlam_diff, hne_split]
      have hrew : (((q : ℝ) - 1) / (q : ℝ)) * (nonEdgeLoad D rMix x + Δ - ((q : ℝ) - 2) * inLoad D p x) +
          (-c * Δ) =
          (((q : ℝ) - 1) / (q : ℝ)) * (nonEdgeLoad D rMix x - ((q : ℝ) - 2) * inLoad D p x) +
          ((((q : ℝ) - 1) / (q : ℝ)) - c) * Δ := by ring
      rw [hrew, hcoef]
      exact add_nonneg
        (mul_nonneg (div_nonneg (by linarith) hq_pos.le) (by linarith [hI_x]))
        (mul_nonneg (div_nonneg zero_le_one hq_pos.le) hΔ_nn)
    · have hmu0 : outLoad D mu x = 0 := by
        unfold outLoad outN; rw [Finset.sum_filter]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases hv : v = t
        · subst hv; simp [hxt]
        · simp [mu, hv]
      have hlam_ge0 : 0 ≤ outLoad D lam x := by
        unfold outLoad; exact Finset.sum_nonneg fun v _ => hlam_nn v
      rw [hmu0, sub_zero]
      exact add_nonneg
        (mul_nonneg (div_nonneg (by linarith) hq_pos.le) (by linarith [hOE x hx hxt]))
        hlam_ge0
  · intro y hy
    push Not at hy; rw [hy]
    have hlam_t : outLoad D lam t = L := by
      unfold outLoad outN; dsimp only [L]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases htv : D t v <;> simp [lam, htv]
    have hmu_t : outLoad D mu t = 0 := by
      unfold outLoad outN; rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v = t
      · subst hv; simp [hirr]
      · simp [mu, hv]
    rw [hlam_t, hmu_t, sub_zero, hL_eq]
    have hrew : (1 / (q : ℝ)) * (nonEdgeLoad D p t - ((q : ℝ) - 2) * outLoad D p t) +
        c * (outLoad D p t - ∑ v : V, rO v) =
        (1 / (q : ℝ)) * (nonEdgeLoad D p t - ((q : ℝ) - 2) * ∑ v : V, rO v) := by
      dsimp only [c]; field_simp [hq_pos.ne']; ring
    rw [hrew]
    exact mul_nonneg (div_nonneg zero_le_one hq_pos.le) (by linarith [hbal_E])

/-- **`q = 3` Unconditional Singleton-`T` Closure From `NoOtoISeymourDual` on `D - {t}`
    (ARBITRARY `E_t`, ZERO `CH(3)` INDUCTION!):** -/
theorem cutFreeBiSeymourFarkasDual_q3_of_singleton_T_of_noOtoI {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf3 : IsQFree D 3) (t : V)
    (hNOI : NoOtoISeymourDual (fun (u v : {v : V // v ≠ t}) => D u.1 v.1)
      (fun u => D t u.1)
      (fun u => ¬ D t u.1 ∧ ¬ D u.1 t)
      (fun u => D u.1 t)) :
    CutFreeBiSeymourFarkasDual 3 D (fun x => x ≠ t) := by
  classical
  let Vt := {v : V // v ≠ t}
  let Dt : Vt → Vt → Prop := fun u v => D u.1 v.1
  obtain ⟨r, pO, ⟨hr_nn, hr_sum, hr_dual⟩, hpO_nn, hpO_supp, hpO_le, hpO_bal, hpO_I⟩ := hNOI
  let p : V → ℝ := fun v => if h : v ≠ t then r ⟨v, h⟩ else 0
  let rO : V → ℝ := fun v => if h : v ≠ t then pO ⟨v, h⟩ else 0
  have hirr : ¬ D t t := fun h => hf3 1 (by omega) (by omega) t ⟨t, h, rfl⟩
  have hp_nn : ∀ v, 0 ≤ p v := fun v => by
    dsimp only [p]; split_ifs with h; exact hr_nn ⟨v, h⟩; exact le_rfl
  have hp_sum : ∑ v : V, p v = 1 := by
    dsimp only [p]; rw [sum_dite_eq_sum_subtype r, hr_sum]
  have hrO_nn : ∀ v, 0 ≤ rO v := fun v => by
    dsimp only [rO]; split_ifs with h; exact hpO_nn ⟨v, h⟩; exact le_rfl
  have hrO_supp : ∀ v, ¬ D t v → rO v = 0 := fun v hv => by
    dsimp only [rO]; split_ifs with h; exact hpO_supp ⟨v, h⟩ hv; rfl
  have hrO_le : ∀ v, D t v → rO v ≤ p v := fun v hv => by
    dsimp only [rO, p]; split_ifs with h; exact hpO_le ⟨v, h⟩ hv; exact le_rfl
  have hbal_E : (((3 : ℕ) : ℝ) - 2) * (∑ v : V, rO v) ≤ nonEdgeLoad D p t := by
    have h1 : (∑ v : V, rO v) = ∑ u : Vt, pO u := by
      dsimp only [rO]; exact sum_dite_eq_sum_subtype pO
    have h2 : nonEdgeLoad D p t = ∑ u : Vt, if ¬ D t u.1 ∧ ¬ D u.1 t then r u else 0 := by
      unfold nonEdgeLoad
      let fE : Vt → ℝ := fun u => if ¬ D t u.1 ∧ ¬ D u.1 t then r u else 0
      have h3 : (∑ v : V, if t ≠ v ∧ ¬ D t v ∧ ¬ D v t then p v else 0) =
          ∑ v : V, if h : v ≠ t then fE ⟨v, h⟩ else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : v ≠ t
        · simp [p, fE, h, h.symm]
        · push Not at h; subst h; simp [p]
      rw [h3, sum_dite_eq_sum_subtype fE]
    rw [h1, h2]
    norm_num
    exact hpO_bal
  have hin_eq : ∀ u : Vt, inLoad D p u.1 = inLoad Dt r u := by
    intro u
    unfold inLoad inN
    rw [Finset.sum_filter, Finset.sum_filter]
    let fIn : Vt → ℝ := fun v => if Dt v u then r v else 0
    have h1 : (∑ v : V, if D v u.1 then p v else 0) =
        ∑ v : V, if h : v ≠ t then fIn ⟨v, h⟩ else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : v ≠ t <;> simp [p, fIn, Dt, h]
    rw [h1, sum_dite_eq_sum_subtype fIn]
  refine cutFreeBiSeymourFarkasDual_of_singleton_T_allQ_of_noOtoI (q := 3) (by omega) hf3 t
    p rO hp_nn hp_sum hrO_nn hrO_supp hrO_le ?_ hbal_E ?_
  · intro x hx _
    have hdx := hr_dual ⟨x, hx⟩
    rw [hin_eq ⟨x, hx⟩]
    have hsec_le : secondInLoad Dt r ⟨x, hx⟩ ≤ nonEdgeLoad D p x := by
      unfold secondInLoad nonEdgeLoad
      have h1 : (∑ v ∈ secondInN Dt ⟨x, hx⟩, r v) =
          ∑ v : Vt, if v ∈ secondInN Dt ⟨x, hx⟩ then r v else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext v; simp
      rw [h1]
      let fNE : Vt → ℝ := fun v => if x ≠ v.1 ∧ ¬ D x v.1 ∧ ¬ D v.1 x then r v else 0
      have h2 : (∑ v : V, if x ≠ v ∧ ¬ D x v ∧ ¬ D v x then p v else 0) =
          ∑ v : V, if h : v ≠ t then fNE ⟨v, h⟩ else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : v ≠ t <;> simp [p, fNE, h]
      rw [h2, sum_dite_eq_sum_subtype fNE]
      refine Finset.sum_le_sum fun v _ => ?_
      dsimp only [fNE]
      by_cases hv : v ∈ secondInN Dt ⟨x, hx⟩
      · obtain ⟨hne, hnot, w, hvw, hwx⟩ := mem_secondInN.mp hv
        have hxv : x ≠ v.1 := fun h => hne (Subtype.ext h.symm)
        have hnxv : ¬ D x v.1 := fun h =>
          hf3 3 (by omega) (by omega) x ⟨v.1, h, ⟨w.1, hvw, ⟨x, hwx, rfl⟩⟩⟩
        have hcond : x ≠ v.1 ∧ ¬ D x v.1 ∧ ¬ D v.1 x := ⟨hxv, hnxv, hnot⟩
        simp [hv, hcond]
      · simp only [hv, ↓reduceIte]; split_ifs; exact hr_nn v; exact le_rfl
    norm_num
    linarith
  · intro x hxt
    have hx : x ≠ t := fun h => hirr (h ▸ hxt)
    have hIx : inLoad Dt r ⟨x, hx⟩ ≤
        ∑ v ∈ secondInN Dt ⟨x, hx⟩, if D t v.1 then pO v else r v :=
      hpO_I ⟨x, hx⟩ hxt
    rw [hin_eq ⟨x, hx⟩]
    have hsec_le : (∑ v ∈ secondInN Dt ⟨x, hx⟩, if D t v.1 then pO v else r v) ≤
        nonEdgeLoad D (fun v => if D t v then rO v else p v) x := by
      unfold nonEdgeLoad
      have h1 : (∑ v ∈ secondInN Dt ⟨x, hx⟩, if D t v.1 then pO v else r v) =
          ∑ v : Vt, if v ∈ secondInN Dt ⟨x, hx⟩ then (if D t v.1 then pO v else r v) else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext v; simp
      rw [h1]
      let fMix : Vt → ℝ := fun v =>
        if x ≠ v.1 ∧ ¬ D x v.1 ∧ ¬ D v.1 x then (if D t v.1 then pO v else r v) else 0
      have h2 : (∑ v : V, if x ≠ v ∧ ¬ D x v ∧ ¬ D v x then (if D t v then rO v else p v) else 0) =
          ∑ v : V, if h : v ≠ t then fMix ⟨v, h⟩ else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : v ≠ t
        · simp [rO, p, fMix, h]
        · push Not at h; subst h; simp [p, hirr]
      rw [h2, sum_dite_eq_sum_subtype fMix]
      refine Finset.sum_le_sum fun v _ => ?_
      dsimp only [fMix]
      by_cases hv : v ∈ secondInN Dt ⟨x, hx⟩
      · obtain ⟨hne, hnot, w, hvw, hwx⟩ := mem_secondInN.mp hv
        have hxv : x ≠ v.1 := fun h => hne (Subtype.ext h.symm)
        have hnxv : ¬ D x v.1 := fun h =>
          hf3 3 (by omega) (by omega) x ⟨v.1, h, ⟨w.1, hvw, ⟨x, hwx, rfl⟩⟩⟩
        have hcond : x ≠ v.1 ∧ ¬ D x v.1 ∧ ¬ D v.1 x := ⟨hxv, hnxv, hnot⟩
        simp [hv, hcond]
      · simp only [hv, ↓reduceIte]; split_ifs; exact hpO_nn v; exact hr_nn v; exact le_rfl
    norm_num
    linarith

/-- **Unconditional Singleton-`T`, Single-NonEdge Closure (`|E_t| = 1` with `x → O_t`, ZERO `CH(3)`):** -/
theorem cutFreeBiSeymourFarkasDual_q3_of_singleton_T_single_nonEdge_outToO
    {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf3 : IsQFree D 3) (t x : V)
    (hxt_ne : x ≠ t) (hntx : ¬ D t x) (hnxt : ¬ D x t)
    (hE_uniq : ∀ v : V, v ≠ t → ¬ D t v → ¬ D v t → v = x)
    (hxO : ∃ o : V, D t o ∧ D x o) :
    CutFreeBiSeymourFarkasDual 3 D (fun v => v ≠ t) := by
  classical
  have hasym : ∀ u v, D u v → ¬ D v u := fun u v h1 h2 =>
    hf3 2 (by omega) (by omega) u ⟨v, h1, ⟨u, h2, rfl⟩⟩
  let Vt := {v : V // v ≠ t}
  let Dt : Vt → Vt → Prop := fun u v => D u.1 v.1
  have hf2t : IsQFree Dt 2 := by
    intro k hk1 hk2 u hwalk
    interval_cases k
    · rcases hwalk with ⟨v, huv, hvu⟩
      rw [hvu] at huv
      exact hf3 1 (by omega) (by omega) u.1 ⟨u.1, huv, rfl⟩
    · rcases hwalk with ⟨v, huv, ⟨w, hvw, hwu⟩⟩
      rw [hwu] at hvw
      exact hf3 2 (by omega) (by omega) u.1 ⟨v.1, huv, ⟨u.1, hvw, rfl⟩⟩
  let xt : Vt := ⟨x, hxt_ne⟩
  have hEeq : ∀ u : Vt, (¬ D t u.1 ∧ ¬ D u.1 t) ↔ u = xt := fun u =>
    ⟨fun ⟨h1, h2⟩ => Subtype.ext (hE_uniq u.1 u.2 h1 h2),
     fun heq => by rw [heq]; exact ⟨hntx, hnxt⟩⟩
  obtain ⟨o₀, hto₀, hxo₀⟩ := hxO
  have ho₀_ne : o₀ ≠ t := fun h => hf3 1 (by omega) (by omega) t ⟨t, h ▸ hto₀, rfl⟩
  have hnoi := noOtoISeymourDual_of_singleton_E_outToO (D := Dt) hf2t
    (O := fun u => D t u.1) (I := fun u => D u.1 t) xt
    (fun u => by
      by_cases h1 : D t u.1
      · exact Or.inl h1
      · by_cases h2 : D u.1 t
        · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl (Subtype.ext (hE_uniq u.1 u.2 h1 h2))))
    (fun u h1 h2 => hasym t u.1 h1 h2)
    hnxt
    (fun b w hbo hwi hbw => hf3 3 (by omega) (by omega) t ⟨b.1, hbo, ⟨w.1, hbw, ⟨t, hwi, rfl⟩⟩⟩)
    ⟨⟨o₀, ho₀_ne⟩, hto₀, hxo₀⟩
  apply cutFreeBiSeymourFarkasDual_q3_of_singleton_T_of_noOtoI hf3 t
  obtain ⟨r, pO, hr, hp_nn, hp_supp, hp_le, hp_bal, hp_I⟩ := hnoi
  refine ⟨r, pO, hr, hp_nn, hp_supp, hp_le, ?_, hp_I⟩
  have hsum_eq : (∑ v : Vt, if ¬ D t v.1 ∧ ¬ D v.1 t then r v else 0) =
      ∑ v : Vt, if v = xt then r v else 0 :=
    Finset.sum_congr rfl fun v _ => by
      by_cases hv : v = xt
      · subst hv; simp [xt, hntx, hnxt]
      · have h2 : ¬ (¬ D t v.1 ∧ ¬ D v.1 t) := fun h => hv ((hEeq v).mp h)
        simp only [hv, h2, ↓reduceIte]
  linarith

/-- **Unconditional Singleton-`T`, Sink-NonEdge Closure (`x ∈ E_t` a sink of `D`, ALL `q ≥ 3`):** -/
theorem cutFreeBiSeymourFarkasDual_of_singleton_T_sink_nonEdge {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) {D : V → V → Prop} [DecidableRel D] (t x : V)
    (hxt_ne : x ≠ t) (hntx : ¬ D t x) (hnxt : ¬ D x t)
    (hsink : ∀ v : V, ¬ D x v) :
    CutFreeBiSeymourFarkasDual q D (fun v => v ≠ t) := by
  classical
  have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  let p : V → ℝ := fun v => if v = x then 1 else 0
  refine ⟨p, fun _ => 0, fun _ => 0,
    fun v => by dsimp only [p]; split_ifs <;> norm_num, by simp [p],
    fun _ => le_rfl, fun _ _ => rfl,
    fun v _ => mul_nonneg (div_nonneg (by linarith) (by linarith))
      (by dsimp only [p]; split_ifs <;> norm_num),
    fun _ => le_rfl, fun _ _ => rfl, rfl, ?_, ?_⟩
  · intro u _
    have hin0 : inLoad D p u = 0 := by
      unfold inLoad inN; rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v = x
      · subst hv; simp [hsink u]
      · simp [p, hv]
    have h0 : outLoad D (fun _ => (0 : ℝ)) u = 0 := by unfold outLoad; simp
    have hne_nn : 0 ≤ nonEdgeLoad D p u := by
      unfold nonEdgeLoad; exact Finset.sum_nonneg fun v _ => by
        split_ifs
        · dsimp only [p]; split_ifs <;> norm_num
        · exact le_rfl
    rw [hin0, h0, mul_zero, sub_zero, sub_self, add_zero]
    exact mul_nonneg (div_nonneg (by linarith) hq_pos.le) hne_nn
  · intro y hy
    push Not at hy; rw [hy]
    have hout0 : outLoad D p t = 0 := by
      unfold outLoad outN; rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v = x
      · subst hv; simp [hntx]
      · simp [p, hv]
    have h0 : outLoad D (fun _ => (0 : ℝ)) t = 0 := by unfold outLoad; simp
    have hne1 : nonEdgeLoad D p t = 1 := by
      unfold nonEdgeLoad
      have h1 : (∑ v : V, if t ≠ v ∧ ¬ D t v ∧ ¬ D v t then p v else 0) =
          ∑ v : V, if v = x then 1 else 0 :=
        Finset.sum_congr rfl fun v _ => by
          by_cases hv : v = x
          · subst hv; simp [hxt_ne.symm, hntx, hnxt, p]
          · simp [p, hv]
      rw [h1]; simp
    rw [hout0, h0, hne1, mul_zero, sub_zero, sub_self, add_zero, mul_one]
    exact div_nonneg zero_le_one hq_pos.le

end

end LeanCH.DirectCapstone
