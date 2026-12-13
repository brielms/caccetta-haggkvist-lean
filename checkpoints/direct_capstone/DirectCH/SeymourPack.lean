import checkpoints.direct_capstone.DirectCH.StarPlusGraph
import checkpoints.direct_capstone.DirectCH.PruningBlowup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # `SEYMOUR-PACK(q)`, Seymour–Fisher Losing Distributions, Weighted-Seymour KKT Laws, and Cut-Price Stochastic Dominance

This module packages four unconditional structural advances connecting our two main routes to full
Caccetta–Häggkvist (`StarPlusGraph` / `QuadOneVec` and `CrossCut` / `CutPrices`):

1. **Real-Weighted Seymour & Unconditional Seymour–Fisher Losing Distributions**
   (`weighted_secondNeighborhood_real`, `seymourFisher_forward`, `seymourFisher_reverse`):
   Lifts `PruningBlowup.weighted_secondNeighborhood_nat` to arbitrary real weights `w : V → ℝ`
   (`w ≥ 0`), and deduces via `BR.FiniteDual.fair_of_no_bad` that on every nonempty 3-free digraph
   `D`, both the forward Seymour–Fisher polytope `𝒮⁺(D) = {y ∈ Δ_V : Aᵀ y ≤ E y}` and the reverse
   polytope `𝒮⁻(D) = {y ∈ Δ_V : A y ≤ E y}` are unconditionally nonempty.

2. **Zero-Offset All-`q` Reduction `SeymourPack q D` & Single-Vector `OneVecRev D`**
   (`starPlusGraph_of_seymourPack`, `literal_CH_of_seymourPack_sc_rigid`,
    `seymourPack_oneWayCut`, `oneVecRev_vertex_imbalance`):
   Reduces full literal `CH.CaccettaHaggkvistConjecture` (all `q ≥ 3`) to the zero-offset LP
   `∃ y, p ∈ Δ_V, (∀ i, (q - 2) (A p)_i ≤ (E y)_i) ∧ (∀ j ∈ J, (Aᵀ y)_j ≤ 1/q)`
   on strongly connected, maximal `q`-free, `QuadRigid q` (and 4-cycle-containing at `q = 3`)
   digraphs, and proves the 1-line imbalance lock `y(I_j) ≤ y(O_j) → y(I_j) ≤ (1 - y_j)/3`
   inside `𝒮⁺(D)`.

3. **Unconditional Weighted-Seymour KKT Laws (`WS-1`, `WS-3`, `WS-4`, Forward `a=1,b=1`)**
   (`quadExcess_kkt_ws1`, `quadExcess_kkt_ws3`, `quadExcess_kkt_ws_fwd`, `quadExcess_kkt_ws_fwd1`):
   Applies `weighted_secondNeighborhood_real` to `x + t μ` at any strictly positive global
   minimizer of `quadExcess 3 D`, unconditionally proving strict weighted `CH(3)` on `(D^rev, μ)`
   (`2 μ(I_v) + μ_v + s_v ≤ (2/3) M + Q/3 < (2/3) M`) even at full support `supp μ = V`.

4. **Theorems M1 & M2 — Cut-Price Reciprocal Pushforward, First-Order Stochastic Dominance, and
   Two-Equalizer `(w, v)` Cross-Budget Identity**
   (`reciprocal_threshold_sandwich`, `reciprocal_stochastic_dom`, `reciprocal_prod_sum_ge`,
    `reciprocal_entropy_nonneg`, `twoEqualizer_sum_eq`, `twoEqualizer_cross_budget`,
    `twoEqualizer_cut_variance_floor`):
   Proves purely via finite-set combinatorics that every genuine `CutBasePrices` pair `(h, g)` on
   a 3-free `ShortReturnComplete` digraph satisfies `H ⪰_st 1/G` under the `h`-tilted arc measure
   (immediately separating genuine cut prices from the order-20 unrestricted obstruction, whose
   prices violate the threshold sandwich by `6078.11 > 5549.11` at `c = 40000/39821`), forcing
   `∑ b_k a_l h_{kl} g_{lk} ≥ ∑ b_k a_l` and `∑ b_k a_l h_{kl} log(h_{kl} g_{lk}) ≥ 0`; paired with
   the two-equalizer `(w, v)` identity `vᵀ E v + wᵀ E w = 2 vᵀ A w - 2 W - ‖v - w‖₂² / 3`, this
   yields the strict cross-covariance floor `∑ v_k w_l (h_{kl} - 1)(g_{lk} - 1) ≥ 2 W + ‖v - w‖₂² / 3`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset BR.FiniteDual

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {D : V → V → Prop} [DecidableRel D]

/-! ### Part 1: Real-Weighted Seymour & Unconditional Seymour–Fisher Losing Distributions -/

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma isOriented_of_isQFree2 (hf2 : IsQFree D 2) :
    OAI.SeymourSecondNeighborhood.IsOriented D :=
  ⟨fun v hvv => hf2 1 (by omega) (by omega) v ⟨v, hvv, rfl⟩,
   fun {u v} huv hvu => hf2 2 (by omega) (by omega) u ⟨v, huv, ⟨u, hvu, rfl⟩⟩⟩

omit [DecidableRel D] in
private lemma secondNeighbors_subset_nonEdge (hf3 : IsQFree D 3) (v : V) :
    ∀ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors D v, v ≠ z ∧ ¬ D v z ∧ ¬ D z v := by
  intro z hz
  obtain ⟨hvz, hnot, u, hvu, huz⟩ := OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp hz
  refine ⟨hvz.symm, hnot, fun hzv => ?_⟩
  exact hf3 3 (by omega) (by omega) v ⟨u, hvu, ⟨z, huz, ⟨v, hzv, rfl⟩⟩⟩

/-- **Real-Weighted Seymour Second Neighborhood Theorem (for 3-free digraphs):**
Every finite nonempty 3-free digraph with arbitrary nonnegative real weights `w : V → ℝ` has a
vertex `v` satisfying `outLoad D w v ≤ nonEdgeLoad D w v`. -/
theorem weighted_secondNeighborhood_real [Nonempty V] (hf3 : IsQFree D 3)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ v : V, outLoad D w v ≤ nonEdgeLoad D w v := by
  classical
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf3 k hk1 (by omega)
  have hori : OAI.SeymourSecondNeighborhood.IsOriented D := isOriented_of_isQFree2 hf2
  have hstep : ∀ K : ℕ, 0 < K → ∃ v : V,
      outLoad D w v ≤ nonEdgeLoad D w v + ((Fintype.card V : ℝ) / (K : ℝ)) := by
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
      ext z
      simp [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, mem_outN]
    have hlo : (K : ℝ) * outLoad D w v ≤
        ∑ z ∈ OAI.SeymourSecondNeighborhood.firstNeighbors D v, (wn z : ℝ) := by
      rw [hfirst_eq, outLoad, mul_sum]
      refine sum_le_sum fun z _ => ?_
      have hlt : (K : ℝ) * w z < (Nat.floor ((K : ℝ) * w z) : ℝ) + 1 :=
        Nat.lt_floor_add_one ((K : ℝ) * w z)
      have hwn_eq : (wn z : ℝ) = (Nat.floor ((K : ℝ) * w z) : ℝ) + 1 := by
        dsimp only [wn]; push_cast; ring
      linarith
    have hhi : (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors D v, (wn z : ℝ)) ≤
        (K : ℝ) * nonEdgeLoad D w v + (Fintype.card V : ℝ) := by
      have h1 : (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors D v, (wn z : ℝ)) ≤
          ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors D v, ((K : ℝ) * w z + 1) := by
        refine sum_le_sum fun z _ => ?_
        have hfl : (Nat.floor ((K : ℝ) * w z) : ℝ) ≤ (K : ℝ) * w z :=
          Nat.floor_le (mul_nonneg hKpos.le (hw z))
        have hwn_eq : (wn z : ℝ) = (Nat.floor ((K : ℝ) * w z) : ℝ) + 1 := by
          dsimp only [wn]; push_cast; ring
        linarith
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at h1
      have hsub : (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors D v, w z) ≤
          nonEdgeLoad D w v := by
        unfold nonEdgeLoad
        calc
          (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors D v, w z) =
              ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors D v,
                if v ≠ z ∧ ¬ D v z ∧ ¬ D z v then w z else 0 := by
            refine sum_congr rfl fun z hz => ?_
            simp [secondNeighbors_subset_nonEdge hf3 v z hz]
          _ ≤ ∑ z : V, if v ≠ z ∧ ¬ D v z ∧ ¬ D z v then w z else 0 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => by
              split_ifs; exact hw z; exact le_rfl
      have hcard : ((OAI.SeymourSecondNeighborhood.secondNeighbors D v).card : ℝ) ≤
          (Fintype.card V : ℝ) := by
        exact_mod_cast card_le_univ _
      nlinarith
    have hcomb : (K : ℝ) * outLoad D w v ≤ (K : ℝ) * nonEdgeLoad D w v + (Fintype.card V : ℝ) :=
      hlo.trans (hv_real.trans hhi)
    have hdiv := (le_div_iff₀ hKpos).mpr (by linarith :
      outLoad D w v * (K : ℝ) ≤ (K : ℝ) * nonEdgeLoad D w v + (Fintype.card V : ℝ))
    have hrew : ((K : ℝ) * nonEdgeLoad D w v + (Fintype.card V : ℝ)) / (K : ℝ) =
        nonEdgeLoad D w v + (Fintype.card V : ℝ) / (K : ℝ) := by
      field_simp [hKpos.ne']
    linarith
  by_contra hnone
  push Not at hnone
  obtain ⟨v0, _, hv0_min⟩ := exists_min_image univ (fun v => outLoad D w v - nonEdgeLoad D w v)
    univ_nonempty
  set δ : ℝ := outLoad D w v0 - nonEdgeLoad D w v0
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
  have hvδ : δ ≤ outLoad D w v - nonEdgeLoad D w v := hv0_min v (mem_univ v)
  have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hlt : (Fintype.card V : ℝ) / (K : ℝ) < δ := by
    rw [div_lt_iff₀ hKposR]
    have := (div_lt_iff₀ hδ_pos).mp hK_gt
    linarith
  linarith

/-- Reverse-direction real-weighted Seymour: on every finite nonempty 3-free digraph `D` and every
`w ≥ 0`, some vertex `v` satisfies `inLoad D w v ≤ nonEdgeLoad D w v`. -/
theorem weighted_secondNeighborhood_real_rev [Nonempty V] (hf3 : IsQFree D 3)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ v : V, inLoad D w v ≤ nonEdgeLoad D w v := by
  have hf3_rev : IsQFree (revAdj D) 3 := isQFree_revAdj hf3
  obtain ⟨v, hv⟩ := weighted_secondNeighborhood_real (D := revAdj D) hf3_rev hw
  refine ⟨v, ?_⟩
  have hout : outLoad (revAdj D) w v = inLoad D w v := rfl
  have hne : nonEdgeLoad (revAdj D) w v = nonEdgeLoad D w v := by
    unfold nonEdgeLoad revAdj
    refine sum_congr rfl fun u _ => ?_
    by_cases h1 : v ≠ u <;> by_cases h2 : D v u <;> by_cases h3 : D u v <;> simp [h1, h2, h3]
  linarith

/-- **Unconditional Forward Seymour–Fisher Losing Distribution (`𝒮⁺(D) ≠ ∅`):**
Every finite nonempty 3-free digraph `D` admits a probability distribution `y ∈ Δ_V` satisfying
`∀ i, (Aᵀ y)_i ≤ (E y)_i`. -/
theorem seymourFisher_forward [Nonempty V] (hf3 : IsQFree D 3) :
    ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i : V, y i = 1) ∧
      ∀ i : V, inLoad D y i ≤ nonEdgeLoad D y i := by
  let M : V → V → ℝ := fun u i =>
    (if i ≠ u ∧ ¬ D i u ∧ ¬ D u i then (1 : ℝ) else 0) - (if D u i then (1 : ℝ) else 0)
  have hno : ¬ ∃ u ∈ BR.FiniteDual.simplex (V := V), ∀ v : V, row M u v < 0 := by
    rintro ⟨u, hu, hbad⟩
    obtain ⟨v, hv⟩ := weighted_secondNeighborhood_real hf3 hu.1
    have hbv := hbad v
    have hrow : row M u v = nonEdgeLoad D u v - outLoad D u v := by
      unfold row M nonEdgeLoad outLoad
      simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, outN, sum_filter]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      by_cases h1 : v ≠ j <;> by_cases h2 : D v j <;> by_cases h3 : D j v
      · simp [h1, h1.symm, h2, h3]
      · simp [h1, h1.symm, h2, h3]
      · simp [h1, h1.symm, h2, h3]
      · simp [h1, h1.symm, h2, h3]
      · push Not at h1; subst h1; simp [h2]
      · push Not at h1; subst h1; simp [h2]
      · push Not at h1; subst h1; simp [h2]
      · push Not at h1; subst h1; simp [h2]
    linarith
  obtain ⟨y, hy, hcol⟩ := fair_of_no_bad M hno
  refine ⟨y, hy.1, hy.2, fun i => ?_⟩
  have hci : 0 ≤ ∑ u : V, y u * M u i := by
    simpa only [col, mul_comm] using hcol i
  have heq : (∑ u : V, y u * M u i) = nonEdgeLoad D y i - inLoad D y i := by
    unfold M nonEdgeLoad inLoad
    simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, inN, sum_filter]
  linarith

/-- **Unconditional Reverse Seymour–Fisher Losing Distribution (`𝒮⁻(D) ≠ ∅`):**
Every finite nonempty 3-free digraph `D` admits a probability distribution `y ∈ Δ_V` satisfying
`∀ i, (A y)_i ≤ (E y)_i`. -/
theorem seymourFisher_reverse [Nonempty V] (hf3 : IsQFree D 3) :
    ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i : V, y i = 1) ∧
      ∀ i : V, outLoad D y i ≤ nonEdgeLoad D y i := by
  obtain ⟨y, hy, hys, hbound⟩ := seymourFisher_forward (D := revAdj D) (isQFree_revAdj hf3)
  refine ⟨y, hy, hys, fun i => ?_⟩
  have hout : inLoad (revAdj D) y i = outLoad D y i := rfl
  have hne : nonEdgeLoad (revAdj D) y i = nonEdgeLoad D y i := by
    unfold nonEdgeLoad revAdj
    refine sum_congr rfl fun u _ => ?_
    by_cases h1 : i ≠ u <;> by_cases h2 : D i u <;> by_cases h3 : D u i <;> simp [h1, h2, h3]
  linarith [hbound i]

/-! ### Part 2: Zero-Offset All-`q` Reduction `SeymourPack q D` & Single-Vector `OneVecRev D` -/

/-- **Zero-offset all-`q` linear program `SEYMOUR-PACK(q)`:**
There exist `y, p ∈ Δ_V` inside the weighted Seymour polytope `E y ≥ (q - 2) A p` whose in-load
on inclusion-minimal heads `J` obeys `(Aᵀ y)_J ≤ 1 / q`. -/
def SeymourPack (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ y p : V → ℝ,
    (∀ i, 0 ≤ y i) ∧ (∑ i : V, y i = 1) ∧
    (∀ i, 0 ≤ p i) ∧ (∑ i : V, p i = 1) ∧
    (∀ i : V, ((q : ℝ) - 2) * outLoad D p i ≤ nonEdgeLoad D y i) ∧
    (∀ j : V, ¬ DomPrices.ForcedSlack D univ univ j → inLoad D y j ≤ 1 / (q : ℝ))

/-- 2-line implication: `SeymourPack q D` immediately implies `StarPlusGraph q D`. -/
theorem starPlusGraph_of_seymourPack {q : ℕ} (h : SeymourPack q D) :
    StarPlusGraph q D := by
  obtain ⟨y, p, hy, hys, hp, hps, hsey, hpack⟩ := h
  refine ⟨y, p, 1 / (q : ℝ), hy, hys, hp, hps, hpack, fun i => ?_⟩
  have h0 : ((q : ℝ) - 2) * (1 / (q : ℝ) - 1 / (q : ℝ)) = 0 := by ring
  linarith [hsey i]

/-- **Sharpened All-`q` Master Reduction (`SEYMOUR-PACK(q) ⇒ Literal CH`):**
Proving the zero-offset LP `SeymourPack q D` on strongly connected, maximal `q`-free,
`QuadRigid q` (and 4-cycle-containing at `q = 3`) digraphs closes full literal
`CH.CaccettaHaggkvistConjecture`. -/
theorem literal_CH_of_seymourPack_sc_rigid
    (hSP : ∀ q, 3 ≤ q → ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
      (R : W → W → Prop) [DecidableRel R],
      IsQFree R q → DomPrices.MaxFree q R → DomPrices.IncomingCuts R →
      QuadRigid q R → (q = 3 → ¬ IsQFree R 4) → SeymourPack q R) :
    CH.CaccettaHaggkvistConjecture :=
  literal_CH_of_starPlusGraph_sc_rigid fun q hq {_} _ _ _ R _ hfree hmax hsc hrig h4 =>
    starPlusGraph_of_seymourPack (hSP q hq R hfree hmax hsc hrig h4)

/-- Maximal `q`-free one-way cut lift for `SeymourPack q`: if `S ⊆ V` is nonempty with no entering
arcs and `D[S]` satisfies `SeymourPack q`, then `D` itself satisfies `SeymourPack q`. -/
theorem seymourPack_oneWayCut {q : ℕ} (hq : 3 ≤ q) (hf : IsQFree D q)
    (hmax : DomPrices.MaxFree q D) {S : Finset V} (hSne : S.Nonempty)
    (hcut : ∀ u, u ∉ S → ∀ v ∈ S, ¬ D u v)
    (hS : SeymourPack q (fun a b : S => D a.1 b.1)) :
    SeymourPack q D := by
  let DS : S → S → Prop := fun a b => D a.1 b.1
  have hJS : ∀ b : V, ¬ DomPrices.ForcedSlack D univ univ b → b ∈ S := fun b hb => by
    by_contra hbS
    exact hb (maxFree_J_subset_of_oneWayCut (by omega : 1 ≤ q) hf hmax hSne
      (fun u v hu hv => hcut u hu v hv) hbS)
  obtain ⟨yS, pS, hyS, hySs, hpS, hpSs, hseyS, hpackS⟩ := hS
  let y : V → ℝ := fun v => if hv : v ∈ S then yS ⟨v, hv⟩ else 0
  let p : V → ℝ := fun v => if hv : v ∈ S then pS ⟨v, hv⟩ else 0
  have hy_nn : ∀ i, 0 ≤ y i := fun i => by dsimp only [y]; split_ifs with hi; exact hyS ⟨i, hi⟩; exact le_rfl
  have hp_nn : ∀ i, 0 ≤ p i := fun i => by dsimp only [p]; split_ifs with hi; exact hpS ⟨i, hi⟩; exact le_rfl
  have hsum_y : ∑ i : V, y i = 1 := by
    have h1 : (∑ i : V, y i) = ∑ i ∈ S, y i :=
      (sum_subset (subset_univ S) fun i _ hi => by simp [y, hi]).symm
    rw [h1, ← sum_attach S]
    simpa [y] using hySs
  have hsum_p : ∑ i : V, p i = 1 := by
    have h1 : (∑ i : V, p i) = ∑ i ∈ S, p i :=
      (sum_subset (subset_univ S) fun i _ hi => by simp [p, hi]).symm
    rw [h1, ← sum_attach S]
    simpa [p] using hpSs
  refine ⟨y, p, hy_nn, hsum_y, hp_nn, hsum_p, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · have hout : outLoad D p i = outLoad DS pS ⟨i, hi⟩ := by
        unfold outLoad
        have h1 : (∑ j ∈ outN D i, p j) = ∑ j ∈ outN D i ∩ S, p j :=
          (sum_subset inter_subset_left fun j _ hj => by
            have : j ∉ S := fun hS => hj (mem_inter.mpr ⟨by assumption, hS⟩)
            simp [p, this]).symm
        rw [h1]
        refine Finset.sum_nbij' (fun j => if hj : j ∈ S then ⟨j, hj⟩ else ⟨i, hi⟩)
          (fun a => a.1) ?_ ?_ ?_ ?_ ?_
        · intro j hj
          have hjS : j ∈ S := (mem_inter.mp hj).2
          have hij : D i j := mem_outN.mp (mem_inter.mp hj).1
          simp only [hjS, ↓reduceDIte]
          exact (mem_outN (adj := DS)).mpr hij
        · intro a ha
          have hia : D i a.1 := (mem_outN (adj := DS)).mp ha
          exact mem_inter.mpr ⟨mem_outN.mpr hia, a.2⟩
        · intro j hj; simp [(mem_inter.mp hj).2]
        · intro a _; simp [a.2]
        · intro j hj; simp [p, (mem_inter.mp hj).2]
      have hne : nonEdgeLoad D y i = nonEdgeLoad DS yS ⟨i, hi⟩ := by
        unfold nonEdgeLoad
        have h1 : (∑ j : V, if i ≠ j ∧ ¬ D i j ∧ ¬ D j i then y j else 0) =
            ∑ j ∈ S, if i ≠ j ∧ ¬ D i j ∧ ¬ D j i then y j else 0 :=
          (sum_subset (subset_univ S) fun j _ hj => by simp [y, hj]).symm
        rw [h1, ← sum_attach S]
        refine sum_congr rfl fun a _ => ?_
        have hneq : (⟨i, hi⟩ : S) ≠ a ↔ i ≠ a.1 := by simp [Subtype.ext_iff]
        simp [DS, y, a.2, hneq]
      rw [hout, hne]
      exact hseyS ⟨i, hi⟩
    · have hout0 : outLoad D p i = 0 := by
        unfold outLoad
        refine sum_eq_zero fun j hj => ?_
        by_cases hjS : j ∈ S
        · exact (hcut i hi j hjS (mem_outN.mp hj)).elim
        · simp [p, hjS]
      have hne_nn : 0 ≤ nonEdgeLoad D y i := by
        unfold nonEdgeLoad
        exact sum_nonneg fun j _ => by split_ifs; exact hy_nn j; exact le_rfl
      rw [hout0, mul_zero]
      exact hne_nn
  · intro j hjJ
    have hjS : j ∈ S := hJS j hjJ
    have hin : inLoad D y j = inLoad DS yS ⟨j, hjS⟩ := by
      unfold inLoad
      have h1 : (∑ i ∈ inN D j, y i) = ∑ i ∈ inN D j ∩ S, y i :=
        (sum_subset inter_subset_left fun i _ hi => by
          have : i ∉ S := fun hS => hi (mem_inter.mpr ⟨by assumption, hS⟩)
          simp [y, this]).symm
      rw [h1]
      refine Finset.sum_nbij' (fun i => if hi : i ∈ S then ⟨i, hi⟩ else ⟨j, hjS⟩)
        (fun a => a.1) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        have hiS : i ∈ S := (mem_inter.mp hi).2
        have hij : D i j := mem_inN.mp (mem_inter.mp hi).1
        simp only [hiS, ↓reduceDIte]
        exact (mem_inN (adj := DS)).mpr hij
      · intro a ha
        have haj : D a.1 j := (mem_inN (adj := DS)).mp ha
        exact mem_inter.mpr ⟨mem_inN.mpr haj, a.2⟩
      · intro i hi; simp [(mem_inter.mp hi).2]
      · intro a _; simp [a.2]
      · intro i hi; simp [y, (mem_inter.mp hi).2]
    rw [hin]
    refine hpackS ⟨j, hjS⟩ ?_
    intro hfsS
    apply hjJ
    obtain ⟨k, hsub, u, _, huk, hnu⟩ := hfsS
    refine ⟨k.1, ?_, u.1, mem_univ u.1, huk, hnu⟩
    intro v hv
    have hvk : D v k.1 := mem_inN.mp (mem_inter.mp hv).1
    have hvS : v ∈ S := by
      by_contra hv_out
      exact hcut v hv_out k.1 k.2 hvk
    have hv_inS : (⟨v, hvS⟩ : S) ∈ inN DS k ∩ univ :=
      mem_inter.mpr ⟨(mem_inN (adj := DS)).mpr hvk, mem_univ _⟩
    have hv_jS : D v j := (mem_inN (adj := DS)).mp (hsub hv_inS)
    exact mem_inN.mpr hv_jS

/-- Single-vector sharpening `1VEC-REV`: there exists a forward Seymour–Fisher distribution
`y ∈ 𝒮⁺(D)` (`Aᵀ y ≤ E y`) obeying `(Aᵀ y)_J ≤ 1/3`. -/
def OneVecRev (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ y : V → ℝ,
    (∀ i, 0 ≤ y i) ∧ (∑ i : V, y i = 1) ∧
    (∀ i : V, inLoad D y i ≤ nonEdgeLoad D y i) ∧
    (∀ j : V, ¬ DomPrices.ForcedSlack D univ univ j → inLoad D y j ≤ 1 / 3)

/-- 1-line vertex imbalance lock inside `𝒮⁺(D)`: for any `y ∈ Δ_V` on a 2-free digraph obeying
`inLoad D y j ≤ nonEdgeLoad D y j`, whenever `inLoad D y j ≤ outLoad D y j` we already get
`inLoad D y j ≤ (1 - y j) / 3`. -/
theorem oneVecRev_vertex_imbalance (hf2 : IsQFree D 2) {y : V → ℝ} (hys : ∑ i : V, y i = 1)
    {j : V} (hsey : inLoad D y j ≤ nonEdgeLoad D y j) (hbal : inLoad D y j ≤ outLoad D y j) :
    inLoad D y j ≤ (1 - y j) / 3 := by
  have hpart : y j + inLoad D y j + outLoad D y j + nonEdgeLoad D y j = ∑ i : V, y i := by
    have hdisj1 : Disjoint ({j} : Finset V) (inN D j) := by
      simp only [disjoint_singleton_left, mem_inN]
      exact fun h => hf2 1 (by omega) (by omega) j ⟨j, h, rfl⟩
    have hdisj2 : Disjoint ({j} ∪ inN D j) (outN D j) := by
      rw [disjoint_left]
      intro u hu1 hu2
      rcases mem_union.mp hu1 with hj | hin
      · rw [mem_singleton.mp hj] at hu2
        exact hf2 1 (by omega) (by omega) j ⟨j, mem_outN.mp hu2, rfl⟩
      · exact hf2 2 (by omega) (by omega) j ⟨u, mem_outN.mp hu2, ⟨j, mem_inN.mp hin, rfl⟩⟩
    have hne_eq : nonEdgeLoad D y j =
        ∑ u ∈ univ \ (({j} ∪ inN D j) ∪ outN D j), y u := by
      unfold nonEdgeLoad
      rw [sdiff_eq_filter, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      simp only [mem_union, mem_singleton, mem_inN, mem_outN, not_or]
      by_cases h1 : j = u <;> by_cases h2 : D u j <;> by_cases h3 : D j u <;>
        simp [h1, Ne.symm, h2, h3]
    rw [hne_eq]
    have hsub : (({j} ∪ inN D j) ∪ outN D j) ⊆ univ := subset_univ _
    have htot := sum_sdiff hsub (f := y)
    rw [sum_union hdisj2, sum_union hdisj1, sum_singleton] at htot
    unfold inLoad outLoad
    linarith
  linarith

/-! ### Part 3: Unconditional Weighted-Seymour KKT Laws (`WS-1`, `WS-3`, `WS-4`, Forward `a=1,b=1`) -/

private lemma vertex_partition_2free (hf2 : IsQFree D 2) (z : V → ℝ) (v : V) :
    z v + inLoad D z v + outLoad D z v + nonEdgeLoad D z v = ∑ i : V, z i := by
  have hdisj1 : Disjoint ({v} : Finset V) (inN D v) := by
    simp only [disjoint_singleton_left, mem_inN]
    exact fun h => hf2 1 (by omega) (by omega) v ⟨v, h, rfl⟩
  have hdisj2 : Disjoint ({v} ∪ inN D v) (outN D v) := by
    rw [disjoint_left]
    intro u hu1 hu2
    rcases mem_union.mp hu1 with hv | hin
    · rw [mem_singleton.mp hv] at hu2
      exact hf2 1 (by omega) (by omega) v ⟨v, mem_outN.mp hu2, rfl⟩
    · exact hf2 2 (by omega) (by omega) v ⟨u, mem_outN.mp hu2, ⟨v, mem_inN.mp hin, rfl⟩⟩
  have hne_eq : nonEdgeLoad D z v =
      ∑ u ∈ univ \ (({v} ∪ inN D v) ∪ outN D v), z u := by
    unfold nonEdgeLoad
    rw [sdiff_eq_filter, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    simp only [mem_union, mem_singleton, mem_inN, mem_outN, not_or]
    by_cases h1 : v = u <;> by_cases h2 : D u v <;> by_cases h3 : D v u <;>
      simp [h1, Ne.symm, h2, h3]
  rw [hne_eq]
  have htot := sum_sdiff (subset_univ (({v} ∪ inN D v) ∪ outN D v)) (f := z)
  rw [sum_union hdisj2, sum_union hdisj1, sum_singleton] at htot
  unfold inLoad outLoad
  linarith

/-- **`WS-1` (Reverse Weighted Seymour on `x` at `quadExcess 3` KKT):**
At any KKT pair `(x, μ)` obeying `E x + (X/3 - 1) 1 = A μ`, some vertex `v` satisfies
`X / 3 ≤ μ(O_v) - (x(I_v) - 1)`. -/
theorem quadExcess_kkt_ws1 [Nonempty V] (hf3 : IsQFree D 3) {x μ : V → ℝ}
    (hx : ∀ i, 0 ≤ x i)
    (heq : ∀ i, nonEdgeLoad D x i + ((∑ j : V, x j) / 3 - 1) = outLoad D μ i) :
    ∃ v : V, (∑ j : V, x j) / 3 ≤ outLoad D μ v - (inLoad D x v - 1) := by
  obtain ⟨v, hv⟩ := weighted_secondNeighborhood_real_rev hf3 hx
  exact ⟨v, by linarith [heq v]⟩

/-- **`WS-3` (Reverse Weighted Seymour on `x + μ` at `quadExcess 3` KKT):**
Unconditionally proves strict weighted `CH(3)` on `(D^rev, μ)` even at full support `supp μ = V`:
`∃ v, 2 μ(I_v) + μ_v + (x(I_v) - 1) ≤ (2/3) M + Q / 3` (where `M = ∑ μ = X + Q`). -/
theorem quadExcess_kkt_ws3 [Nonempty V] (hf3 : IsQFree D 3) {x μ : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hμ : ∀ i, 0 ≤ μ i)
    (heq : ∀ i, nonEdgeLoad D x i + ((∑ j : V, x j) / 3 - 1) = outLoad D μ i) :
    ∃ v : V, 2 * inLoad D μ v + μ v + (inLoad D x v - 1) ≤
      (∑ j : V, μ j) - (∑ j : V, x j) / 3 := by
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf3 k hk1 (by omega)
  let z : V → ℝ := fun i => x i + μ i
  have hz : ∀ i, 0 ≤ z i := fun i => add_nonneg (hx i) (hμ i)
  obtain ⟨v, hv⟩ := weighted_secondNeighborhood_real_rev hf3 hz
  have hin : inLoad D z v = inLoad D x v + inLoad D μ v := by
    unfold inLoad z; rw [sum_add_distrib]
  have hne : nonEdgeLoad D z v = nonEdgeLoad D x v + nonEdgeLoad D μ v := by
    unfold nonEdgeLoad z
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ => by split_ifs <;> ring
  have hpart := vertex_partition_2free hf2 μ v
  refine ⟨v, ?_⟩
  linarith [heq v]

/-- **`WS-4` (Forward Weighted Seymour on `x + t μ` at `quadExcess 3` KKT, for every `t ≥ 0`):**
`∃ v, (5/3) X - 3 ≤ (2 - t) μ(O_v) + t μ(E_v) + x_v + (x(I_v) - 1)`. -/
theorem quadExcess_kkt_ws_fwd [Nonempty V] (hf3 : IsQFree D 3) {x μ : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hμ : ∀ i, 0 ≤ μ i)
    (heq : ∀ i, nonEdgeLoad D x i + ((∑ j : V, x j) / 3 - 1) = outLoad D μ i)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ v : V, (5 / 3 : ℝ) * (∑ j : V, x j) - 3 ≤
      (2 - t) * outLoad D μ v + t * nonEdgeLoad D μ v + x v + (inLoad D x v - 1) := by
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf3 k hk1 (by omega)
  let z : V → ℝ := fun i => x i + t * μ i
  have hz : ∀ i, 0 ≤ z i := fun i => add_nonneg (hx i) (mul_nonneg ht (hμ i))
  obtain ⟨v, hv⟩ := weighted_secondNeighborhood_real hf3 hz
  have hout : outLoad D z v = outLoad D x v + t * outLoad D μ v := by
    unfold outLoad z; rw [sum_add_distrib, ← mul_sum]
  have hne : nonEdgeLoad D z v = nonEdgeLoad D x v + t * nonEdgeLoad D μ v := by
    unfold nonEdgeLoad z
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by split_ifs <;> ring
  have hpart := vertex_partition_2free hf2 x v
  refine ⟨v, ?_⟩
  linarith [heq v]

/-- Forward `a = 1, b = 1` specialization of `quadExcess_kkt_ws_fwd`:
`∃ v, μ(I_v) + μ_v - x_v - (x(I_v) - 1) ≤ 3 + (∑ μ - ∑ x) - (2/3) ∑ x`. -/
theorem quadExcess_kkt_ws_fwd1 [Nonempty V] (hf3 : IsQFree D 3) {x μ : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hμ : ∀ i, 0 ≤ μ i)
    (heq : ∀ i, nonEdgeLoad D x i + ((∑ j : V, x j) / 3 - 1) = outLoad D μ i) :
    ∃ v : V, inLoad D μ v + μ v - x v - (inLoad D x v - 1) ≤
      3 + ((∑ j : V, μ j) - (∑ j : V, x j)) - (2 / 3 : ℝ) * (∑ j : V, x j) := by
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf3 k hk1 (by omega)
  obtain ⟨v, hv⟩ := quadExcess_kkt_ws_fwd hf3 hx hμ heq (t := 1) zero_le_one
  have hpart := vertex_partition_2free hf2 μ v
  refine ⟨v, ?_⟩
  linarith

/-! ### Part 4: Theorems M1 & M2 — Cut-Price Stochastic Dominance & Two-Equalizer Cross-Budget -/

/-- Non-edges of `i` in `D` (`{k : i ≠ k ∧ ¬ D i k ∧ ¬ D k i}`). -/
def nonEdgeSet (D : V → V → Prop) [DecidableRel D] (i : V) : Finset V :=
  univ.filter fun k => i ≠ k ∧ ¬ D i k ∧ ¬ D k i

/-- Abstract polymatroid-base cut-price axioms matching `CrossCut.CutPrices` on a 3-free
`ShortReturnComplete` digraph with positive weights `(a, b)`. -/
structure CutBasePrices (D : V → V → Prop) [DecidableRel D]
    (a b : V → ℝ) (h g : V → V → ℝ) : Prop where
  a_pos : ∀ i, 0 < a i
  b_pos : ∀ i, 0 < b i
  h_pos : ∀ i j, D i j → 0 < h i j
  g_pos : ∀ l k, D k l → 0 < g l k
  prod_link : ∀ i j k l, D i j → D j k → D k l → D l i → 1 ≤ h i j * g l k
  front_threshold : ∀ i c, 0 < c →
    (∑ j ∈ (outN D i).filter (fun j => h i j < c), a j * h i j) =
      ∑ k ∈ (nonEdgeSet D i).filter (fun k => ∃ j ∈ outN D i, h i j < c ∧ D j k), b k
  front_base : ∀ k (S : Finset V), S ⊆ outN D k →
    (∑ i ∈ (nonEdgeSet D k).filter (fun i => ∀ l ∈ S, ¬ D l i), b i) ≤
      ∑ l ∈ outN D k \ S, a l * h k l

private lemma mem_nonEdgeSet_symm {i k : V} (hk : k ∈ nonEdgeSet D i) :
    i ∈ nonEdgeSet D k := by
  simp only [nonEdgeSet, mem_filter, mem_univ, true_and] at hk ⊢
  exact ⟨hk.1.symm, hk.2.2, hk.2.1⟩

/-- **Theorem M1 (Part A — Exact Threshold Sandwich):**
For every `c > 0`, on any digraph with `CutBasePrices D a b h g`,
`∑_{k → l, h_{kl} < c} b_k a_l h_{kl} ≤ ∑_{k → l, g_{lk} > 1/c} b_k a_l h_{kl}`. -/
theorem reciprocal_threshold_sandwich
    {a b : V → ℝ} {h g : V → V → ℝ} (H : CutBasePrices D a b h g) {c : ℝ} (hc : 0 < c) :
    (∑ k : V, ∑ l ∈ (outN D k).filter (fun l => h k l < c), b k * (a l * h k l)) ≤
      ∑ k : V, ∑ l ∈ (outN D k).filter (fun l => 1 / c < g l k), b k * (a l * h k l) := by
  classical
  -- Indicator predicate on non-edges (i, k): every 2-path return k → l → i has g l k > 1/c.
  let P : V → V → Prop := fun i k => ∀ l : V, D k l → D l i → 1 / c < g l k
  have hstep1 : ∀ i : V,
      (∑ j ∈ (outN D i).filter (fun j => h i j < c), a j * h i j) ≤
        ∑ k ∈ (nonEdgeSet D i).filter (fun k => P i k), b k := by
    intro i
    rw [H.front_threshold i c hc]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => (H.b_pos k).le
    intro k hk
    obtain ⟨hkE, j, hjO, hjlt, hjk⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hkE, fun l hkl hli => ?_⟩
    have hij : D i j := mem_outN.mp hjO
    have hprod := H.prod_link i j k l hij hjk hkl hli
    have hjpos : 0 < h i j := H.h_pos i j hij
    have h1 : 1 / c < 1 / h i j := one_div_lt_one_div_of_lt hjpos hjlt
    have h2 : 1 / h i j ≤ g l k := (div_le_iff₀ hjpos).mpr (by linarith)
    linarith
  have hstep2 : ∀ k : V,
      (∑ i ∈ (nonEdgeSet D k).filter (fun i => P i k), b i) ≤
        ∑ l ∈ (outN D k).filter (fun l => 1 / c < g l k), a l * h k l := by
    intro k
    let S : Finset V := (outN D k).filter (fun l => ¬ (1 / c < g l k))
    have hSsub : S ⊆ outN D k := filter_subset _ _
    have hsdiff : outN D k \ S = (outN D k).filter (fun l => 1 / c < g l k) := by
      ext l; simp [S]; tauto
    have hbase := H.front_base k S hSsub
    rw [hsdiff] at hbase
    refine (sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => (H.b_pos i).le).trans hbase
    intro i hi
    obtain ⟨hiE, hPi⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hiE, fun l hlS hli => ?_⟩
    obtain ⟨hlO, hng⟩ := mem_filter.mp hlS
    exact hng (hPi l (mem_outN.mp hlO) hli)
  have hleft :
      (∑ i : V, ∑ j ∈ (outN D i).filter (fun j => h i j < c), b i * (a j * h i j)) ≤
        ∑ i : V, ∑ k ∈ (nonEdgeSet D i).filter (fun k => P i k), b i * b k := by
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hstep1 i) (H.b_pos i).le
  have hmid :
      (∑ i : V, ∑ k ∈ (nonEdgeSet D i).filter (fun k => P i k), b i * b k) =
        ∑ k : V, ∑ i ∈ (nonEdgeSet D k).filter (fun i => P i k), b k * b i := by
    simp_rw [sum_filter, nonEdgeSet, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    by_cases h1 : i = k
    · subst h1; simp
    · by_cases h2 : D i k <;> by_cases h3 : D k i <;> by_cases hP : P i k <;>
        simp [h1, Ne.symm, h2, h3, hP, mul_comm]
  have hright :
      (∑ k : V, ∑ i ∈ (nonEdgeSet D k).filter (fun i => P i k), b k * b i) ≤
        ∑ k : V, ∑ l ∈ (outN D k).filter (fun l => 1 / c < g l k), b k * (a l * h k l) := by
    refine sum_le_sum fun k _ => ?_
    rw [← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hstep2 k) (H.b_pos k).le
  exact hleft.trans (hmid.le.trans hright)

/-- Elementary finite-set Abel summation for first-order stochastic dominance (no measure theory,
no sorting): if `w ≥ 0` and `∀ c, ∑_{X e < c} w e ≤ ∑_{Y e < c} w e` on a finite set `T` where
`X, Y` take values in `S`, then `∑_{e ∈ T} w e * φ (Y e) ≤ ∑_{e ∈ T} w e * φ (X e)` for every
`φ` that is monotone on `S`. -/
private lemma finite_stochastic_dom {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (w X Y : ι → ℝ) (hw : ∀ e ∈ T, 0 ≤ w e)
    (S : Finset ℝ) (hXS : ∀ e ∈ T, X e ∈ S) (hYS : ∀ e ∈ T, Y e ∈ S)
    (hdom : ∀ c : ℝ, (∑ e ∈ T.filter (fun e => X e < c), w e) ≤
      ∑ e ∈ T.filter (fun e => Y e < c), w e)
    (φ : ℝ → ℝ) (hφ : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → φ x ≤ φ y) :
    (∑ e ∈ T, w e * φ (Y e)) ≤ ∑ e ∈ T, w e * φ (X e) := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S X Y with
  | h n ih =>
    by_cases hT : T = ∅
    · subst hT; simp
    have hTne : T.Nonempty := nonempty_iff_ne_empty.mpr hT
    have hSne : S.Nonempty := ⟨X hTne.choose, hXS _ hTne.choose_spec⟩
    by_cases h1 : S.card ≤ 1
    · obtain ⟨v, hv⟩ := card_eq_one.mp (by have := card_pos.mpr hSne; omega : S.card = 1)
      subst hv
      refine le_of_eq (sum_congr rfl fun e he => ?_)
      have hxe : X e = v := mem_singleton.mp (hXS e he)
      have hye : Y e = v := mem_singleton.mp (hYS e he)
      rw [hxe, hye]
    · set M : ℝ := S.max' hSne
      have hM_mem : M ∈ S := max'_mem S hSne
      set S' : Finset ℝ := S.erase M
      have hS'_card : S'.card = S.card - 1 := card_erase_of_mem hM_mem
      have hS'_ne : S'.Nonempty := card_pos.mp (by omega)
      set M' : ℝ := S'.max' hS'_ne
      have hM'_mem : M' ∈ S' := max'_mem S' hS'_ne
      have hM'_in_S : M' ∈ S := mem_of_mem_erase hM'_mem
      have hM'_lt : M' < M := lt_of_le_of_ne (le_max' S M' hM'_in_S) (ne_of_mem_erase hM'_mem)
      let X' : ι → ℝ := fun e => min (X e) M'
      let Y' : ι → ℝ := fun e => min (Y e) M'
      have hX'S' : ∀ e ∈ T, X' e ∈ S' := by
        intro e he
        by_cases hXM : X e = M
        · have : X' e = M' := min_eq_right (hXM ▸ hM'_lt.le)
          rw [this]; exact hM'_mem
        · have hle : X e ≤ M' := le_max' S' (X e) (mem_erase.mpr ⟨hXM, hXS e he⟩)
          have : X' e = X e := min_eq_left hle
          rw [this]; exact mem_erase.mpr ⟨hXM, hXS e he⟩
      have hY'S' : ∀ e ∈ T, Y' e ∈ S' := by
        intro e he
        by_cases hYM : Y e = M
        · have : Y' e = M' := min_eq_right (hYM ▸ hM'_lt.le)
          rw [this]; exact hM'_mem
        · have hle : Y e ≤ M' := le_max' S' (Y e) (mem_erase.mpr ⟨hYM, hYS e he⟩)
          have : Y' e = Y e := min_eq_left hle
          rw [this]; exact mem_erase.mpr ⟨hYM, hYS e he⟩
      have hdom' : ∀ c : ℝ, (∑ e ∈ T.filter (fun e => X' e < c), w e) ≤
          ∑ e ∈ T.filter (fun e => Y' e < c), w e := by
        intro c
        by_cases hc : c ≤ M'
        · have hfx : T.filter (fun e => X' e < c) = T.filter (fun e => X e < c) := by
            ext e; simp only [mem_filter, X', min_lt_iff]
            exact ⟨fun ⟨he, h⟩ => ⟨he, h.resolve_right (not_lt.mpr hc)⟩, fun ⟨he, h⟩ => ⟨he, Or.inl h⟩⟩
          have hfy : T.filter (fun e => Y' e < c) = T.filter (fun e => Y e < c) := by
            ext e; simp only [mem_filter, Y', min_lt_iff]
            exact ⟨fun ⟨he, h⟩ => ⟨he, h.resolve_right (not_lt.mpr hc)⟩, fun ⟨he, h⟩ => ⟨he, Or.inl h⟩⟩
          rw [hfx, hfy]
          exact hdom c
        · push Not at hc
          have hfx : T.filter (fun e => X' e < c) = T := by
            ext e; simp only [mem_filter, X', and_iff_left_iff_imp]
            intro _; exact lt_of_le_of_lt (min_le_right _ _) hc
          have hfy : T.filter (fun e => Y' e < c) = T := by
            ext e; simp only [mem_filter, Y', and_iff_left_iff_imp]
            intro _; exact lt_of_le_of_lt (min_le_right _ _) hc
          rw [hfx, hfy]
      have hφ' : ∀ x ∈ S', ∀ y ∈ S', x ≤ y → φ x ≤ φ y :=
        fun x hx y hy hxy => hφ x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
      have hih := ih S'.card (by omega) X' Y' S' hX'S' hY'S' hdom' hφ' rfl
      have hdiffX : (∑ e ∈ T, w e * φ (X e)) - (∑ e ∈ T, w e * φ (X' e)) =
          (φ M - φ M') * ∑ e ∈ T.filter (fun e => X e = M), w e := by
        rw [← sum_sub_distrib, mul_sum, sum_filter]
        refine sum_congr rfl fun e he => ?_
        by_cases hXM : X e = M
        · have hX'e : X' e = M' := min_eq_right (hXM ▸ hM'_lt.le)
          rw [hXM, hX'e]; simp; ring
        · have hle : X e ≤ M' := le_max' S' (X e) (mem_erase.mpr ⟨hXM, hXS e he⟩)
          have hX'e : X' e = X e := min_eq_left hle
          rw [hX'e]; simp [hXM]
      have hdiffY : (∑ e ∈ T, w e * φ (Y e)) - (∑ e ∈ T, w e * φ (Y' e)) =
          (φ M - φ M') * ∑ e ∈ T.filter (fun e => Y e = M), w e := by
        rw [← sum_sub_distrib, mul_sum, sum_filter]
        refine sum_congr rfl fun e he => ?_
        by_cases hYM : Y e = M
        · have hY'e : Y' e = M' := min_eq_right (hYM ▸ hM'_lt.le)
          rw [hYM, hY'e]; simp; ring
        · have hle : Y e ≤ M' := le_max' S' (Y e) (mem_erase.mpr ⟨hYM, hYS e he⟩)
          have hY'e : Y' e = Y e := min_eq_left hle
          rw [hY'e]; simp [hYM]
      have htopX : (∑ e ∈ T.filter (fun e => X e = M), w e) +
          (∑ e ∈ T.filter (fun e => X e < M), w e) = ∑ e ∈ T, w e := by
        have hpart : T.filter (fun e => X e = M) = T.filter (fun e => ¬ (X e < M)) := by
          ext e; simp only [mem_filter, not_lt]
          exact ⟨fun ⟨he, h⟩ => ⟨he, h.ge⟩,
            fun ⟨he, h⟩ => ⟨he, le_antisymm (le_max' S (X e) (hXS e he)) h⟩⟩
        rw [hpart, add_comm]
        exact sum_filter_add_sum_filter_not T (fun e => X e < M) w
      have htopY : (∑ e ∈ T.filter (fun e => Y e = M), w e) +
          (∑ e ∈ T.filter (fun e => Y e < M), w e) = ∑ e ∈ T, w e := by
        have hpart : T.filter (fun e => Y e = M) = T.filter (fun e => ¬ (Y e < M)) := by
          ext e; simp only [mem_filter, not_lt]
          exact ⟨fun ⟨he, h⟩ => ⟨he, h.ge⟩,
            fun ⟨he, h⟩ => ⟨he, le_antisymm (le_max' S (Y e) (hYS e he)) h⟩⟩
        rw [hpart, add_comm]
        exact sum_filter_add_sum_filter_not T (fun e => Y e < M) w
      have htop_le : (∑ e ∈ T.filter (fun e => Y e = M), w e) ≤
          ∑ e ∈ T.filter (fun e => X e = M), w e := by
        linarith [hdom M]
      have hφ_nn : 0 ≤ φ M - φ M' := sub_nonneg.mpr (hφ M' hM'_in_S M hM_mem hM'_lt.le)
      nlinarith

/-- **Theorem M1 (Part B — First-Order Stochastic Dominance `H ⪰_st 1/G` under `ℚ_H`):**
For every `φ : ℝ → ℝ` monotone on `(0, ∞)`,
`∑_{k → l} b_k a_l h_{kl} φ(1 / g_{lk}) ≤ ∑_{k → l} b_k a_l h_{kl} φ(h_{kl})`. -/
theorem reciprocal_stochastic_dom
    {a b : V → ℝ} {h g : V → V → ℝ} (H : CutBasePrices D a b h g)
    (φ : ℝ → ℝ) (hφ : ∀ x y : ℝ, 0 < x → x ≤ y → φ x ≤ φ y) :
    (∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * φ (1 / g l k)) ≤
      ∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * φ (h k l) := by
  classical
  let T : Finset (V × V) := univ.filter fun e => D e.1 e.2
  let w : V × V → ℝ := fun e => b e.1 * a e.2 * h e.1 e.2
  let X : V × V → ℝ := fun e => h e.1 e.2
  let Y : V × V → ℝ := fun e => 1 / g e.2 e.1
  have hw_nn : ∀ e ∈ T, 0 ≤ w e := fun e he => by
    have hD : D e.1 e.2 := (mem_filter.mp he).2
    exact mul_nonneg (mul_nonneg (H.b_pos e.1).le (H.a_pos e.2).le) (H.h_pos e.1 e.2 hD).le
  let S : Finset ℝ := T.image X ∪ T.image Y
  have hS_pos : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases mem_union.mp hx with hX | hY
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hX
      exact H.h_pos e.1 e.2 (mem_filter.mp he).2
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hY
      exact one_div_pos.mpr (H.g_pos e.2 e.1 (mem_filter.mp he).2)
  have hdom : ∀ c : ℝ, (∑ e ∈ T.filter (fun e => X e < c), w e) ≤
      ∑ e ∈ T.filter (fun e => Y e < c), w e := by
    intro c
    by_cases hc : 0 < c
    · have h1 : (∑ e ∈ T.filter (fun e => X e < c), w e) =
          ∑ k : V, ∑ l ∈ (outN D k).filter (fun l => h k l < c), b k * (a l * h k l) := by
        simp_rw [sum_filter, T, outN, sum_filter]
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
        by_cases hkl : D k l <;> by_cases hlt : h k l < c <;> simp [X, w, hkl, hlt, mul_assoc]
      have h2 : (∑ e ∈ T.filter (fun e => Y e < c), w e) =
          ∑ k : V, ∑ l ∈ (outN D k).filter (fun l => 1 / c < g l k), b k * (a l * h k l) := by
        simp_rw [sum_filter, T, outN, sum_filter]
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
        by_cases hkl : D k l
        · have hgpos : 0 < g l k := H.g_pos l k hkl
          have hiff : (g l k)⁻¹ < c ↔ c⁻¹ < g l k := by
            rw [inv_lt_comm₀ hgpos hc]
          simp only [Y, w, hkl, one_div, ↓reduceIte, mul_assoc, hiff]
        · simp [hkl]
      rw [h1, h2]
      exact reciprocal_threshold_sandwich H hc
    · have h0X : T.filter (fun e => X e < c) = ∅ := by
        rw [filter_eq_empty_iff]
        intro e he
        linarith [H.h_pos e.1 e.2 (mem_filter.mp he).2]
      have h0Y : T.filter (fun e => Y e < c) = ∅ := by
        rw [filter_eq_empty_iff]
        intro e he
        linarith [one_div_pos.mpr (H.g_pos e.2 e.1 (mem_filter.mp he).2)]
      rw [h0X, h0Y]
  have hmain := finite_stochastic_dom T w X Y hw_nn S
    (fun e he => mem_union_left _ (mem_image_of_mem X he))
    (fun e he => mem_union_right _ (mem_image_of_mem Y he))
    hdom φ (fun x hx y _ hxy => hφ x y (hS_pos x hx) hxy)
  have hLHS : (∑ e ∈ T, w e * φ (Y e)) =
      ∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * φ (1 / g l k) := by
    simp_rw [T, outN, sum_filter]
    rw [Fintype.sum_prod_type]
  have hRHS : (∑ e ∈ T, w e * φ (X e)) =
      ∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * φ (h k l) := by
    simp_rw [T, outN, sum_filter]
    rw [Fintype.sum_prod_type]
  linarith

/-- **Theorem M1 (Part C — Unconditional Same-Arc Product Floor `𝔼[H G] ≥ 1`):**
Specializes `reciprocal_stochastic_dom` to `φ(x) = -x⁻¹`. -/
theorem reciprocal_prod_sum_ge
    {a b : V → ℝ} {h g : V → V → ℝ} (H : CutBasePrices D a b h g) :
    (∑ k : V, ∑ l ∈ outN D k, b k * a l) ≤
      ∑ k : V, ∑ l ∈ outN D k, b k * a l * (h k l * g l k) := by
  have hdom := reciprocal_stochastic_dom H (fun x => -x⁻¹) (fun x y hx hxy => by
    have hy : 0 < y := lt_of_lt_of_le hx hxy
    have hinv : y⁻¹ ≤ x⁻¹ := (inv_le_inv₀ hy hx).mpr hxy
    linarith)
  have hL : (∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * (-(1 / g l k)⁻¹)) =
      -(∑ k : V, ∑ l ∈ outN D k, b k * a l * (h k l * g l k)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [one_div, inv_inv]
    ring
  have hR : (∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * (-(h k l)⁻¹)) =
      -(∑ k : V, ∑ l ∈ outN D k, b k * a l) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hpos : (h k l) ≠ 0 := (H.h_pos k l (mem_outN.mp hl)).ne'
    field_simp [hpos]
  linarith

/-- **Theorem M1 (Part D — Exact Global Entropic Inequality `𝔼[H log(H G)] ≥ 0`):** -/
theorem reciprocal_entropy_nonneg
    {a b : V → ℝ} {h g : V → V → ℝ} (H : CutBasePrices D a b h g) :
    0 ≤ ∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * Real.log (h k l * g l k) := by
  have hdom := reciprocal_stochastic_dom H Real.log (fun x y hx hxy =>
    Real.log_le_log hx hxy)
  have hdiff :
      (∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * Real.log (h k l)) -
        (∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * Real.log (1 / g l k)) =
      ∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * Real.log (h k l * g l k) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hh : (h k l) ≠ 0 := (H.h_pos k l (mem_outN.mp hl)).ne'
    have hg : (g l k) ≠ 0 := (H.g_pos l k (mem_outN.mp hl)).ne'
    rw [one_div, Real.log_inv, Real.log_mul hh hg]
    ring
  linarith

omit [DecidableEq V] in
/-- **Theorem M2 (Part A — Two-Equalizer Equal-Mass Theorem):**
If `w` and `v` are forward and reverse shifted equalizers (`w_i + 3 w(O_i) = W + 1` and
`v_i + 3 v(I_i) = V + 1`), then `∑ v = ∑ w`. -/
theorem twoEqualizer_sum_eq {w v : V → ℝ}
    (hw : ∀ i, w i + 3 * outLoad D w i = (∑ j : V, w j) + 1)
    (hv : ∀ i, v i + 3 * inLoad D v i = (∑ j : V, v j) + 1) :
    (∑ j : V, v j) = ∑ j : V, w j := by
  have h1 : (∑ i : V, v i * w i) + 3 * (∑ i : V, v i * outLoad D w i) =
      (∑ i : V, v i) * ((∑ j : V, w j) + 1) := by
    rw [sum_mul]
    calc
      (∑ i : V, v i * w i) + 3 * (∑ i : V, v i * outLoad D w i) =
          ∑ i : V, v i * (w i + 3 * outLoad D w i) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = ∑ i : V, v i * ((∑ j : V, w j) + 1) := sum_congr rfl fun i _ => by rw [hw i]
  have h2 : (∑ i : V, w i * v i) + 3 * (∑ i : V, w i * inLoad D v i) =
      (∑ i : V, w i) * ((∑ j : V, v j) + 1) := by
    rw [sum_mul]
    calc
      (∑ i : V, w i * v i) + 3 * (∑ i : V, w i * inLoad D v i) =
          ∑ i : V, w i * (v i + 3 * inLoad D v i) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = ∑ i : V, w i * ((∑ j : V, v j) + 1) := sum_congr rfl fun i _ => by rw [hv i]
  have hvw : (∑ i : V, v i * w i) = ∑ i : V, w i * v i :=
    sum_congr rfl fun i _ => mul_comm _ _
  have hcross : (∑ i : V, v i * outLoad D w i) = ∑ i : V, w i * inLoad D v i :=
    (sum_mul_inLoad_eq_outLoad D v w).symm
  linarith

/-- **Theorem M2 (Part B — Exact Two-Equalizer Cross-Budget Identity):**
On any 2-free digraph with forward shifted equalizer `w` and reverse shifted equalizer `v`
(`W = ∑ w = ∑ v`),
`vᵀ E v + wᵀ E w = 2 vᵀ A w - 2 W - ‖v - w‖₂² / 3`. -/
theorem twoEqualizer_cross_budget (hf2 : IsQFree D 2) {w v : V → ℝ}
    (hw : ∀ i, w i + 3 * outLoad D w i = (∑ j : V, w j) + 1)
    (hv : ∀ i, v i + 3 * inLoad D v i = (∑ j : V, v j) + 1) :
    nonEdgeQuad D v + nonEdgeQuad D w =
      2 * (∑ i : V, v i * outLoad D w i) - 2 * (∑ j : V, w j) -
        (∑ i : V, (v i - w i) ^ 2) / 3 := by
  have hW : (∑ j : V, v j) = ∑ j : V, w j := twoEqualizer_sum_eq hw hv
  set W := ∑ j : V, w j
  have hpart_w := oriented_quad_partition hf2 w
  have hpart_v := oriented_quad_partition hf2 v
  have hww : (∑ i : V, w i ^ 2) + 3 * (∑ i : V, w i * outLoad D w i) = W * (W + 1) := by
    calc
      (∑ i : V, w i ^ 2) + 3 * (∑ i : V, w i * outLoad D w i) =
          ∑ i : V, w i * (w i + 3 * outLoad D w i) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = ∑ i : V, w i * (W + 1) := sum_congr rfl fun i _ => by rw [hw i]
      _ = W * (W + 1) := by rw [← sum_mul]
  have hvv : (∑ i : V, v i ^ 2) + 3 * (∑ i : V, v i * inLoad D v i) = W * (W + 1) := by
    calc
      (∑ i : V, v i ^ 2) + 3 * (∑ i : V, v i * inLoad D v i) =
          ∑ i : V, v i * (v i + 3 * inLoad D v i) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = ∑ i : V, v i * (W + 1) := sum_congr rfl fun i _ => by rw [hv i, hW]
      _ = W * (W + 1) := by rw [← sum_mul, hW]
  have hvw : (∑ i : V, v i * w i) + 3 * (∑ i : V, v i * outLoad D w i) = W * (W + 1) := by
    calc
      (∑ i : V, v i * w i) + 3 * (∑ i : V, v i * outLoad D w i) =
          ∑ i : V, v i * (w i + 3 * outLoad D w i) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = ∑ i : V, v i * (W + 1) := sum_congr rfl fun i _ => by rw [hw i]
      _ = W * (W + 1) := by rw [← sum_mul, hW]
  have hvin : (∑ i : V, v i * inLoad D v i) = ∑ i : V, v i * outLoad D v i :=
    sum_mul_inLoad_eq_outLoad D v v
  have hdiff_sq : (∑ i : V, (v i - w i) ^ 2) =
      (∑ i : V, v i ^ 2) + (∑ i : V, w i ^ 2) - 2 * (∑ i : V, v i * w i) := by
    have h2 : 2 * (∑ i : V, v i * w i) = ∑ i : V, 2 * v i * w i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [h2, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hW] at hpart_v
  linarith

/-- **Combined M1 + M2 Cross-Covariance Floor:**
Pairing `reciprocal_prod_sum_ge` with `twoEqualizer_cross_budget` for mixed-weight `CutBasePrices`
`(w, v)` forces `∑_{k → l} v_k w_l (h_{kl} - 1)(g_{lk} - 1) ≥ 2 W + ‖v - w‖₂² / 3`. -/
theorem twoEqualizer_cut_variance_floor (hf2 : IsQFree D 2)
    {w v : V → ℝ} {h g : V → V → ℝ} (H : CutBasePrices D w v h g)
    (hw : ∀ i, w i + 3 * outLoad D w i = (∑ j : V, w j) + 1)
    (hv : ∀ i, v i + 3 * inLoad D v i = (∑ j : V, v j) + 1)
    (hcap_f : ∀ k, (∑ l ∈ outN D k, w l * h k l) ≤ nonEdgeLoad D v k)
    (hcap_b : ∀ l, (∑ k ∈ inN D l, v k * g l k) ≤ nonEdgeLoad D w l) :
    2 * (∑ j : V, w j) + (∑ i : V, (v i - w i) ^ 2) / 3 ≤
      ∑ k : V, ∑ l ∈ outN D k, v k * w l * ((h k l - 1) * (g l k - 1)) := by
  have hprod := reciprocal_prod_sum_ge H
  have hbud := twoEqualizer_cross_budget hf2 hw hv
  have hsum_h : (∑ k : V, ∑ l ∈ outN D k, v k * w l * h k l) ≤ nonEdgeQuad D v := by
    rw [nonEdgeQuad_eq_sum_nonEdgeLoad]
    refine sum_le_sum fun k _ => ?_
    have h1 : (∑ l ∈ outN D k, v k * w l * h k l) = v k * ∑ l ∈ outN D k, w l * h k l := by
      rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hcap_f k) (H.b_pos k).le
  have hsum_g : (∑ k : V, ∑ l ∈ outN D k, v k * w l * g l k) ≤ nonEdgeQuad D w := by
    have hswap : (∑ k : V, ∑ l ∈ outN D k, v k * w l * g l k) =
        ∑ l : V, w l * ∑ k ∈ inN D l, v k * g l k := by
      simp_rw [outN, inN, sum_filter, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
      by_cases hkl : D k l
      · simp [hkl]; ring
      · simp [hkl]
    rw [hswap, nonEdgeQuad_eq_sum_nonEdgeLoad]
    refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hcap_b l) (H.a_pos l).le
  have hsum_1 : (∑ k : V, ∑ l ∈ outN D k, v k * w l) = ∑ k : V, v k * outLoad D w k := by
    refine sum_congr rfl fun k _ => ?_
    unfold outLoad; rw [mul_sum]
  have hexp :
      (∑ k : V, ∑ l ∈ outN D k, v k * w l * ((h k l - 1) * (g l k - 1))) =
        (∑ k : V, ∑ l ∈ outN D k, v k * w l * (h k l * g l k)) -
        (∑ k : V, ∑ l ∈ outN D k, v k * w l * h k l) -
        (∑ k : V, ∑ l ∈ outN D k, v k * w l * g l k) +
        (∑ k : V, ∑ l ∈ outN D k, v k * w l) := by
    simp_rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  linarith

end

end LeanCH.DirectCapstone
