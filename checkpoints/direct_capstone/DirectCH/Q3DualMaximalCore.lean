import checkpoints.direct_capstone.DirectCH.Q3ClosureCore

/-! # Maximal `3`-Free Dual-Balanced `(D, w, μ)` Single-Leaf Core for Full Literal `CH(3)`

Unlike thinning to an unweighted `r`-out-regular subgraph (which sacrifices maximality `N₂⁺ = N₂⁻ = B`,
symmetry `E = F`, and weighted proper-subset induction), inducting directly on the minimum vertex
order `n` of a counterexample to **Weighted `CH(3)`** (`∀ w ≥ 0, ∑ w > 0 → ∃ v ∈ supp w, 3 w(N⁺(v)) < ∑ w`)
retains **100% of all structural locks simultaneously**:

1. **Unconditional Real-Weighted Seymour (`real_weighted_snc`):**
   Lifts `OAI.SeymourSecondNeighborhood.exists_goodVertex` via independent-set blowup and rational
   approximation to arbitrary nonnegative real weights on any finite nonempty oriented digraph.
2. **Maximal `3`-Free Extension (`exists_maximal_3free_extension`):**
   Every `3`-free digraph extends to a maximal `3`-free digraph where `N₂⁺(v) = N₂⁻(v) = B_v`
   (every non-edge is a directed `4`-cycle diagonal, `E = F`, zero unreached non-edges).
3. **Exact Weighted Stationary Distribution, Weighted Theorem J, & Exact Weighted Uncapped Poisson
   Equation (`exists_weighted_stationary_and_poisson`):**
   On any strongly connected digraph with exact stochastic weights `w > 0` (`∑_{outN v} w = 1`),
   proves existence of strictly positive stationary `π`, strict Weighted Theorem J
   (`1 ≤ ∑ π_v w(N⁻(v))`, with equality iff `w(N⁻(v)) = 1` everywhere), and the exact uncapped
   Poisson potential `h ≥ 0` (`h u0 = 0`, `h v - ∑_{outN v} w_u h_u = b v`).
4. **Master Dual-Balanced Maximal-`3`-Free Reduction (`literal_CH3_of_dual_maximal_core`):**
   Reduces full literal `CH(3)` (`∀ n r G, 0 < n → 0 < r → n ≤ 3r → ...`) directly to ruling out
   ONE strongly connected, maximal `3`-free, domination-free digraph `(V, D)` equipped with strictly
   positive primal-dual weights `w > 0, μ > 0` (`∑ w = ∑ μ ≤ 3`, `A w = 1`, `Aᵀ μ = 1`, `w ≠ μ`),
   full weighted inductive `CH(3)` on every proper subset (forward and reverse), strict bounds
   `2/3 < w(B_v)`, `w(I_v) + w_v < 4/3`, `2/3 < μ(B_v)`, `μ(H_v) + μ_v < 4/3` everywhere, real-weighted
   SNC witnesses, and exact weighted uncapped Poisson potentials on BOTH `(D, w)` and `(D^rev, μ)`!
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.Q3DualMaximalCore

open Finset
open scoped Classical
open LeanCH.DirectCapstone.ResidualFlow
open LeanCH.DirectCapstone.HarmonicBootstrap
open LeanCH.DirectCapstone.Q3ClosureCore

noncomputable section

/-! ## Section 1: Unconditional Real-Weighted Seymour Second Neighborhood Theorem -/

section RealWeightedSNC

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Natural-weighted Seymour Second Neighborhood Theorem via independent-set blowup of
`OAI.SeymourSecondNeighborhood.exists_goodVertex`. -/
theorem nat_weighted_snc {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (k : V → ℕ) (hk_pos : ∃ v : V, 0 < k v) :
    ∃ v : V, 0 < k v ∧ (∑ u ∈ outN D v, k u) ≤ ∑ z ∈ secondOutN D v, k z := by
  let W := Σ v : V, Fin (k v)
  let DW : W → W → Prop := fun x y => D x.1 y.1
  obtain ⟨v0, hv0⟩ := hk_pos
  have : Nonempty W := ⟨⟨v0, ⟨0, hv0⟩⟩⟩
  have horiW : OAI.SeymourSecondNeighborhood.IsOriented DW :=
    ⟨fun x hxx => isQFree_irrefl (by omega) hf2 x.1 hxx,
     fun {_ _} hxy hyx => isQFree_asymm (le_refl 2) hf2 hxy hyx⟩
  obtain ⟨⟨v, iv⟩, hgood⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex DW horiW
  dsimp only [OAI.SeymourSecondNeighborhood.GoodVertex] at hgood
  have h1_eq : OAI.SeymourSecondNeighborhood.firstNeighbors DW ⟨v, iv⟩ =
      (outN D v).sigma (fun u => (univ : Finset (Fin (k u)))) := by
    ext ⟨u, iu⟩
    rw [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, Finset.mem_sigma, mem_outN]
    simp [DW]
  have h2_sub : OAI.SeymourSecondNeighborhood.secondNeighbors DW ⟨v, iv⟩ ⊆
      (secondOutN D v).sigma (fun z => (univ : Finset (Fin (k z)))) := by
    intro ⟨z, iz⟩ hz
    obtain ⟨_, hnvz, ⟨u, _⟩, hvu, huz⟩ := OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp hz
    have hne : z ≠ v := fun heq => isQFree_asymm (le_refl 2) hf2 hvu (heq ▸ huz)
    exact mem_sigma.mpr ⟨mem_secondOutN.mpr ⟨hne, hnvz, u, hvu, huz⟩, mem_univ iz⟩
  have h1_card : (OAI.SeymourSecondNeighborhood.firstNeighbors DW ⟨v, iv⟩).card = ∑ u ∈ outN D v, k u := by
    rw [h1_eq, card_sigma]
    refine sum_congr rfl fun u _ => by rw [card_univ, Fintype.card_fin]
  have h2_card : (OAI.SeymourSecondNeighborhood.secondNeighbors DW ⟨v, iv⟩).card ≤ ∑ z ∈ secondOutN D v, k z := by
    calc (OAI.SeymourSecondNeighborhood.secondNeighbors DW ⟨v, iv⟩).card
        ≤ ((secondOutN D v).sigma (fun z => (univ : Finset (Fin (k z))))).card := card_le_card h2_sub
      _ = ∑ z ∈ secondOutN D v, k z := by
          rw [card_sigma]
          refine sum_congr rfl fun z _ => by rw [card_univ, Fintype.card_fin]
  exact ⟨v, Fin.pos iv, by omega⟩

/-- **Unconditional Real-Weighted Seymour Second Neighborhood Theorem:**
For EVERY finite nonempty oriented digraph `(V, D)` (`IsQFree D 2`) and EVERY nonnegative real
weight `w : V → ℝ` with `∃ v, 0 < w v`, there exists `v ∈ supp(w)` with
`∑ u ∈ outN D v, w u ≤ ∑ z ∈ secondOutN D v, w z`! -/
theorem real_weighted_snc {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hpos : ∃ v : V, 0 < w v) :
    ∃ v : V, 0 < w v ∧ (∑ u ∈ outN D v, w u) ≤ ∑ z ∈ secondOutN D v, w z := by
  by_contra hall
  push Not at hall
  let S : Finset V := univ.filter fun v => 0 < w v
  have hSne : S.Nonempty := by
    obtain ⟨v0, hv0⟩ := hpos; exact ⟨v0, mem_filter.mpr ⟨mem_univ v0, hv0⟩⟩
  let gap : V → ℝ := fun v => (∑ u ∈ outN D v, w u) - ∑ z ∈ secondOutN D v, w z
  obtain ⟨vMin, hvMinS, hvMin_le⟩ := exists_min_image S gap hSne
  have hδ : 0 < gap vMin := sub_pos.mpr (hall vMin (mem_filter.mp hvMinS).2)
  obtain ⟨v0, hv0⟩ := hpos
  obtain ⟨N1, hN1⟩ := exists_nat_gt ((Fintype.card V : ℝ) / gap vMin)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (1 / w v0)
  let N : ℕ := max N1 N2 + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_pos _)
  have hN_gap : (Fintype.card V : ℝ) < (N : ℝ) * gap vMin := by
    have hgt : (Fintype.card V : ℝ) / gap vMin < (N : ℝ) :=
      lt_of_lt_of_le hN1 (by exact_mod_cast le_trans (le_max_left N1 N2) (Nat.le_succ _))
    exact (div_lt_iff₀ hδ).mp hgt
  have hN_v0 : (1 : ℝ) < (N : ℝ) * w v0 := by
    have hgt : 1 / w v0 < (N : ℝ) :=
      lt_of_lt_of_le hN2 (by exact_mod_cast le_trans (le_max_right N1 N2) (Nat.le_succ _))
    exact (div_lt_iff₀ hv0).mp hgt
  let k : V → ℕ := fun v => Nat.floor ((N : ℝ) * w v)
  have hk_v0 : 0 < k v0 := Nat.floor_pos.mpr hN_v0.le
  obtain ⟨v, hkv, hv_ineq⟩ := nat_weighted_snc hf2 k ⟨v0, hk_v0⟩
  have hkv_pos : 0 < w v := by
    by_contra hle
    have hw0 : w v = 0 := le_antisymm (not_lt.mp hle) (hw v)
    have hk0 : k v = 0 := by dsimp only [k]; rw [hw0, mul_zero, Nat.floor_zero]
    omega
  have hvS : v ∈ S := mem_filter.mpr ⟨mem_univ v, hkv_pos⟩
  have h1 : (N : ℝ) * ∑ u ∈ outN D v, w u ≤ (∑ u ∈ outN D v, (k u : ℝ)) + ((outN D v).card : ℝ) := by
    rw [mul_sum]
    have hones : ∑ _x ∈ outN D v, (1 : ℝ) = ((outN D v).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    calc ∑ u ∈ outN D v, (N : ℝ) * w u
        ≤ ∑ u ∈ outN D v, ((k u : ℝ) + 1) := sum_le_sum fun u _ => (Nat.lt_floor_add_one _).le
      _ = (∑ u ∈ outN D v, (k u : ℝ)) + ∑ _u ∈ outN D v, (1 : ℝ) := sum_add_distrib
      _ = (∑ u ∈ outN D v, (k u : ℝ)) + ((outN D v).card : ℝ) := by rw [hones]
  have h2 : (∑ z ∈ secondOutN D v, (k z : ℝ)) ≤ (N : ℝ) * ∑ z ∈ secondOutN D v, w z := by
    rw [mul_sum]
    exact sum_le_sum fun z _ => Nat.floor_le (mul_nonneg hN_pos.le (hw z))
  have hv_ineqR : (∑ u ∈ outN D v, (k u : ℝ)) ≤ ∑ z ∈ secondOutN D v, (k z : ℝ) := by
    exact_mod_cast hv_ineq
  have hcard_le : ((outN D v).card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast card_le_univ _
  have hgap_ge : gap vMin ≤ gap v := hvMin_le v hvS
  have hmul_gap : (N : ℝ) * gap vMin ≤ (N : ℝ) * gap v := mul_le_mul_of_nonneg_left hgap_ge hN_pos.le
  dsimp only [gap] at hmul_gap
  linarith

end RealWeightedSNC

/-! ## Section 2: Maximal `3`-Free Extension (`N₂⁺ = N₂⁻ = B`) -/

section Maximal3Free

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Maximal `3`-Free Extension:**
Every `3`-free digraph `D` on finite `V` extends to a `3`-free supergraph `D'` (`∀ u v, D u v → D' u v`)
in which EVERY non-adjacent pair `{u, v}` has directed `2`-paths in BOTH directions:
`secondOutN D' v = univ \ insert v (outN D' v ∪ inN D' v)` and `u ∈ secondOutN D' v ↔ v ∈ secondOutN D' u`. -/
theorem exists_maximal_3free_extension (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3) :
    ∃ (D' : V → V → Prop) (_ : DecidableRel D'),
      (∀ u v, D u v → D' u v) ∧
      IsQFree D' 3 ∧
      (∀ v : V, secondOutN D' v = univ \ insert v (outN D' v ∪ inN D' v)) ∧
      (∀ u v : V, u ∈ secondOutN D' v ↔ v ∈ secondOutN D' u) := by
  let decRel : (V → V → Bool) → (V → V → Prop) := fun B u v => B u v = true
  let cands : Finset (V → V → Bool) :=
    univ.filter fun B => (∀ u v, D u v → decRel B u v) ∧ IsQFree (decRel B) 3
  let B0 : V → V → Bool := fun u v => decide (D u v)
  have hB0_eq : decRel B0 = D := by funext u v; simp [decRel, B0]
  have hcands_ne : cands.Nonempty :=
    ⟨B0, mem_filter.mpr ⟨mem_univ B0, fun _ _ h => by rwa [hB0_eq], hB0_eq ▸ hf⟩⟩
  let edgeCount : (V → V → Bool) → ℕ := fun B => ∑ u : V, (univ.filter fun v => B u v = true).card
  obtain ⟨Bmax, hBmax_mem, hBmax_ge⟩ := exists_max_image cands edgeCount hcands_ne
  let D' : V → V → Prop := decRel Bmax
  have hsub : ∀ u v, D u v → D' u v := (mem_filter.mp hBmax_mem).2.1
  have hfree' : IsQFree D' 3 := (mem_filter.mp hBmax_mem).2.2
  have hf2' : IsQFree D' 2 := fun k hk h => hfree' k hk (by omega)
  have hmax : ∀ u v : V, u ≠ v → ¬ D' u v → ¬ D' v u → v ∈ secondOutN D' u := by
    intro u v huv hnuv hnvu
    -- Adding the arc `v → u` MUST create a closed walk of length `≤ 3`, which forces `u → w → v`!
    let B' : V → V → Bool := fun x y => if x = v ∧ y = u then true else Bmax x y
    have hB'_sub : ∀ x y, D' x y → decRel B' x y := fun x y hxy => by
      dsimp only [decRel, B']; split_ifs; rfl; exact hxy
    have hB'_gt : edgeCount Bmax < edgeCount B' := by
      dsimp only [edgeCount]
      refine Finset.sum_lt_sum ?_ ⟨v, mem_univ v, ?_⟩
      · intro x _
        exact card_le_card fun y hy => mem_filter.mpr ⟨mem_univ y, hB'_sub x y (mem_filter.mp hy).2⟩
      · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy =>
          mem_filter.mpr ⟨mem_univ y, hB'_sub v y (mem_filter.mp hy).2⟩, fun heq => ?_⟩)
        have hu_mem : u ∈ univ.filter fun y => B' v y = true :=
          mem_filter.mpr ⟨mem_univ u, by simp [B']⟩
        rw [← heq] at hu_mem
        exact hnvu (mem_filter.mp hu_mem).2
    have hnotfree : ¬ IsQFree (decRel B') 3 := fun hfB' => by
      have hmem' : B' ∈ cands := mem_filter.mpr ⟨mem_univ B', fun x y h => hB'_sub x y (hsub x y h), hfB'⟩
      have := hBmax_ge B' hmem'; omega
    -- Extract a closed walk of length `1 ≤ k ≤ 3` in `B'`, using the new arc `v → u`!
    have hwalk_old_or_new : ∀ a b : V, decRel B' a b → D' a b ∨ (a = v ∧ b = u) := fun a b hab => by
      dsimp only [decRel, B'] at hab
      split_ifs at hab with h; exact Or.inr h; exact Or.inl hab
    unfold IsQFree at hnotfree
    push Not at hnotfree
    obtain ⟨k, hk1, hk3, a, hw⟩ := hnotfree
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · obtain ⟨b, hab, rfl⟩ := hw
      rcases hwalk_old_or_new b b hab with h1 | ⟨rfl, h2⟩
      · exact absurd h1 (isQFree_irrefl (by omega) hf2' b)
      · exact absurd h2.symm huv
    · obtain ⟨b, hab, c, hbc, rfl⟩ := hw
      rcases hwalk_old_or_new c b hab with h1 | ⟨rfl, rfl⟩ <;>
      rcases hwalk_old_or_new b c hbc with h2 | ⟨h2a, h2b⟩
      · exact absurd h2 (isQFree_asymm (le_refl 2) hf2' h1)
      · exact absurd h1 (by subst h2a; subst h2b; exact hnuv)
      · exact absurd h2 hnuv
      · exact absurd h2a huv
    · obtain ⟨b, hab, c, hbc, d, hcd, rfl⟩ := hw
      rcases hwalk_old_or_new d b hab with h1 | ⟨hdv, hbu⟩ <;>
      rcases hwalk_old_or_new b c hbc with h2 | ⟨hbv, hcu⟩ <;>
      rcases hwalk_old_or_new c d hcd with h3 | ⟨hcv, hdu⟩
      · exact absurd h3 (isQFree_no_tri hfree' h1 h2)
      · subst hcv; subst hdu; exact mem_secondOutN.mpr ⟨huv.symm, hnuv, b, h1, h2⟩
      · subst hbv; subst hcu; exact mem_secondOutN.mpr ⟨huv.symm, hnuv, d, h3, h1⟩
      · exact absurd (hcu.symm.trans hcv) huv
      · subst hdv; subst hbu; exact mem_secondOutN.mpr ⟨huv.symm, hnuv, c, h2, h3⟩
      · exact absurd (hdv.symm.trans hdu).symm huv
      · exact absurd (hbu.symm.trans hbv) huv
      · exact absurd (hbu.symm.trans hbv) huv
  have hB_eq : ∀ v : V, secondOutN D' v = univ \ insert v (outN D' v ∪ inN D' v) := fun v => by
    ext z
    simp only [mem_secondOutN, mem_sdiff, mem_univ, true_and, mem_insert, mem_union, mem_outN, mem_inN]
    constructor
    · rintro ⟨hne, hnvz, y, hvy, hyz⟩ hm
      rcases hm with rfl | h1
      · exact hne rfl
      · rcases h1 with h2 | h3
        · exact hnvz h2
        · exact isQFree_no_tri hfree' hvy hyz h3
    · intro hnot
      push Not at hnot
      exact mem_secondOutN.mp (hmax v z hnot.1.symm hnot.2.1 hnot.2.2)
  have hsymm : ∀ u v : V, u ∈ secondOutN D' v ↔ v ∈ secondOutN D' u := fun u v => by
    rw [hB_eq v, hB_eq u]
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_union, mem_outN, mem_inN]
    tauto
  exact ⟨D', inferInstance, hsub, hfree', hB_eq, hsymm⟩

end Maximal3Free

/-! ## Section 3: Weighted Stationary Distribution, Weighted Theorem J, & Exact Weighted Poisson -/

section WeightedMarkovPoisson

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma constant_of_weighted_harmonic_sc {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (hw : ∀ v, 0 < w v) (hrow : ∀ v, (∑ u ∈ outN D v, w u) = 1)
    (hsc : IsStronglyConnected D)
    {h : V → ℝ} (hh : ∀ v : V, h v - (∑ u ∈ outN D v, w u * h u) = 0)
    (a b : V) : h a = h b := by
  have : Nonempty V := ⟨a⟩
  obtain ⟨uMax, _, hmax⟩ := exists_max_image univ h univ_nonempty
  have hwalk_eq : ∀ {k : ℕ} {x y : V}, hasWalk D k x y → h x = h uMax → h y = h uMax := by
    intro k
    induction k with
    | zero => intro x y h0 hx; subst h0; exact hx
    | succ k ih =>
      intro x y ⟨z, hxz, hzy⟩ hx
      have hdiff0 : ∑ u ∈ outN D x, w u * (h uMax - h u) = 0 := by
        have hx1 := hh x; rw [hx] at hx1
        have h1 : ∑ u ∈ outN D x, w u * (h uMax - h u) =
            (∑ u ∈ outN D x, w u) * h uMax - ∑ u ∈ outN D x, w u * h u := by
          simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
        rw [h1, hrow x, one_mul]; linarith
      have hall := (sum_eq_zero_iff_of_nonneg fun u _ =>
        mul_nonneg (hw u).le (sub_nonneg.mpr (hmax u (mem_univ u)))).mp hdiff0
      have hz0 := hall z (mem_outN.mpr hxz)
      have hsub0 : h uMax - h z = 0 := (mul_eq_zero.mp hz0).resolve_left (hw z).ne'
      exact ih hzy (by linarith)
  obtain ⟨ka, hka⟩ := hsc uMax a
  obtain ⟨kb, hkb⟩ := hsc uMax b
  rw [hwalk_eq hka rfl, hwalk_eq hkb rfl]

/-- **Weighted Stationary Existence, Weighted Theorem J, & Exact Weighted Uncapped Poisson Equation:**
On ANY finite nonempty strongly connected digraph `(V, D)` with strictly positive exact-1 weights
`w : V → ℝ` (`∀ v, 0 < w v` and `∀ v, ∑ u ∈ outN D v, w u = 1`):
1. There exists a strictly positive stationary distribution `π : V → ℝ` (`∀ v, 0 < π v`, `∑ π = 1`,
   `∀ v, (∑ u ∈ inN D v, π u) * w v = π v`),
2. **Weighted Theorem J:** `1 ≤ ∑ v, π v * (∑ u ∈ inN D v, w u)`, with equality iff
   `∀ v, ∑ u ∈ inN D v, w u = 1`,
3. **Exact Weighted Uncapped Poisson Equation:** for ANY zero-mean forcing `b` (`∑ v, π v * b v = 0`),
   there exists `h : V → ℝ` with `∀ v, 0 ≤ h v`, `∃ u0, h u0 = 0`, and
   `∀ v, h v - ∑ u ∈ outN D v, w u * h u = b v`! -/
theorem exists_weighted_stationary_and_poisson [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    (hsc : IsStronglyConnected D) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (hrow : ∀ v, (∑ u ∈ outN D v, w u) = 1) :
    ∃ π : V → ℝ,
      (∀ v, 0 < π v) ∧ (∑ v : V, π v = 1) ∧
      (∀ v, (∑ u ∈ inN D v, π u) * w v = π v) ∧
      ((1 : ℝ) ≤ ∑ v : V, π v * (∑ u ∈ inN D v, w u)) ∧
      ((∑ v : V, π v * (∑ u ∈ inN D v, w u) = 1) → ∀ v : V, (∑ u ∈ inN D v, w u) = 1) ∧
      (∀ b : V → ℝ, (∑ v : V, π v * b v = 0) →
        ∃ h : V → ℝ, (∀ v, 0 ≤ h v) ∧ (∃ u0 : V, h u0 = 0) ∧
          ∀ v : V, h v - (∑ u ∈ outN D v, w u * h u) = b v) := by
  -- Step 1: Stationary distribution `π` via `LeanCH.BR.FiniteDual.fair_of_no_bad`:
  let M : V → V → ℝ := fun u v => (if D u v then w v else 0) - if u = v then 1 else 0
  have hno_bad : ¬ ∃ y ∈ LeanCH.BR.FiniteDual.simplex (V := V),
      ∀ u : V, LeanCH.BR.FiniteDual.row M y u < 0 := by
    rintro ⟨y, _, hy⟩
    obtain ⟨uMin, _, hmin⟩ := exists_min_image univ y univ_nonempty
    have hge : 0 ≤ LeanCH.BR.FiniteDual.row M y uMin := by
      have h1 : LeanCH.BR.FiniteDual.row M y uMin = (∑ v ∈ outN D uMin, w v * y v) - y uMin := by
        unfold LeanCH.BR.FiniteDual.row M
        simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, ↓reduceIte]
        congr 1
        rw [← sum_filter]
        refine sum_congr (by ext v; simp [mem_outN]) fun _ _ => rfl
      rw [h1]
      have hle : y uMin ≤ ∑ v ∈ outN D uMin, w v * y v := by
        calc y uMin = (∑ v ∈ outN D uMin, w v) * y uMin := by rw [hrow uMin, one_mul]
          _ = ∑ v ∈ outN D uMin, w v * y uMin := sum_mul _ _ _
          _ ≤ ∑ v ∈ outN D uMin, w v * y v := sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (hmin v (mem_univ v)) (hw v).le
      linarith
    linarith [hy uMin]
  obtain ⟨π, ⟨hπnn, hπsum⟩, hcolnn⟩ := LeanCH.BR.FiniteDual.fair_of_no_bad M hno_bad
  have hcol_eq : ∀ v : V, LeanCH.BR.FiniteDual.col M π v = (∑ u ∈ inN D v, π u) * w v - π v := fun v => by
    unfold LeanCH.BR.FiniteDual.col M
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, mul_one, sum_ite_eq', mem_univ, ↓reduceIte]
    congr 1
    rw [sum_mul, ← sum_filter]
    refine sum_congr (by ext u; simp [mem_inN]) fun _ _ => rfl
  have hsum_col0 : ∑ v : V, ((∑ u ∈ inN D v, π u) * w v - π v) = 0 := by
    rw [sum_sub_distrib, hπsum]
    have h1 : (∑ v : V, (∑ u ∈ inN D v, π u) * w v) = ∑ u : V, π u * (∑ v ∈ outN D u, w v) := by
      have ha : (∑ v : V, (∑ u ∈ inN D v, π u) * w v) = ∑ v : V, ∑ u : V, if D u v then π u * w v else 0 :=
        sum_congr rfl fun v _ => by
          rw [sum_mul, ← sum_filter]; refine sum_congr (by ext u; simp [mem_inN]) fun _ _ => rfl
      have hb : (∑ u : V, π u * (∑ v ∈ outN D u, w v)) = ∑ u : V, ∑ v : V, if D u v then π u * w v else 0 :=
        sum_congr rfl fun u _ => by
          rw [mul_sum, ← sum_filter]; refine sum_congr (by ext v; simp [mem_outN]) fun _ _ => rfl
      rw [ha, hb, sum_comm]
    rw [h1]
    simp_rw [hrow, mul_one]
    rw [hπsum, sub_self]
  have hcol_ge0 : ∀ v : V, 0 ≤ (∑ u ∈ inN D v, π u) * w v - π v := fun v => by
    rw [← hcol_eq v]; exact hcolnn v
  have hstat : ∀ v : V, (∑ u ∈ inN D v, π u) * w v = π v := fun v => by
    have hall0 := (sum_eq_zero_iff_of_nonneg fun x _ => hcol_ge0 x).mp hsum_col0
    linarith [hall0 v (mem_univ v)]
  -- Strong connectivity forces `π v > 0` for every `v`:
  have hπpos : ∀ v : V, 0 < π v := fun v => by
    have hex : ∃ u : V, 0 < π u := by
      by_contra hall; push Not at hall
      have h0 : ∑ u : V, π u ≤ 0 := sum_nonpos fun u _ => hall u
      linarith
    obtain ⟨u, hu⟩ := hex
    obtain ⟨k, hwalk⟩ := hsc u v
    have hprop : ∀ {m : ℕ} {x y : V}, hasWalk D m x y → 0 < π x → 0 < π y := by
      intro m; induction m with
      | zero => intro x y h0 hx; subst h0; exact hx
      | succ m ih =>
        intro x y ⟨z, hxz, hzy⟩ hx
        have hle : π x ≤ ∑ t ∈ inN D z, π t :=
          single_le_sum (fun t _ => hπnn t) (mem_inN.mpr hxz)
        have hzp : 0 < π z := by
          rw [← hstat z]; exact mul_pos (lt_of_lt_of_le hx hle) (hw z)
        exact ih hzy hzp
    exact hprop hwalk hu
  -- Step 2: Weighted Theorem J (and strict equality characterization!):
  let f : V → ℝ := fun v => π v / w v
  have hfpos : ∀ v : V, 0 < f v := fun v => div_pos (hπpos v) (hw v)
  have hlog_nn : ∀ u : V, ∀ v ∈ outN D u,
      0 ≤ (π v * w u - π u * w v) - (π u * w v * Real.log (f v) - π u * w v * Real.log (f u)) := fun u v _ => by
    have hfu := hfpos u; have hfv := hfpos v
    have hrat := Real.log_le_sub_one_of_pos (div_pos hfv hfu)
    rw [Real.log_div hfv.ne' hfu.ne'] at hrat
    have hcoeff : 0 < π u * w v := mul_pos (hπpos u) (hw v)
    have hmul := mul_le_mul_of_nonneg_left hrat hcoeff.le
    have hident : π u * w v * (f v / f u - 1) = π v * w u - π u * w v := by
      dsimp only [f]; field_simp [(hw u).ne', (hw v).ne', (hπpos u).ne']
    linarith
  have hlog_sum0 : ∑ u : V, ∑ v ∈ outN D u, (π u * w v * Real.log (f v) - π u * w v * Real.log (f u)) = 0 := by
    simp only [sum_sub_distrib]
    have h1 : (∑ u : V, ∑ v ∈ outN D u, π u * w v * Real.log (f v)) = ∑ v : V, π v * Real.log (f v) := by
      have ha : (∑ u : V, ∑ v ∈ outN D u, π u * w v * Real.log (f v)) =
          ∑ u : V, ∑ v : V, if D u v then π u * w v * Real.log (f v) else 0 :=
        sum_congr rfl fun u _ => by rw [← sum_filter]; refine sum_congr (by ext v; simp [mem_outN]) fun _ _ => rfl
      rw [ha, sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter]
      have hfil : univ.filter (fun u => D u v) = inN D v := by ext u; simp [mem_inN]
      rw [hfil]
      have hfac : ∑ u ∈ inN D v, π u * w v * Real.log (f v) =
          ((∑ u ∈ inN D v, π u) * w v) * Real.log (f v) := by
        rw [sum_mul, sum_mul]
      rw [hfac, hstat v]
    have h2 : (∑ u : V, ∑ v ∈ outN D u, π u * w v * Real.log (f u)) = ∑ u : V, π u * Real.log (f u) :=
      sum_congr rfl fun u _ => by
        have hfac : ∑ v ∈ outN D u, π u * w v * Real.log (f u) =
            π u * (∑ v ∈ outN D u, w v) * Real.log (f u) := by
          rw [mul_sum, sum_mul]
        rw [hfac, hrow u, mul_one]
    rw [h1, h2, sub_self]
  have hlin_sum : (∑ u : V, ∑ v ∈ outN D u, (π v * w u - π u * w v)) =
      (∑ v : V, π v * (∑ u ∈ inN D v, w u)) - 1 := by
    simp only [sum_sub_distrib]
    have h1 : (∑ u : V, ∑ v ∈ outN D u, π v * w u) = ∑ v : V, π v * (∑ u ∈ inN D v, w u) := by
      have ha : (∑ u : V, ∑ v ∈ outN D u, π v * w u) = ∑ u : V, ∑ v : V, if D u v then π v * w u else 0 :=
        sum_congr rfl fun u _ => by rw [← sum_filter]; refine sum_congr (by ext v; simp [mem_outN]) fun _ _ => rfl
      rw [ha, sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum, ← sum_filter]; refine sum_congr (by ext u; simp [mem_inN]) fun _ _ => rfl
    have h2 : (∑ u : V, ∑ v ∈ outN D u, π u * w v) = 1 := by
      have hrow' : ∀ u : V, (∑ v ∈ outN D u, π u * w v) = π u := fun u => by
        rw [← mul_sum, hrow u, mul_one]
      rw [sum_congr rfl fun u _ => hrow' u, hπsum]
    rw [h1, h2]
  have htot_eq : (∑ u : V, ∑ v ∈ outN D u,
      ((π v * w u - π u * w v) - (π u * w v * Real.log (f v) - π u * w v * Real.log (f u)))) =
      (∑ v : V, π v * (∑ u ∈ inN D v, w u)) - 1 := by
    have h1 : ∀ u : V, ∑ v ∈ outN D u,
        ((π v * w u - π u * w v) - (π u * w v * Real.log (f v) - π u * w v * Real.log (f u))) =
        (∑ v ∈ outN D u, (π v * w u - π u * w v)) -
        ∑ v ∈ outN D u, (π u * w v * Real.log (f v) - π u * w v * Real.log (f u)) :=
      fun u => by rw [sum_sub_distrib]
    rw [sum_congr rfl fun u _ => h1 u, sum_sub_distrib, hlin_sum, hlog_sum0, sub_zero]
  have hJ_ge : (1 : ℝ) ≤ ∑ v : V, π v * (∑ u ∈ inN D v, w u) := by
    have hnn : 0 ≤ ∑ u : V, ∑ v ∈ outN D u,
        ((π v * w u - π u * w v) - (π u * w v * Real.log (f v) - π u * w v * Real.log (f u))) :=
      sum_nonneg fun u _ => sum_nonneg fun v hv => hlog_nn u v hv
    linarith
  have hJ_eq_imp : (∑ v : V, π v * (∑ u ∈ inN D v, w u) = 1) → ∀ v : V, (∑ u ∈ inN D v, w u) = 1 := by
    intro hEq
    have htot0 : ∑ u : V, ∑ v ∈ outN D u,
        ((π v * w u - π u * w v) - (π u * w v * Real.log (f v) - π u * w v * Real.log (f u))) = 0 := by
      rw [htot_eq, hEq, sub_self]
    have hall_u := (sum_eq_zero_iff_of_nonneg fun u _ => sum_nonneg fun v hv => hlog_nn u v hv).mp htot0
    have hf_arc : ∀ u v : V, D u v → f u = f v := fun u v huv => by
      have hall_v := (sum_eq_zero_iff_of_nonneg fun t ht => hlog_nn u t ht).mp (hall_u u (mem_univ u))
      have heq0 := hall_v v (mem_outN.mpr huv)
      have hfu := hfpos u; have hfv := hfpos v
      by_contra hne
      have hdiv_ne1 : f v / f u ≠ 1 := fun h1 => hne (by have := (div_eq_one_iff_eq hfu.ne').mp h1; exact this.symm)
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hfv hfu) hdiv_ne1
      rw [Real.log_div hfv.ne' hfu.ne'] at hlt
      have hcoeff : 0 < π u * w v := mul_pos (hπpos u) (hw v)
      have hmul := mul_lt_mul_of_pos_left hlt hcoeff
      have hident : π u * w v * (f v / f u - 1) = π v * w u - π u * w v := by
        dsimp only [f]; field_simp [(hw u).ne', (hw v).ne', (hπpos u).ne']
      linarith
    have hf_const : ∀ u v : V, f u = f v := fun u v => by
      obtain ⟨k, hwalk⟩ := hsc u v
      have hprop : ∀ {m : ℕ} {x y : V}, hasWalk D m x y → f x = f y := by
        intro m; induction m with
        | zero => intro x y h0; subst h0; rfl
        | succ m ih => intro x y ⟨z, hxz, hzy⟩; exact (hf_arc x z hxz).trans (ih hzy)
      exact hprop hwalk
    intro v
    have hπ_rew : ∀ u : V, π u = f v * w u := fun u => by
      have hfu := hf_const u v
      dsimp only [f] at hfu
      have := congrArg (· * w u) hfu
      simpa [div_mul_cancel₀ _ (hw u).ne'] using this
    have hsum := hstat v
    have hrew : (∑ u ∈ inN D v, π u) = f v * ∑ u ∈ inN D v, w u := by
      rw [sum_congr rfl fun u _ => hπ_rew u, ← mul_sum]
    rw [hrew, hπ_rew v] at hsum
    have hcancel : f v * ((∑ u ∈ inN D v, w u) * w v) = f v * w v := by linarith
    have hwv := mul_left_cancel₀ (hfpos v).ne' hcancel
    have h1 : (∑ u ∈ inN D v, w u) * w v = 1 * w v := by linarith
    exact mul_right_cancel₀ (hw v).ne' h1
  -- Step 3: Exact Weighted Uncapped Poisson Equation via rank-nullity on `T`:
  refine ⟨π, hπpos, hπsum, hstat, hJ_ge, hJ_eq_imp, fun b hb => ?_⟩
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun g v => g v - ∑ u ∈ outN D v, w u * g u
      map_add' := fun f1 f2 => by
        funext v; simp only [Pi.add_apply, mul_add, sum_add_distrib]; ring
      map_smul' := fun c f1 => by
        funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm, ← mul_sum]; ring }
  let φ : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∑ v : V, π v * g v
      map_add' := fun f1 f2 => by simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun c f1 => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm, ← mul_sum] }
  have hrange_le : LinearMap.range T ≤ LinearMap.ker φ := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ v : V, π v * (g v - ∑ u ∈ outN D v, w u * g u) = 0
    simp_rw [mul_sub, sum_sub_distrib]
    have hswap : (∑ v : V, π v * ∑ u ∈ outN D v, w u * g u) = ∑ u : V, π u * g u := by
      have ha : (∑ v : V, π v * ∑ u ∈ outN D v, w u * g u) =
          ∑ v : V, ∑ u : V, if D v u then π v * (w u * g u) else 0 :=
        sum_congr rfl fun v _ => by
          rw [mul_sum, ← sum_filter]; refine sum_congr (by ext u; simp [mem_outN]) fun _ _ => rfl
      rw [ha, sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter]
      have hfil : univ.filter (fun v => D v u) = inN D u := by ext v; simp [mem_inN]
      rw [hfil]
      have hfac : ∑ v ∈ inN D u, π v * (w u * g u) = ((∑ v ∈ inN D u, π v) * w u) * g u := by
        rw [sum_mul, sum_mul]; refine sum_congr rfl fun _ _ => by ring
      rw [hfac, hstat u]
    rw [hswap, sub_self]
  let ones : V → ℝ := fun _ => 1
  have hker_eq : LinearMap.ker T = Submodule.span ℝ ({ones} : Set (V → ℝ)) := by
    apply le_antisymm
    · intro g hg
      rw [LinearMap.mem_ker] at hg
      have hh : ∀ v, g v - ∑ u ∈ outN D v, w u * g u = 0 := fun v => congrFun hg v
      let v0 : V := Classical.arbitrary V
      have hconst : g = g v0 • ones := by
        funext v; simp only [Pi.smul_apply, smul_eq_mul, ones, mul_one]
        exact constant_of_weighted_harmonic_sc hw hrow hsc hh v v0
      rw [hconst]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ones))
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      funext v
      change (1 : ℝ) - ∑ u ∈ outN D v, w u * 1 = 0
      simp only [mul_one, hrow v, sub_self]
  have hones_ne : ones ≠ 0 := fun h => by
    have := congrFun h (Classical.arbitrary V)
    simp only [ones, Pi.zero_apply] at this; norm_num at this
  have hker_dim : Module.finrank ℝ (LinearMap.ker T) = 1 := by
    rw [hker_eq, finrank_span_singleton hones_ne]
  have hφ_surj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]; intro c _; refine ⟨c • ones, ?_⟩
    change ∑ v : V, π v * (c * 1) = c
    simp only [mul_one]; rw [← sum_mul, hπsum, one_mul]
  have hrk_T := LinearMap.finrank_range_add_finrank_ker T
  have hrk_φ := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφ_surj, finrank_top, Module.finrank_self] at hrk_φ
  have hdim_eq : Module.finrank ℝ (LinearMap.range T) = Module.finrank ℝ (LinearMap.ker φ) := by omega
  have hrange_eq : LinearMap.range T = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hrange_le hdim_eq
  have hb_mem : b ∈ LinearMap.range T := by rw [hrange_eq, LinearMap.mem_ker]; exact hb
  obtain ⟨h0, hh0⟩ := hb_mem
  obtain ⟨u0, _, hu0_min⟩ := exists_min_image univ h0 univ_nonempty
  let h : V → ℝ := fun v => h0 v - h0 u0
  refine ⟨h, fun v => sub_nonneg.mpr (hu0_min v (mem_univ v)), ⟨u0, sub_self _⟩, fun v => ?_⟩
  have hv := congrFun hh0 v
  dsimp only [h]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hrow v, one_mul]
  change h0 v - ∑ u ∈ outN D v, w u * h0 u = b v at hv
  linarith

end WeightedMarkovPoisson

/-! ## Section 4: Master Dual-Balanced Maximal-`3`-Free Reduction of Full Literal `CH(3)` -/

section DualMaximalCore

/-- Weighted `CH(3)` on order `n`: every `3`-free digraph on `Fin n` with nonnegative weights
`w` of positive sum has a vertex in `supp(w)` with `3 * w(N⁺(v)) < ∑ w`. -/
def WeightedCH3At (n : ℕ) : Prop :=
  ∀ (D : Fin n → Fin n → Prop) [DecidableRel D],
    IsQFree D 3 →
    ∀ w : Fin n → ℝ, (∀ v, 0 ≤ w v) → (0 < ∑ v : Fin n, w v) →
      ∃ v : Fin n, 0 < w v ∧ 3 * (∑ u ∈ outN D v, w u) < ∑ x : Fin n, w x

private lemma weightedCH3_to_subset {n : ℕ} {D : Fin n → Fin n → Prop} [DecidableRel D]
    (hf : IsQFree D 3)
    (hIH : ∀ m < n, WeightedCH3At m)
    (X : Finset (Fin n)) (_hXne : X.Nonempty) (hXlt : X.card < n)
    (f : Fin n → ℝ) (hf_nn : ∀ x ∈ X, 0 ≤ f x) (hf_pos : 0 < ∑ x ∈ X, f x) :
    ∃ y ∈ X, 0 < f y ∧ 3 * (∑ u ∈ outN D y ∩ X, f u) < ∑ x ∈ X, f x := by
  let m := X.card
  let e : X ≃ Fin m := X.equivFin
  let DX : Fin m → Fin m → Prop := fun i j => D (e.symm i).1 (e.symm j).1
  have hfreeX : IsQFree DX 3 := fun k hk1 hk3 a hw => by
    have hlift : ∀ {k : ℕ} {x y : Fin m}, hasWalk DX k x y → hasWalk D k (e.symm x).1 (e.symm y).1 := by
      intro k; induction k with
      | zero => intro x y h; exact congrArg (fun t => (e.symm t).1) h
      | succ k ihk => intro x y ⟨z, hxz, hzy⟩; exact ⟨(e.symm z).1, hxz, ihk hzy⟩
    exact hf k hk1 hk3 (e.symm a).1 (hlift hw)
  let fX : Fin m → ℝ := fun i => f (e.symm i).1
  have hfX_sum : (∑ i : Fin m, fX i) = ∑ x ∈ X, f x := by
    rw [← Finset.sum_attach X f]
    exact Fintype.sum_equiv e.symm fX (fun x : X => f x.1) fun _ => rfl
  obtain ⟨i, hi_pos, hi_lt⟩ := hIH m hXlt DX hfreeX fX (fun i => hf_nn _ (e.symm i).2) (hfX_sum.symm ▸ hf_pos)
  refine ⟨(e.symm i).1, (e.symm i).2, hi_pos, ?_⟩
  have hout_eq : (∑ j ∈ outN DX i, fX j) = ∑ u ∈ outN D (e.symm i).1 ∩ X, f u := by
    have h1 : (∑ j ∈ outN DX i, fX j) = ∑ j : Fin m, if DX i j then fX j else 0 := by
      rw [← sum_filter]; refine sum_congr (by ext j; simp [mem_outN]) fun _ _ => rfl
    have h2 : (∑ u ∈ outN D (e.symm i).1 ∩ X, f u) = ∑ x : X, if D (e.symm i).1 x.1 then f x.1 else 0 := by
      have ha : (∑ u ∈ outN D (e.symm i).1 ∩ X, f u) = ∑ u ∈ X, if D (e.symm i).1 u then f u else 0 := by
        rw [← sum_filter]; refine sum_congr (by ext u; simp [mem_outN, and_comm]) fun _ _ => rfl
      rw [ha, ← Finset.sum_attach X (fun u => if D (e.symm i).1 u then f u else 0)]
      rfl
    rw [h1, h2]
    exact Fintype.sum_equiv e.symm (fun j => if DX i j then fX j else 0)
      (fun x : X => if D (e.symm i).1 x.1 then f x.1 else 0) fun _ => rfl
  rw [← hout_eq, ← hfX_sum]
  exact hi_lt

private lemma weightedCH3_to_subset_rev {n : ℕ} {D : Fin n → Fin n → Prop} [DecidableRel D]
    (hf : IsQFree D 3)
    (hIH : ∀ m < n, WeightedCH3At m)
    (X : Finset (Fin n)) (hXne : X.Nonempty) (hXlt : X.card < n)
    (f : Fin n → ℝ) (hf_nn : ∀ x ∈ X, 0 ≤ f x) (hf_pos : 0 < ∑ x ∈ X, f x) :
    ∃ y ∈ X, 0 < f y ∧ 3 * (∑ u ∈ inN D y ∩ X, f u) < ∑ x ∈ X, f x := by
  have hf_rev : IsQFree (revAdj D) 3 := isQFree_rev hf
  obtain ⟨y, hyX, hypos, hylt⟩ := weightedCH3_to_subset hf_rev hIH X hXne hXlt f hf_nn hf_pos
  have heq : outN (revAdj D) y = inN D y := by ext u; simp [mem_outN, mem_inN, revAdj]
  rw [heq] at hylt
  exact ⟨y, hyX, hypos, hylt⟩

/-- **Master Dual-Balanced Maximal-`3`-Free Reduction of Full Literal `CH(3)`:**
Full literal Caccetta–Häggkvist at `q = 3` (`∀ n r G, 0 < n → 0 < r → n ≤ 3r → ...`) reduces
with ZERO loss of structural data to ruling out ONE object `(V, D, w, μ)` satisfying ALL locks:
1. `D` is **maximal `3`-free**: `N₂⁺(v) = N₂⁻(v) = B_v = univ \ ({v} ∪ N⁺(v) ∪ N⁻(v))` (`E = F`),
2. `D` is **strongly connected** and **domination-free** (`u ≠ v, ¬ D u v → ¬ I_v ⊆ I_u` and
   `u ≠ v, ¬ D v u → ¬ O_v ⊆ O_u`),
3. **Primal-dual strictly positive exact-1 pair `(w, μ)`**: `w > 0`, `μ > 0`, `∑ w = ∑ μ ≤ 3`,
   `∀ v, ∑_{outN v} w = 1`, `∀ v, ∑_{inN v} μ = 1`, **`w ≠ μ`**,
4. **Full WEIGHTED inductive `CH(3)`** on every proper subset `X ⊂ V` (both forward & reverse),
5. **Pointwise strict mass bounds everywhere**: `2/3 < w(B_v)`, `w(I_v) + w v < 4/3`,
   `2/3 < μ(B_v)`, `μ(H_v) + μ v < 4/3`,
6. **Real-weighted SNC witnesses `v₁, v₂`**: `1 ≤ w(B_{v₁})`, `w(I_{v₁}) + w v₁ ≤ 1`,
   `1 ≤ μ(B_{v₂})`, `μ(H_{v₂}) + μ v₂ ≤ 1`,
7. **Exact weighted uncapped Poisson potentials** on BOTH `(D, w)` (stationary `π > 0`, strict drift
   `c_+ > ∑ π_v w_v > 0`, `h_+ ≥ 0`, `h_+(u₀) = 0`) and `(D^rev, μ)` (stationary `ρ > 0`, strict drift
   `c_- > ∑ ρ_v μ_v > 0`, `h_- ≥ 0`, `h_-(v₀) = 0`)! -/
theorem literal_CH3_of_dual_maximal_core
    (hCore : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (D : V → V → Prop) [DecidableRel D],
      IsQFree D 3 →
      (∀ v : V, secondOutN D v = univ \ insert v (outN D v ∪ inN D v)) →
      (∀ u v : V, u ∈ secondOutN D v ↔ v ∈ secondOutN D u) →
      IsStronglyConnected D →
      (∀ u v : V, u ≠ v → ¬ D u v → ¬ inN D v ⊆ inN D u) →
      (∀ u v : V, u ≠ v → ¬ D v u → ¬ outN D v ⊆ outN D u) →
      ∀ (w μ : V → ℝ),
        (∀ v, 0 < w v) → (∀ v, 0 < μ v) →
        (∑ v : V, w v) = (∑ v : V, μ v) →
        (∑ v : V, w v) ≤ 3 →
        (∀ v, (∑ u ∈ outN D v, w u) = 1) →
        (∀ v, (∑ u ∈ inN D v, μ u) = 1) →
        w ≠ μ →
        (∀ X : Finset V, X.Nonempty → X.card < Fintype.card V →
          ∀ f : V → ℝ, (∀ x ∈ X, 0 ≤ f x) → (0 < ∑ x ∈ X, f x) →
            (∃ y ∈ X, 0 < f y ∧ 3 * (∑ u ∈ outN D y ∩ X, f u) < ∑ x ∈ X, f x) ∧
            (∃ y ∈ X, 0 < f y ∧ 3 * (∑ u ∈ inN D y ∩ X, f u) < ∑ x ∈ X, f x)) →
        (∀ v : V, (2 / 3 : ℝ) < ∑ z ∈ secondOutN D v, w z) →
        (∀ v : V, (∑ u ∈ inN D v, w u) + w v < (4 / 3 : ℝ)) →
        (∀ v : V, (2 / 3 : ℝ) < ∑ z ∈ secondOutN D v, μ z) →
        (∀ v : V, (∑ u ∈ outN D v, μ u) + μ v < (4 / 3 : ℝ)) →
        (∃ v₁ : V, 1 ≤ (∑ z ∈ secondOutN D v₁, w z) ∧ (∑ u ∈ inN D v₁, w u) + w v₁ ≤ 1) →
        (∃ v₂ : V, 1 ≤ (∑ z ∈ secondOutN D v₂, μ z) ∧ (∑ u ∈ outN D v₂, μ u) + μ v₂ ≤ 1) →
        ∀ (π ρ : V → ℝ),
          (∀ v, 0 < π v) → (∑ v : V, π v = 1) → (∀ v, (∑ u ∈ inN D v, π u) * w v = π v) →
          (∀ v, 0 < ρ v) → (∑ v : V, ρ v = 1) → (∀ v, (∑ u ∈ outN D v, ρ u) * μ v = ρ v) →
          let cPlus : ℝ := ∑ v : V, π v * (1 - ∑ z ∈ secondOutN D v, w z)
          let cMinus : ℝ := ∑ v : V, ρ v * (1 - ∑ z ∈ secondOutN D v, μ z)
          (∑ v : V, π v * w v) < cPlus →
          (∑ v : V, ρ v * μ v) < cMinus →
          ∀ (hPlus hMinus : V → ℝ) (u0 v0 : V),
            (∀ v, 0 ≤ hPlus v) → hPlus u0 = 0 →
            (∀ v, hPlus v - (∑ u ∈ outN D v, w u * hPlus u) = ((∑ z ∈ secondOutN D v, w z) - 1) + cPlus) →
            (∀ v, 0 ≤ hMinus v) → hMinus v0 = 0 →
            (∀ v, hMinus v - (∑ u ∈ inN D v, μ u * hMinus u) = ((∑ z ∈ secondOutN D v, μ z) - 1) + cMinus) →
          False) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  -- First prove `∀ n, WeightedCH3At n` by strong induction on `n`!
  have hWeighted : ∀ n : ℕ, WeightedCH3At n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro D _ hf w0 hw0_nn hw0_sum
      by_contra hno
      push Not at hno
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0; simp at hw0_sum
      have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      -- If `w0` vanishes at any vertex `v`, restrict to `univ.erase v` (size `n - 1 < n`)!
      have hw0_pos : ∀ v : Fin n, 0 < w0 v := fun v => by
        by_contra hle
        have hv0 : w0 v = 0 := le_antisymm (not_lt.mp hle) (hw0_nn v)
        let X : Finset (Fin n) := univ.erase v
        have hXsum : (∑ x ∈ X, w0 x) = ∑ x : Fin n, w0 x := by
          rw [← add_sum_erase univ w0 (mem_univ v), hv0, zero_add]
        have hXne : X.Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty] at hXsum
          linarith
        have hXlt : X.card < n := by
          rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]; omega
        obtain ⟨y, hyX, hypos, hylt⟩ := weightedCH3_to_subset hf ih X hXne hXlt w0 (fun x _ => hw0_nn x) (hXsum.symm ▸ hw0_sum)
        have hout_eq : (∑ u ∈ outN D y ∩ X, w0 u) = ∑ u ∈ outN D y, w0 u := by
          have h1 : outN D y ∩ X = (outN D y).erase v := by ext u; simp [X, and_comm]
          rw [h1]
          by_cases hvy : v ∈ outN D y
          · rw [← add_sum_erase (outN D y) w0 hvy, hv0, zero_add]
          · rw [erase_eq_of_notMem hvy]
        rw [hout_eq, hXsum] at hylt
        linarith [hno y hypos]
      -- Step 1: Extend `D` to a MAXIMAL `3`-free digraph `D'` on `Fin n`!
      obtain ⟨D', _, hDsub, hf', hB_eq, hsymm⟩ := exists_maximal_3free_extension D hf
      have hf2' : IsQFree D' 2 := fun k hk h => hf' k hk (by omega)
      -- Step 2: Zero-sum saddle point of `f(q, p) = qᵀ A_{D'} p` on `Δ × Δ`!
      let Δ : Set (Fin n → ℝ) := LeanCH.BR.FiniteDual.simplex (V := Fin n)
      have hΔ_ne : Δ.Nonempty := LeanCH.BR.FiniteDual.simplex_nonempty
      have hΔ_conv : Convex ℝ Δ := LeanCH.BR.FiniteDual.simplex_convex
      have hΔ_comp : IsCompact Δ := LeanCH.BR.FiniteDual.simplex_compact
      let L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun q p => ∑ u : Fin n, q u * (∑ v ∈ outN D' u, p v)
      have hL_swap : ∀ q p, L q p = ∑ v : Fin n, p v * (∑ u ∈ inN D' v, q u) := fun q p => by
        have h1 : L q p = ∑ u : Fin n, ∑ v : Fin n, if D' u v then q u * p v else 0 :=
          sum_congr rfl fun u _ => by
            rw [mul_sum, ← sum_filter]; refine sum_congr (by ext v; simp [mem_outN]) fun _ _ => rfl
        have h2 : (∑ v : Fin n, p v * (∑ u ∈ inN D' v, q u)) =
            ∑ v : Fin n, ∑ u : Fin n, if D' u v then q u * p v else 0 :=
          sum_congr rfl fun v _ => by
            rw [mul_sum, ← sum_filter]; refine sum_congr (by ext u; simp [mem_inN]) fun _ _ => by ring
        rw [h1, h2, sum_comm]
      have hcont_q : ∀ p, Continuous (fun q => L q p) := fun p => by dsimp only [L]; fun_prop
      have hcont_p : ∀ q, Continuous (fun p => L q p) := fun q => by dsimp only [L]; fun_prop
      have hconv_q : ∀ p, ConvexOn ℝ Δ (fun q => L q p) := fun p =>
        ⟨hΔ_conv, fun x _ y _ a b _ _ _ => by
          dsimp only [L]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, ← mul_sum, mul_assoc]
          exact le_rfl⟩
      have hconc_p : ∀ q, ConcaveOn ℝ Δ (fun p => L q p) := fun q =>
        ⟨hΔ_conv, fun x _ y _ a b _ _ _ => by
          dsimp only
          rw [hL_swap, hL_swap, hL_swap]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, ← mul_sum, mul_assoc]
          exact le_rfl⟩
      obtain ⟨qs, hqs, ps, hps, hsaddle⟩ := Sion.exists_isSaddlePointOn
        (f := L) hΔ_ne hΔ_conv hΔ_comp
        (fun p _ => (hcont_q p).lowerSemicontinuous.lowerSemicontinuousOn Δ)
        (fun p _ => (hconv_q p).quasiconvexOn)
        hΔ_conv hΔ_ne hΔ_comp
        (fun q _ => (hcont_p q).upperSemicontinuous.upperSemicontinuousOn Δ)
        (fun q _ => (hconc_p q).quasiconcaveOn)
      -- Value `γ = L qs ps ≥ 1/3` (witnessed by normalized `w0 / ∑ w0 ∈ Δ`)!
      let γ : ℝ := L qs ps
      have hγ_ge : (1 / 3 : ℝ) ≤ γ := by
        let p0 : Fin n → ℝ := fun v => w0 v / ∑ x : Fin n, w0 x
        have hp0_mem : p0 ∈ Δ := ⟨fun v => div_nonneg (hw0_nn v) hw0_sum.le, by
          dsimp only [p0]; rw [← sum_div, div_self hw0_sum.ne']⟩
        have hle_γ : L qs p0 ≤ γ := hsaddle qs hqs p0 hp0_mem
        have hge_third : (1 / 3 : ℝ) ≤ L qs p0 := by
          dsimp only [L]
          calc (1 / 3 : ℝ) = ∑ u : Fin n, qs u * (1 / 3 : ℝ) := by rw [← sum_mul, hqs.2, one_mul]
            _ ≤ ∑ u : Fin n, qs u * (∑ v ∈ outN D' u, p0 v) := sum_le_sum fun u _ => by
                refine mul_le_mul_of_nonneg_left ?_ (hqs.1 u)
                dsimp only [p0]
                rw [← sum_div]
                have hmono : (∑ v ∈ outN D u, w0 v) ≤ ∑ v ∈ outN D' u, w0 v :=
                  sum_le_sum_of_subset_of_nonneg (fun v hv => mem_outN.mpr (hDsub u v (mem_outN.mp hv)))
                    (fun v _ _ => hw0_nn v)
                have h3 := hno u (hw0_pos u)
                rw [le_div_iff₀ hw0_sum]; linarith
        exact hge_third.trans hle_γ
      have hγ_pos : 0 < γ := by linarith
      -- Rescale `w := ps / γ`, `μ := qs / γ`, `Λ := 1 / γ ≤ 3`:
      let w : Fin n → ℝ := fun v => ps v / γ
      let μ : Fin n → ℝ := fun v => qs v / γ
      have hw_nn : ∀ v, 0 ≤ w v := fun v => div_nonneg (hps.1 v) hγ_pos.le
      have hμ_nn : ∀ v, 0 ≤ μ v := fun v => div_nonneg (hqs.1 v) hγ_pos.le
      have hw_sum : (∑ v : Fin n, w v) = 1 / γ := by dsimp only [w]; rw [← sum_div, hps.2]
      have hμ_sum : (∑ v : Fin n, μ v) = 1 / γ := by dsimp only [μ]; rw [← sum_div, hqs.2]
      have hΛ_le3 : (∑ v : Fin n, w v) ≤ 3 := by
        rw [hw_sum, div_le_iff₀ hγ_pos]; linarith
      have hw_out_ge : ∀ u : Fin n, (1 : ℝ) ≤ ∑ v ∈ outN D' u, w v := fun u => by
        let eu : Fin n → ℝ := fun x => if x = u then 1 else 0
        have heu : eu ∈ Δ := ⟨fun x => by dsimp only [eu]; split_ifs <;> norm_num, by
          dsimp only [eu]; simp⟩
        have h1 : γ ≤ L eu ps := hsaddle eu heu ps hps
        have h2 : L eu ps = ∑ v ∈ outN D' u, ps v := by
          dsimp only [L, eu]; simp
        dsimp only [w]; rw [← sum_div, le_div_iff₀ hγ_pos]; linarith
      have hμ_in_le : ∀ v : Fin n, (∑ u ∈ inN D' v, μ u) ≤ 1 := fun v => by
        let ev : Fin n → ℝ := fun x => if x = v then 1 else 0
        have hev : ev ∈ Δ := ⟨fun x => by dsimp only [ev]; split_ifs <;> norm_num, by
          dsimp only [ev]; simp⟩
        have h1 : L qs ev ≤ γ := hsaddle qs hqs ev hev
        have h2 : L qs ev = ∑ u ∈ inN D' v, qs u := by
          rw [hL_swap]; dsimp only [ev]; simp
        dsimp only [μ]; rw [← sum_div, div_le_iff₀ hγ_pos]; linarith
      have hbilin : (∑ u : Fin n, μ u * (∑ v ∈ outN D' u, w v)) = 1 / γ := by
        have h1 : (∑ u : Fin n, μ u * (∑ v ∈ outN D' u, w v)) = L qs ps / (γ * γ) := by
          dsimp only [μ, w, L]
          rw [sum_div]
          refine sum_congr rfl fun u _ => by rw [← sum_div]; ring
        rw [h1]; change γ / (γ * γ) = 1 / γ; field_simp [hγ_pos.ne']
      -- Step 3: Minimality of `n` forces `w > 0`, then `Aᵀ μ = 1`, then `μ > 0`, then `A w = 1`!
      have hw_pos : ∀ v : Fin n, 0 < w v := fun v => by
        by_contra hle
        have hv0 : w v = 0 := le_antisymm (not_lt.mp hle) (hw_nn v)
        let X : Finset (Fin n) := univ.erase v
        have hXsum : (∑ x ∈ X, w x) = 1 / γ := by
          dsimp only [X]
          have h := add_sum_erase univ w (mem_univ v)
          linarith [hw_sum]
        have hXpos : 0 < ∑ x ∈ X, w x := hXsum.symm ▸ div_pos one_pos hγ_pos
        have hXne : X.Nonempty := by
          by_contra hne; rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty] at hXpos; linarith
        have hXlt : X.card < n := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]; omega
        obtain ⟨y, hyX, _, hylt⟩ := weightedCH3_to_subset hf' ih X hXne hXlt w (fun x _ => hw_nn x) hXpos
        have hout_eq : (∑ u ∈ outN D' y ∩ X, w u) = ∑ u ∈ outN D' y, w u := by
          have h1 : outN D' y ∩ X = (outN D' y).erase v := by ext u; simp [X, and_comm]
          rw [h1]
          by_cases hvy : v ∈ outN D' y
          · rw [← add_sum_erase (outN D' y) w hvy, hv0, zero_add]
          · rw [erase_eq_of_notMem hvy]
        rw [hout_eq, hXsum] at hylt
        have h3 := hw_out_ge y
        have hle3 : (1 / γ : ℝ) ≤ 3 := hw_sum ▸ hΛ_le3
        linarith
      have hμ_in_eq : ∀ v : Fin n, (∑ u ∈ inN D' v, μ u) = 1 := fun v => by
        have hsum0 : ∑ x : Fin n, w x * (1 - ∑ u ∈ inN D' x, μ u) = 0 := by
          simp_rw [mul_sub, mul_one, sum_sub_distrib, hw_sum]
          have hsw : (∑ x : Fin n, w x * ∑ u ∈ inN D' x, μ u) = ∑ u : Fin n, μ u * ∑ x ∈ outN D' u, w x := by
            have := hL_swap μ w; dsimp only [L] at this; exact this.symm
          rw [hsw, hbilin, sub_self]
        have hall0 := (sum_eq_zero_iff_of_nonneg fun x _ =>
          mul_nonneg (hw_nn x) (sub_nonneg.mpr (hμ_in_le x))).mp hsum0
        have h0 := (mul_eq_zero.mp (hall0 v (mem_univ v))).resolve_left (hw_pos v).ne'
        linarith
      have hμ_pos : ∀ v : Fin n, 0 < μ v := fun v => by
        by_contra hle
        have hv0 : μ v = 0 := le_antisymm (not_lt.mp hle) (hμ_nn v)
        let X : Finset (Fin n) := univ.erase v
        have hXsum : (∑ x ∈ X, μ x) = 1 / γ := by
          dsimp only [X]
          have h := add_sum_erase univ μ (mem_univ v)
          linarith [hμ_sum]
        have hXpos : 0 < ∑ x ∈ X, μ x := hXsum.symm ▸ div_pos one_pos hγ_pos
        have hXne : X.Nonempty := by
          by_contra hne; rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty] at hXpos; linarith
        have hXlt : X.card < n := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]; omega
        obtain ⟨y, hyX, _, hylt⟩ := weightedCH3_to_subset_rev hf' ih X hXne hXlt μ (fun x _ => hμ_nn x) hXpos
        have hin_eq : (∑ u ∈ inN D' y ∩ X, μ u) = ∑ u ∈ inN D' y, μ u := by
          have h1 : inN D' y ∩ X = (inN D' y).erase v := by ext u; simp [X, and_comm]
          rw [h1]
          by_cases hvy : v ∈ inN D' y
          · rw [← add_sum_erase (inN D' y) μ hvy, hv0, zero_add]
          · rw [erase_eq_of_notMem hvy]
        rw [hin_eq, hXsum, hμ_in_eq y] at hylt
        have hle3 : (1 / γ : ℝ) ≤ 3 := hw_sum ▸ hΛ_le3
        linarith
      have hw_out_eq : ∀ u : Fin n, (∑ v ∈ outN D' u, w v) = 1 := fun u => by
        have hsum0 : ∑ x : Fin n, μ x * ((∑ v ∈ outN D' x, w v) - 1) = 0 := by
          simp_rw [mul_sub, mul_one, sum_sub_distrib, hbilin, hμ_sum, sub_self]
        have hall0 := (sum_eq_zero_iff_of_nonneg fun x _ =>
          mul_nonneg (hμ_nn x) (sub_nonneg.mpr (hw_out_ge x))).mp hsum0
        have h0 := (mul_eq_zero.mp (hall0 u (mem_univ u))).resolve_left (hμ_pos u).ne'
        linarith
      -- Step 4: Strong connectivity (minimal sink SCC `S` must equal `univ` by minimality of `n`)!
      have hsc' : IsStronglyConnected D' := by
        obtain ⟨S, hSne, hSout, hSsc⟩ := exists_minimal_sink_scc D'
        have hSuniv : S = univ := by
          by_contra hne
          have hSlt : S.card < n := by
            have hss : S ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S, hne⟩
            simpa [card_univ, Fintype.card_fin] using Finset.card_lt_card hss
          have hSpos : 0 < ∑ x ∈ S, w x := sum_pos (fun x _ => hw_pos x) hSne
          obtain ⟨y, hyS, _, hylt⟩ := weightedCH3_to_subset hf' ih S hSne hSlt w (fun x _ => hw_nn x) hSpos
          have hout_sub : outN D' y ⊆ S := fun z hz => hSout y hyS z (mem_outN.mp hz)
          rw [inter_eq_left.mpr hout_sub, hw_out_eq y] at hylt
          have hSle : (∑ x ∈ S, w x) ≤ ∑ x : Fin n, w x :=
            sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun x _ _ => hw_nn x)
          linarith
        intro a b
        have ha : a ∈ S := hSuniv ▸ mem_univ a
        have hb : b ∈ S := hSuniv ▸ mem_univ b
        obtain ⟨k, hk⟩ := hSsc ⟨a, ha⟩ ⟨b, hb⟩
        have hlift : ∀ {k : ℕ} {x y : S}, hasWalk (fun p q : S => D' p.1 q.1) k x y → hasWalk D' k x.1 y.1 := by
          intro k; induction k with
          | zero => intro x y h; exact congrArg Subtype.val h
          | succ k ihk => intro x y ⟨z, hxz, hzy⟩; exact ⟨z.1, hxz, ihk hzy⟩
        exact ⟨k, hlift hk⟩
      -- Step 5: Domination-free (`¬ inN v ⊆ inN u` and `¬ outN v ⊆ outN u`)!
      have hnodom_in : ∀ u v : Fin n, u ≠ v → ¬ D' u v → ¬ inN D' v ⊆ inN D' u := by
        intro u v huv hnuv hsub_in
        let X : Finset (Fin n) := univ.erase v
        have huX : u ∈ X := mem_erase.mpr ⟨huv, mem_univ u⟩
        have hXlt : X.card < n := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]; omega
        let w' : Fin n → ℝ := fun x => if x = u then w u + w v else w x
        have hw'_nn : ∀ x ∈ X, 0 ≤ w' x := fun x _ => by
          dsimp only [w']; split_ifs; linarith [hw_pos u, hw_pos v]; exact hw_nn x
        have hw'_sum : (∑ x ∈ X, w' x) = ∑ x : Fin n, w x := by
          rw [← add_sum_erase X w' huX]
          have hrest : ∑ x ∈ X.erase u, w' x = ∑ x ∈ X.erase u, w x :=
            sum_congr rfl fun x hx => by dsimp only [w']; simp only [mem_erase.mp hx |>.1, ↓reduceIte]
          rw [hrest]
          have h1 : w' u = w u + w v := by dsimp only [w']; simp
          rw [h1]
          have h2 := add_sum_erase univ w (mem_univ v)
          have h3 := add_sum_erase (univ.erase v) w huX
          linarith
        obtain ⟨y, hyX, _, hylt⟩ := weightedCH3_to_subset hf' ih X ⟨u, huX⟩ hXlt w' hw'_nn
          (hw'_sum.symm ▸ (hw_sum.symm ▸ div_pos one_pos hγ_pos))
        have hge1 : (1 : ℝ) ≤ ∑ z ∈ outN D' y ∩ X, w' z := by
          by_cases hyv : D' y v
          · have hyu : D' y u := mem_inN.mp (hsub_in (mem_inN.mpr hyv))
            have hu_mem : u ∈ outN D' y ∩ X := mem_inter.mpr ⟨mem_outN.mpr hyu, huX⟩
            rw [← add_sum_erase (outN D' y ∩ X) w' hu_mem]
            have hrest : ∑ z ∈ (outN D' y ∩ X).erase u, w' z = ∑ z ∈ (outN D' y ∩ X).erase u, w z :=
              sum_congr rfl fun z hz => by dsimp only [w']; simp only [(mem_erase.mp hz).1, ↓reduceIte]
            rw [hrest]
            have h1 : w' u = w u + w v := by dsimp only [w']; simp
            rw [h1]
            have h2 := add_sum_erase (outN D' y) w (mem_outN.mpr hyv)
            have h3 := add_sum_erase ((outN D' y).erase v) w (mem_erase.mpr ⟨huv, mem_outN.mpr hyu⟩)
            have hset : (outN D' y ∩ X).erase u = ((outN D' y).erase v).erase u := by
              ext z; simp [X, and_comm]
            rw [hset]; linarith [hw_out_eq y]
          · have hsub_out : outN D' y ⊆ outN D' y ∩ X := fun z hz =>
              mem_inter.mpr ⟨hz, mem_erase.mpr ⟨fun hzv => hyv (hzv ▸ mem_outN.mp hz), mem_univ z⟩⟩
            have hle : (∑ z ∈ outN D' y, w z) ≤ ∑ z ∈ outN D' y ∩ X, w' z := by
              calc (∑ z ∈ outN D' y, w z)
                  ≤ ∑ z ∈ outN D' y ∩ X, w z := sum_le_sum_of_subset_of_nonneg hsub_out (fun z _ _ => hw_nn z)
                _ ≤ ∑ z ∈ outN D' y ∩ X, w' z := sum_le_sum fun z _ => by
                    dsimp only [w']; split_ifs with h; subst h; linarith [hw_pos v]; exact le_rfl
            linarith [hw_out_eq y]
        linarith
      have hnodom_out : ∀ u v : Fin n, u ≠ v → ¬ D' v u → ¬ outN D' v ⊆ outN D' u := by
        intro u v huv hnvu hsub_out
        let X : Finset (Fin n) := univ.erase v
        have huX : u ∈ X := mem_erase.mpr ⟨huv, mem_univ u⟩
        have hXlt : X.card < n := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]; omega
        let μ' : Fin n → ℝ := fun x => if x = u then μ u + μ v else μ x
        have hμ'_nn : ∀ x ∈ X, 0 ≤ μ' x := fun x _ => by
          dsimp only [μ']; split_ifs; linarith [hμ_pos u, hμ_pos v]; exact hμ_nn x
        have hμ'_sum : (∑ x ∈ X, μ' x) = ∑ x : Fin n, μ x := by
          rw [← add_sum_erase X μ' huX]
          have hrest : ∑ x ∈ X.erase u, μ' x = ∑ x ∈ X.erase u, μ x :=
            sum_congr rfl fun x hx => by dsimp only [μ']; simp only [(mem_erase.mp hx).1, ↓reduceIte]
          rw [hrest]
          have h1 : μ' u = μ u + μ v := by dsimp only [μ']; simp
          rw [h1]
          have h2 := add_sum_erase univ μ (mem_univ v)
          have h3 := add_sum_erase (univ.erase v) μ huX
          linarith
        obtain ⟨y, hyX, _, hylt⟩ := weightedCH3_to_subset_rev hf' ih X ⟨u, huX⟩ hXlt μ' hμ'_nn
          (hμ'_sum.symm ▸ (hμ_sum.symm ▸ div_pos one_pos hγ_pos))
        have hge1 : (1 : ℝ) ≤ ∑ z ∈ inN D' y ∩ X, μ' z := by
          by_cases hvy : D' v y
          · have huy : D' u y := mem_outN.mp (hsub_out (mem_outN.mpr hvy))
            have hu_mem : u ∈ inN D' y ∩ X := mem_inter.mpr ⟨mem_inN.mpr huy, huX⟩
            rw [← add_sum_erase (inN D' y ∩ X) μ' hu_mem]
            have hrest : ∑ z ∈ (inN D' y ∩ X).erase u, μ' z = ∑ z ∈ (inN D' y ∩ X).erase u, μ z :=
              sum_congr rfl fun z hz => by dsimp only [μ']; simp only [(mem_erase.mp hz).1, ↓reduceIte]
            rw [hrest]
            have h1 : μ' u = μ u + μ v := by dsimp only [μ']; simp
            rw [h1]
            have h2 := add_sum_erase (inN D' y) μ (mem_inN.mpr hvy)
            have h3 := add_sum_erase ((inN D' y).erase v) μ (mem_erase.mpr ⟨huv, mem_inN.mpr huy⟩)
            have hset : (inN D' y ∩ X).erase u = ((inN D' y).erase v).erase u := by
              ext z; simp [X, and_comm]
            rw [hset]; linarith [hμ_in_eq y]
          · have hsub_in : inN D' y ⊆ inN D' y ∩ X := fun z hz =>
              mem_inter.mpr ⟨hz, mem_erase.mpr ⟨fun hzv => hvy (hzv ▸ mem_inN.mp hz), mem_univ z⟩⟩
            have hle : (∑ z ∈ inN D' y, μ z) ≤ ∑ z ∈ inN D' y ∩ X, μ' z := by
              calc (∑ z ∈ inN D' y, μ z)
                  ≤ ∑ z ∈ inN D' y ∩ X, μ z := sum_le_sum_of_subset_of_nonneg hsub_in (fun z _ _ => hμ_nn z)
                _ ≤ ∑ z ∈ inN D' y ∩ X, μ' z := sum_le_sum fun z _ => by
                    dsimp only [μ']; split_ifs with h; subst h; linarith [hμ_pos v]; exact le_rfl
            linarith [hμ_in_eq y]
        linarith
      -- Step 6: 4-layer partition sum `f(v) + f(H_v) + f(I_v) + f(B_v) = ∑ f` for any `f`:
      have h4sum : ∀ (f : Fin n → ℝ) (v : Fin n),
          f v + (∑ u ∈ outN D' v, f u) + (∑ u ∈ inN D' v, f u) + (∑ z ∈ secondOutN D' v, f z) = ∑ x : Fin n, f x := by
        intro f v
        have hHI : Disjoint (outN D' v) (inN D' v) :=
          Finset.disjoint_left.mpr fun z hz1 hz2 => isQFree_asymm (le_refl 2) hf2' (mem_outN.mp hz1) (mem_inN.mp hz2)
        have hv_not : v ∉ outN D' v ∪ inN D' v := fun hm => by
          rcases mem_union.mp hm with h1 | h2
          · exact isQFree_irrefl (by omega) hf2' v (mem_outN.mp h1)
          · exact isQFree_irrefl (by omega) hf2' v (mem_inN.mp h2)
        have hBdisj : Disjoint (insert v (outN D' v ∪ inN D' v)) (secondOutN D' v) := by
          rw [hB_eq v]; exact disjoint_sdiff
        have hunion : insert v (outN D' v ∪ inN D' v) ∪ secondOutN D' v = univ := by
          rw [hB_eq v]; exact union_sdiff_of_subset (subset_univ _)
        calc f v + (∑ u ∈ outN D' v, f u) + (∑ u ∈ inN D' v, f u) + (∑ z ∈ secondOutN D' v, f z)
            = (f v + ((∑ u ∈ outN D' v, f u) + ∑ u ∈ inN D' v, f u)) + ∑ z ∈ secondOutN D' v, f z := by ring
          _ = ∑ x : Fin n, f x := by rw [← sum_union hHI, ← sum_insert hv_not, ← sum_union hBdisj, hunion]
      -- Step 7: Real-weighted SNC witnesses for `w` and `μ`, and `w ≠ μ`!
      have hsnc_w : ∃ v₁ : Fin n, 1 ≤ (∑ z ∈ secondOutN D' v₁, w z) ∧ (∑ u ∈ inN D' v₁, w u) + w v₁ ≤ 1 := by
        obtain ⟨v₁, _, hv1⟩ := real_weighted_snc hf2' w hw_nn ⟨⟨0, hn_pos⟩, hw_pos ⟨0, hn_pos⟩⟩
        rw [hw_out_eq v₁] at hv1
        have h4 := h4sum w v₁; rw [hw_out_eq v₁] at h4
        exact ⟨v₁, hv1, by linarith⟩
      have hsnc_μ : ∃ v₂ : Fin n, 1 ≤ (∑ z ∈ secondOutN D' v₂, μ z) ∧ (∑ u ∈ outN D' v₂, μ u) + μ v₂ ≤ 1 := by
        have hf2_rev : IsQFree (revAdj D') 2 := isQFree_rev hf2'
        obtain ⟨v₂, _, hv2⟩ := real_weighted_snc hf2_rev μ hμ_nn ⟨⟨0, hn_pos⟩, hμ_pos ⟨0, hn_pos⟩⟩
        have h1 : outN (revAdj D') v₂ = inN D' v₂ := by ext u; simp [mem_outN, mem_inN, revAdj]
        have h2 : secondOutN (revAdj D') v₂ = secondOutN D' v₂ := by
          ext z
          constructor
          · intro hz
            obtain ⟨hne, hnvz, y, hvy, hyz⟩ := mem_secondOutN.mp hz
            rw [hB_eq v₂]
            refine mem_sdiff.mpr ⟨mem_univ z, fun hm => ?_⟩
            rcases mem_insert.mp hm with rfl | h12
            · exact hne rfl
            · rcases mem_union.mp h12 with hA | hB
              · exact isQFree_no_tri hf' (mem_outN.mp hA) hyz hvy
              · exact hnvz (show D' z v₂ from mem_inN.mp hB)
          · intro hz
            have hvz := (hsymm z v₂).mp hz
            obtain ⟨hne, hnzv, y, hzy, hyv⟩ := mem_secondOutN.mp hvz
            exact mem_secondOutN.mpr ⟨hne.symm, hnzv, y, hyv, hzy⟩
        rw [h1, h2, hμ_in_eq v₂] at hv2
        have h4 := h4sum μ v₂; rw [hμ_in_eq v₂] at h4
        exact ⟨v₂, hv2, by linarith⟩
      have hw_ne_μ : w ≠ μ := by
        intro heq
        obtain ⟨v₁, _, hv1⟩ := hsnc_w
        rw [heq, hμ_in_eq v₁] at hv1
        linarith [hμ_pos v₁]
      -- Step 8: Pointwise strict mass bounds `2/3 < w(B_v)`, `w(I_v) + w v < 4/3`, and symmetric for `μ`!
      have hB_w : ∀ v : Fin n, (2 / 3 : ℝ) < ∑ z ∈ secondOutN D' v, w z := fun v => by
        let H := outN D' v
        have hHsum : (∑ x ∈ H, w x) = 1 := hw_out_eq v
        have hHne : H.Nonempty := by
          by_contra hne; rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty] at hHsum; linarith
        have hHlt : H.card < n := by
          have hv_not : v ∉ H := fun hm => isQFree_irrefl (by omega) hf2' v (mem_outN.mp hm)
          have hss : H ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ H, fun heq => hv_not (heq.symm ▸ mem_univ v)⟩
          simpa [card_univ, Fintype.card_fin] using Finset.card_lt_card hss
        obtain ⟨y, hyH, _, hylt⟩ := weightedCH3_to_subset hf' ih H hHne hHlt w (fun x _ => hw_nn x) (by linarith)
        have hout_sub : outN D' y \ H ⊆ secondOutN D' v := fun z hz => by
          obtain ⟨hyz, hznH⟩ := mem_sdiff.mp hz
          rw [hB_eq v]
          refine mem_sdiff.mpr ⟨mem_univ z, fun hm => ?_⟩
          rcases mem_insert.mp hm with rfl | h12
          · exact isQFree_asymm (le_refl 2) hf2' (mem_outN.mp hyH) (mem_outN.mp hyz)
          · rcases mem_union.mp h12 with hzH | hzI
            · exact hznH hzH
            · exact isQFree_no_tri hf' (mem_outN.mp hyH) (mem_outN.mp hyz) (mem_inN.mp hzI)
        have hsplit : (∑ z ∈ outN D' y \ H, w z) + (∑ z ∈ outN D' y ∩ H, w z) = ∑ z ∈ outN D' y, w z := by
          rw [← sum_union (disjoint_sdiff_inter (outN D' y) H), sdiff_union_inter]
        have hle : (∑ z ∈ outN D' y \ H, w z) ≤ ∑ z ∈ secondOutN D' v, w z :=
          sum_le_sum_of_subset_of_nonneg hout_sub (fun z _ _ => hw_nn z)
        rw [hw_out_eq y] at hsplit; rw [hHsum] at hylt; linarith
      have hI_w : ∀ v : Fin n, (∑ u ∈ inN D' v, w u) + w v < (4 / 3 : ℝ) := fun v => by
        have h4 := h4sum w v; rw [hw_out_eq v] at h4; linarith [hB_w v]
      have hB_μ : ∀ v : Fin n, (2 / 3 : ℝ) < ∑ z ∈ secondOutN D' v, μ z := fun v => by
        let I := inN D' v
        have hIsum : (∑ x ∈ I, μ x) = 1 := hμ_in_eq v
        have hIne : I.Nonempty := by
          by_contra hne; rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty] at hIsum; linarith
        have hIlt : I.card < n := by
          have hv_not : v ∉ I := fun hm => isQFree_irrefl (by omega) hf2' v (mem_inN.mp hm)
          have hss : I ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ I, fun heq => hv_not (heq.symm ▸ mem_univ v)⟩
          simpa [card_univ, Fintype.card_fin] using Finset.card_lt_card hss
        obtain ⟨y, hyI, _, hylt⟩ := weightedCH3_to_subset_rev hf' ih I hIne hIlt μ (fun x _ => hμ_nn x) (by linarith)
        have hin_sub : inN D' y \ I ⊆ secondOutN D' v := fun z hz => by
          obtain ⟨hzy, hznI⟩ := mem_sdiff.mp hz
          rw [hB_eq v]
          refine mem_sdiff.mpr ⟨mem_univ z, fun hm => ?_⟩
          rcases mem_insert.mp hm with rfl | h12
          · exact isQFree_asymm (le_refl 2) hf2' (mem_inN.mp hyI) (mem_inN.mp hzy)
          · rcases mem_union.mp h12 with hzH | hzI
            · exact isQFree_no_tri hf' (mem_outN.mp hzH) (mem_inN.mp hzy) (mem_inN.mp hyI)
            · exact hznI hzI
        have hsplit : (∑ z ∈ inN D' y \ I, μ z) + (∑ z ∈ inN D' y ∩ I, μ z) = ∑ z ∈ inN D' y, μ z := by
          rw [← sum_union (disjoint_sdiff_inter (inN D' y) I), sdiff_union_inter]
        have hle : (∑ z ∈ inN D' y \ I, μ z) ≤ ∑ z ∈ secondOutN D' v, μ z :=
          sum_le_sum_of_subset_of_nonneg hin_sub (fun z _ _ => hμ_nn z)
        rw [hμ_in_eq y] at hsplit; rw [hIsum] at hylt; linarith
      have hH_μ : ∀ v : Fin n, (∑ u ∈ outN D' v, μ u) + μ v < (4 / 3 : ℝ) := fun v => by
        have h4 := h4sum μ v; rw [hμ_in_eq v] at h4; linarith [hB_μ v]
      -- Step 9: Exact weighted stationary & uncapped Poisson equations on BOTH `(D', w)` and `(D'^rev, μ)`!
      obtain ⟨π, hπpos, hπsum, hπstat, hJ_w, hJ_w_eq, hPois_w⟩ :=
        exists_weighted_stationary_and_poisson hsc' hw_pos hw_out_eq
      have hsc_rev : IsStronglyConnected (revAdj D') := fun a b => by
        obtain ⟨k, hk⟩ := hsc' b a
        have hrev : ∀ {k : ℕ} {x y : Fin n}, hasWalk D' k x y → hasWalk (revAdj D') k y x := by
          intro k; induction k with
          | zero => intro x y h; exact h.symm
          | succ k ihk =>
            intro x y ⟨z, hxz, hzy⟩
            have h1 : hasWalk (revAdj D') k y z := ihk hzy
            have h2 : hasWalk (revAdj D') 1 z x := ⟨x, hxz, rfl⟩
            have hconcat : ∀ {k₁ k₂ : ℕ} {p q s : Fin n},
                hasWalk (revAdj D') k₁ p q → hasWalk (revAdj D') k₂ q s → hasWalk (revAdj D') (k₁ + k₂) p s := by
              intro k₁; induction k₁ with
              | zero => intro _ _ _ _ rfl h; simpa using h
              | succ m ihm => intro k₂ p q s ⟨t, hpt, htq⟩ h; rw [Nat.succ_add]; exact ⟨t, hpt, ihm htq h⟩
            exact hconcat h1 h2
        exact ⟨k, hrev hk⟩
      have hμ_out_rev : ∀ v : Fin n, (∑ u ∈ outN (revAdj D') v, μ u) = 1 := fun v => by
        have : outN (revAdj D') v = inN D' v := by ext u; simp [mem_outN, mem_inN, revAdj]
        rw [this, hμ_in_eq v]
      obtain ⟨ρ, hρpos, hρsum, hρstat_r, hJ_μ_r, hJ_μ_eq_r, hPois_μ_r⟩ :=
        exists_weighted_stationary_and_poisson hsc_rev hμ_pos hμ_out_rev
      have hρstat : ∀ v : Fin n, (∑ u ∈ outN D' v, ρ u) * μ v = ρ v := fun v => by
        have : inN (revAdj D') v = outN D' v := by ext u; simp [mem_inN, mem_outN, revAdj]
        simpa [this] using hρstat_r v
      have hJ_w_gt : (1 : ℝ) < ∑ v : Fin n, π v * (∑ u ∈ inN D' v, w u) := by
        by_contra hle
        have heq := le_antisymm (not_lt.mp hle) hJ_w
        have hall1 := hJ_w_eq heq
        obtain ⟨v₁, _, hv1⟩ := hsnc_w
        rw [hall1 v₁] at hv1; linarith [hw_pos v₁]
      have hJ_μ_gt : (1 : ℝ) < ∑ v : Fin n, ρ v * (∑ u ∈ outN D' v, μ u) := by
        have hrew : (∑ v : Fin n, ρ v * (∑ u ∈ inN (revAdj D') v, μ u)) =
            ∑ v : Fin n, ρ v * (∑ u ∈ outN D' v, μ u) :=
          sum_congr rfl fun v _ => by
            have : inN (revAdj D') v = outN D' v := by ext u; simp [mem_inN, mem_outN, revAdj]
            rw [this]
        rw [hrew] at hJ_μ_r hJ_μ_eq_r
        by_contra hle
        have heq := le_antisymm (not_lt.mp hle) hJ_μ_r
        have hall1 := hJ_μ_eq_r heq
        obtain ⟨v₂, _, hv2⟩ := hsnc_μ
        have hrev_v2 : (∑ u ∈ outN D' v₂, μ u) = 1 := by
          have : inN (revAdj D') v₂ = outN D' v₂ := by ext u; simp [mem_inN, mem_outN, revAdj]
          simpa [this] using hall1 v₂
        rw [hrev_v2] at hv2; linarith [hμ_pos v₂]
      let cPlus : ℝ := ∑ v : Fin n, π v * (1 - ∑ z ∈ secondOutN D' v, w z)
      let cMinus : ℝ := ∑ v : Fin n, ρ v * (1 - ∑ z ∈ secondOutN D' v, μ z)
      have hcPlus_gt : (∑ v : Fin n, π v * w v) < cPlus := by
        have hpt : ∀ v : Fin n, π v * (1 - ∑ z ∈ secondOutN D' v, w z) =
            π v * (3 - ∑ x : Fin n, w x) + π v * w v + π v * ((∑ u ∈ inN D' v, w u) - 1) := fun v => by
          have h4 := h4sum w v; rw [hw_out_eq v] at h4
          have hlin : (1 - ∑ z ∈ secondOutN D' v, w z) = (3 - ∑ x : Fin n, w x) + w v + ((∑ u ∈ inN D' v, w u) - 1) := by linarith
          rw [hlin]; ring
        dsimp only [cPlus]
        simp_rw [hpt, sum_add_distrib, ← sum_mul, hπsum, one_mul]
        have hsub : (∑ v : Fin n, π v * ((∑ u ∈ inN D' v, w u) - 1)) =
            (∑ v : Fin n, π v * (∑ u ∈ inN D' v, w u)) - 1 := by
          simp_rw [mul_sub, mul_one, sum_sub_distrib, hπsum]
        rw [hsub]; linarith
      have hcMinus_gt : (∑ v : Fin n, ρ v * μ v) < cMinus := by
        have hpt : ∀ v : Fin n, ρ v * (1 - ∑ z ∈ secondOutN D' v, μ z) =
            ρ v * (3 - ∑ x : Fin n, μ x) + ρ v * μ v + ρ v * ((∑ u ∈ outN D' v, μ u) - 1) := fun v => by
          have h4 := h4sum μ v; rw [hμ_in_eq v] at h4
          have hlin : (1 - ∑ z ∈ secondOutN D' v, μ z) = (3 - ∑ x : Fin n, μ x) + μ v + ((∑ u ∈ outN D' v, μ u) - 1) := by linarith
          rw [hlin]; ring
        dsimp only [cMinus]
        simp_rw [hpt, sum_add_distrib, ← sum_mul, hρsum, one_mul]
        have hsub : (∑ v : Fin n, ρ v * ((∑ u ∈ outN D' v, μ u) - 1)) =
            (∑ v : Fin n, ρ v * (∑ u ∈ outN D' v, μ u)) - 1 := by
          simp_rw [mul_sub, mul_one, sum_sub_distrib, hρsum]
        rw [hsub]; linarith
      have hbPlus_zero : ∑ v : Fin n, π v * (((∑ z ∈ secondOutN D' v, w z) - 1) + cPlus) = 0 := by
        have hpt : ∀ v, π v * (((∑ z ∈ secondOutN D' v, w z) - 1) + cPlus) =
            -(π v * (1 - ∑ z ∈ secondOutN D' v, w z)) + π v * cPlus := fun _ => by ring
        simp_rw [hpt, sum_add_distrib, sum_neg_distrib, ← sum_mul, hπsum, one_mul]
        dsimp only [cPlus]; ring
      have hbMinus_zero : ∑ v : Fin n, ρ v * (((∑ z ∈ secondOutN D' v, μ z) - 1) + cMinus) = 0 := by
        have hpt : ∀ v, ρ v * (((∑ z ∈ secondOutN D' v, μ z) - 1) + cMinus) =
            -(ρ v * (1 - ∑ z ∈ secondOutN D' v, μ z)) + ρ v * cMinus := fun _ => by ring
        simp_rw [hpt, sum_add_distrib, sum_neg_distrib, ← sum_mul, hρsum, one_mul]
        dsimp only [cMinus]; ring
      obtain ⟨hPlus, hhPlus0, ⟨u0, hu0⟩, hpoisPlus⟩ := hPois_w _ hbPlus_zero
      obtain ⟨hMinus, hhMinus0, ⟨v0, hv0⟩, hpoisMinus_r⟩ := hPois_μ_r _ hbMinus_zero
      have hpoisMinus : ∀ v : Fin n, hMinus v - (∑ u ∈ inN D' v, μ u * hMinus u) =
          ((∑ z ∈ secondOutN D' v, μ z) - 1) + cMinus := fun v => by
        have : outN (revAdj D') v = inN D' v := by ext u; simp [mem_outN, mem_inN, revAdj]
        simpa [this] using hpoisMinus_r v
      exact hCore (Fin n) D' hf' hB_eq hsymm hsc' hnodom_in hnodom_out w μ
        hw_pos hμ_pos (hw_sum.trans hμ_sum.symm) hΛ_le3 hw_out_eq hμ_in_eq hw_ne_μ
        (fun X hXne hXlt f hf_nn hf_pos =>
          ⟨weightedCH3_to_subset hf' ih X hXne (by simpa using hXlt) f hf_nn hf_pos,
           weightedCH3_to_subset_rev hf' ih X hXne (by simpa using hXlt) f hf_nn hf_pos⟩)
        hB_w hI_w hB_μ hH_μ hsnc_w hsnc_μ π ρ hπpos hπsum hπstat hρpos hρsum hρstat
        hcPlus_gt hcMinus_gt hPlus hMinus u0 v0 hhPlus0 hu0 hpoisPlus hhMinus0 hv0 hpoisMinus
  -- Deduce full literal `CH(3)` in 6 lines from `hWeighted` at `w ≡ 1`!
  intro n r G hn hr hsize hloop hdeg
  by_cases h2 : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hdeg h2
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra hbad
  have hfree : IsQFree (chAdj G n) 3 :=
    fun k hk h => ch_noCycle_to_isQFree hloop hbad k hk (h.trans hq)
  have hsum_pos : (0 : ℝ) < ∑ _v : Fin n, (1 : ℝ) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; exact_mod_cast hn
  obtain ⟨v, _, hvlt⟩ := hWeighted n (chAdj G n) hfree (fun _ => 1) (fun _ => zero_le_one) hsum_pos
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hvlt
  have hdv : (r : ℝ) ≤ ((outN (chAdj G n) v).card : ℝ) := by
    exact_mod_cast ch_minOutdeg_to_finset_card hdeg v
  have hn_le : (n : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hsize
  linarith

end DualMaximalCore

end

/-! ## Section 5: Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.Q3DualMaximalCore.nat_weighted_snc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nat_weighted_snc

/--
info: 'LeanCH.DirectCapstone.Q3DualMaximalCore.real_weighted_snc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms real_weighted_snc

/--
info: 'LeanCH.DirectCapstone.Q3DualMaximalCore.exists_maximal_3free_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_maximal_3free_extension

/--
info: 'LeanCH.DirectCapstone.Q3DualMaximalCore.exists_weighted_stationary_and_poisson' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_weighted_stationary_and_poisson

/--
info: 'LeanCH.DirectCapstone.Q3DualMaximalCore.literal_CH3_of_dual_maximal_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_dual_maximal_core

end LeanCH.DirectCapstone.Q3DualMaximalCore
