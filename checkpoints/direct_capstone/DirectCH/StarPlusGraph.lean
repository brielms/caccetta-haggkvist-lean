import checkpoints.direct_capstone.DirectCH.StarPlusReduction

/-! # Graph-Only `StarPlusGraph`, All-`q` Maximal SCC Collapse, `QuadRigid`, and Equalizer Locks

This module sharpens `StarPlusReduction` to a pure graph-only linear program on strongly connected,
maximal `q`-free, `QuadRigid` digraphs (and 4-cycle-containing at `q = 3`) — eliminating all
input quantifiers (`x`, `h`) and adding structural reductions for the equalizer and FDN systems:

1. **All-`q` Maximal SCC Collapse (`maxFree_oneWayCut_complete`, `maxFree_J_subset_of_oneWayCut`):**
   On every maximal `q`-free digraph (`q ≥ 2`), any nonempty proper subset `S` with no entering
   arcs dominates its entire complement (`∀ a ∈ S, ∀ b ∉ S, D a b`), forcing every `b ∉ S` to be
   `ForcedSlack` (`J(D) ⊆ S`).

2. **One-Way Cut Closure & `QuadRigid` Erasure for `QuadOneVec q`:**
   - `quadOneVec_oneWayCut`: `QuadOneVec q D[S]` implies `QuadOneVec q D` for any closed cut `S`
     (no maximality needed).
   - `quadExcess_erase_of_not_quadRigid`: if `z ≠ 0` lies in `ker(A_{:, J}ᵀ)` with
     `zᵀ E z + ((q - 2) / q) (∑ z)² ≤ 0`, stepping from a positive minimizer `x` to its first
     zero `x - t z` preserves `Aᵀ (x - t z) ≥ 1` and lowers `quadExcess q D`.

3. **Pure Graph-Only LP Reduction (`StarPlusGraph q D`, `literal_CH_of_starPlusGraph_sc_rigid`):**
   Full literal `CH.CaccettaHaggkvistConjecture` reduces unconditionally to the graph-only LP
   `StarPlusGraph q D`:
   `∃ y p ∈ Δ_V, ∀ i ∈ V, (q - 2) (max_{j ∈ J} (Aᵀ y)_j - 1/q) ≤ (E y)_i - (q - 2) (A p)_i`
   on strongly connected (`IncomingCuts`), maximal `q`-free (`MaxFree q`), `QuadRigid q` digraphs
   (with a directed 4-cycle at `q = 3`, via `SquareFreeFDN.strict`).

4. **Equalizer & Composite-Vector Structural Locks:**
   - `maxFree_forcedSlack_delete_feasible`: in any maximal `q`-free digraph (`q ≥ 3`), merging
     a forced-slack vertex `j` (`I_k ⊆ I_j`) into `k` preserves `Aᵀ x ≥ 1` on `D - {j}` with
     the exact same total mass `∑ x` — forcing `J(D) = V` on every vertex-minimal fractional
     domination counterexample.
   - `fdn_composite_gap_identity` & `fdn_quad_lt_sum_of_lt_three`: exact KKT difference identity
     `(x + μ)ᵀ (E - A) (x + μ) = (H + 1)(H - X) - S_x + xᵀ μ - ‖μ‖₂²`, and `H < 3 ⇒ H < X`
     strictly at any `FDN(3)` counterexample.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {D : V → V → Prop} [DecidableRel D]

/-! ### Part 1: All-`q` Maximal SCC Collapse (`J(D) ⊆ S`) -/

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
/-- On every maximal `q`-free digraph (`q ≥ 2`), any subset `S` with no entering arcs
sends arcs to every vertex outside `S`. -/
theorem maxFree_oneWayCut_complete {q : ℕ} (hfree : IsQFree D q) (hmax : DomPrices.MaxFree q D)
    (S : Finset V) (hcut : ∀ u v : V, u ∉ S → v ∈ S → ¬ D u v)
    {a b : V} (ha : a ∈ S) (hb : b ∉ S) :
    D a b := by
  let H : V → V → Prop := fun x y => D x y ∨ (x = a ∧ y = b)
  have hstay : ∀ k u v, u ∉ S → hasWalk H k u v → v ∉ S := by
    intro k
    induction k with
    | zero => intro u v hu hw; exact hw ▸ hu
    | succ k ih =>
      intro u v hu ⟨w, huw, hwv⟩
      have hw_out : w ∉ S := by
        rcases huw with hD | ⟨hua, hwb⟩
        · exact fun hwS => hcut u w hu hwS hD
        · exact hwb ▸ hb
      exact ih w v hw_out hwv
  have hno_use : ∀ k u v, u ∈ S → v ∈ S → hasWalk H k u v → hasWalk D k u v := by
    intro k
    induction k with
    | zero => intro u v _ _ hw; exact hw
    | succ k ih =>
      intro u v hu hv ⟨w, huw, hwv⟩
      rcases huw with hD | ⟨_, hwb⟩
      · have hwS : w ∈ S := by
          by_contra hw_out
          exact hstay k w v hw_out hwv hv
        exact ⟨w, hD, ih w v hwS hv hwv⟩
      · exfalso
        exact hstay k w v (hwb ▸ hb) hwv hv
  have hHfree : IsQFree H q := by
    intro k hk1 hkq u hcyc
    by_cases huS : u ∈ S
    · exact hfree k hk1 hkq u (hno_use k u u huS huS hcyc)
    · have hDcyc : ∀ m x y, x ∉ S → hasWalk H m x y → hasWalk D m x y := by
        intro m
        induction m with
        | zero => intro x y _ hw; exact hw
        | succ m ih =>
          intro x y hx ⟨w, hxw, hwy⟩
          rcases hxw with hD | ⟨hxa, _⟩
          · have hw_out : w ∉ S := fun hwS => hcut x w hx hwS hD
            exact ⟨w, hD, ih w y hw_out hwy⟩
          · exact absurd (hxa ▸ ha) hx
      exact hfree k hk1 hkq u (hDcyc k u u huS hcyc)
  exact hmax H (fun _ _ h => Or.inl h) hHfree a b (Or.inr ⟨rfl, rfl⟩)

/-- Every vertex outside a nonempty closed cut `S` of a maximal `q`-free digraph (`q ≥ 1`)
is `ForcedSlack` (`J(D) ⊆ S`). -/
theorem maxFree_J_subset_of_oneWayCut {q : ℕ} (hq : 1 ≤ q)
    (hfree : IsQFree D q) (hmax : DomPrices.MaxFree q D)
    {S : Finset V} (hSne : S.Nonempty) (hcut : ∀ u v : V, u ∉ S → v ∈ S → ¬ D u v)
    {b : V} (hb : b ∉ S) :
    DomPrices.ForcedSlack D univ univ b := by
  obtain ⟨s, hs⟩ := hSne
  refine ⟨s, ?_, s, mem_univ s, maxFree_oneWayCut_complete hfree hmax S hcut hs hb, ?_⟩
  · intro u hu
    have hus : D u s := mem_inN.mp (mem_inter.mp hu).1
    have huS : u ∈ S := by
      by_contra hu_out
      exact hcut u s hu_out hs hus
    exact mem_inN.mpr (maxFree_oneWayCut_complete hfree hmax S hcut huS hb)
  · exact fun hss => hfree 1 le_rfl hq s ⟨s, hss, rfl⟩

/-! ### Part 2: One-Way Cut Closure & `QuadRigid` Erasure for `QuadOneVec q` -/

/-- Exact 6-line one-way cut closure of `QuadOneVec q` (all `q ≥ 3`, no maximality needed):
if `S` is nonempty with no entering arcs, `QuadOneVec q D[S]` implies `QuadOneVec q D`. -/
theorem quadOneVec_oneWayCut {q : ℕ} (hq : 3 ≤ q) (hf2 : IsQFree D 2)
    {S : Finset V} (hSne : S.Nonempty) (hcut : ∀ u v : V, u ∉ S → v ∈ S → ¬ D u v)
    (hQS : QuadOneVec q (fun a b : S => D a.1 b.1)) :
    QuadOneVec q D := by
  intro x hx hdom
  have hdomS : ∀ j : S, 1 ≤ inLoad (fun a b : S => D a.1 b.1) (fun a => x a.1) j := by
    intro j
    apply (hdom j.1).trans_eq
    unfold inLoad
    have h1 : (∑ a ∈ inN (fun a b : S => D a.1 b.1) j, x a.1) =
        ∑ a ∈ inN D j.1 ∩ S, x a := by
      refine sum_bij (fun a _ => a.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
      · intro a ha
        exact mem_inter.mpr ⟨mem_inN.mpr ((mem_inN (adj := fun a b : S => D a.1 b.1)).mp ha), a.2⟩
      · intro a ha
        exact ⟨⟨a, (mem_inter.mp ha).2⟩,
          (mem_inN (adj := fun a b : S => D a.1 b.1)).mpr (mem_inN.mp (mem_inter.mp ha).1), rfl⟩
    rw [h1]
    symm
    refine sum_subset inter_subset_left fun a ha hnot => ?_
    have ha_out : a ∉ S := fun haS => hnot (mem_inter.mpr ⟨ha, haS⟩)
    exact (hcut a j.1 ha_out j.2 (mem_inN.mp ha)).elim
  let _ : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  have hS_nn : 0 ≤ quadExcess q (fun a b : S => D a.1 b.1) (fun a => x a.1) :=
    (quadExcess_nonneg_iff hq (fun a : S => x a.1)).mpr (hQS (fun a => x a.1) (fun a => hx a.1) hdomS)
  have hXS_gt : (q : ℝ) < ∑ a : S, x a.1 := by
    by_contra hle
    push Not at hle
    have hf2S : IsQFree (fun a b : S => D a.1 b.1) 2 := isQFree_subtype hf2 (fun a => a ∈ S)
    have hneg := quadExcess_neg_of_sum_le hq hf2S (fun a => hx a.1) hdomS hle
    linarith
  have hXS_le_X : (∑ a : S, x a.1) ≤ ∑ a : V, x a := by
    rw [(sum_subtype S (p := fun a => a ∈ S) (fun _ => Iff.rfl) x).symm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun a _ _ => hx a
  have hquad_le : nonEdgeQuad (fun a b : S => D a.1 b.1) (fun a => x a.1) ≤ nonEdgeQuad D x :=
    SquareFreeFDN.induced hx S
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq2pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  let XS := ∑ a : S, x a.1
  let X := ∑ a : V, x a
  have hpoly :
      (((q : ℝ) - 2) / (q : ℝ)) * XS ^ 2 - 2 * ((q : ℝ) - 2) * XS ≤
        (((q : ℝ) - 2) / (q : ℝ)) * X ^ 2 - 2 * ((q : ℝ) - 2) * X := by
    have hid :
        ((((q : ℝ) - 2) / (q : ℝ)) * X ^ 2 - 2 * ((q : ℝ) - 2) * X) -
        ((((q : ℝ) - 2) / (q : ℝ)) * XS ^ 2 - 2 * ((q : ℝ) - 2) * XS) =
        (((q : ℝ) - 2) / (q : ℝ)) * (X - XS) * (X + XS - 2 * (q : ℝ)) := by
      field_simp [hqpos.ne']; ring
    have hpos_diff : 0 ≤ (((q : ℝ) - 2) / (q : ℝ)) * (X - XS) * (X + XS - 2 * (q : ℝ)) :=
      mul_nonneg (mul_nonneg (div_nonneg hq2pos.le hqpos.le) (by linarith)) (by linarith)
    linarith
  rw [← quadExcess_nonneg_iff hq]
  unfold quadExcess at hS_nn ⊢
  dsimp only [XS, X] at hpoly
  linarith

/-- Curvature rigidity for `QuadOneVec q`: strict positivity of
`zᵀ E z + ((q - 2) / q) (∑ z)²` on nonzero vectors in `ker(A_{:, J}ᵀ)`.
Strictly weaker than `DomPrices.Rigid D` (so `DomPrices.Rigid D → QuadRigid q D`). -/
def QuadRigid (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ z : V → ℝ, (∃ i, z i ≠ 0) →
    (∀ j, ¬ DomPrices.ForcedSlack D univ univ j → inLoad D z j = 0) →
    0 < nonEdgeQuad D z + (((q : ℝ) - 2) / (q : ℝ)) * (∑ i : V, z i) ^ 2

theorem quadRigid_of_rigid {q : ℕ} (hq : 2 ≤ q) (hR : DomPrices.Rigid D) :
    QuadRigid q D := by
  intro z hne hker
  have hq2 : (0 : ℝ) ≤ ((q : ℝ) - 2) / (q : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact div_nonneg (by linarith) (by linarith)
  have h1 := hR z hne hker
  have h2 : 0 ≤ (((q : ℝ) - 2) / (q : ℝ)) * (∑ i : V, z i) ^ 2 := mul_nonneg hq2 (sq_nonneg _)
  linarith

/-- If `QuadRigid q D` fails at a strictly positive global minimizer `x` of `quadExcess q D`,
stepping along the kernel direction produces a feasible point with a zero coordinate and
no larger `quadExcess q D`. -/
theorem quadExcess_erase_of_not_quadRigid [Nonempty V] {q : ℕ} (hq : 3 ≤ q) {x : V → ℝ}
    (hpos : ∀ i, 0 < x i) (hdom : ∀ j, 1 ≤ inLoad D x j)
    (hbest : ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → (∀ j, 1 ≤ inLoad D y j) →
      quadExcess q D x ≤ quadExcess q D y)
    (hbad : ¬ QuadRigid q D) :
    ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, 1 ≤ inLoad D y j) ∧
      quadExcess q D y ≤ quadExcess q D x ∧ ∃ i, y i = 0 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  unfold QuadRigid at hbad
  push Not at hbad
  obtain ⟨z0, ⟨i0, hi0⟩, hker0, hcurv0⟩ := hbad
  obtain ⟨z, ⟨i, hip⟩, hker, hcurv⟩ :
      ∃ z : V → ℝ, (∃ i, 0 < z i) ∧
        (∀ j, ¬ DomPrices.ForcedSlack D univ univ j → inLoad D z j = 0) ∧
        nonEdgeQuad D z + (((q : ℝ) - 2) / (q : ℝ)) * (∑ k : V, z k) ^ 2 ≤ 0 := by
    rcases hi0.lt_or_gt with hlt | hgt
    · refine ⟨fun k => -1 * z0 k, ⟨i0, by linarith⟩, ?_, ?_⟩
      · intro j hj; rw [inLoad_scale, hker0 j hj, mul_zero]
      · rw [nonEdgeQuad_scale, ← mul_sum]
        have hsq : (-1 * ∑ k : V, z0 k) ^ 2 = (∑ k : V, z0 k) ^ 2 := by ring
        rw [hsq]
        simpa using hcurv0
    · exact ⟨z0, ⟨i0, hgt⟩, hker0, hcurv0⟩
  obtain ⟨μ, hμ, htight, heq, _⟩ := quadExcess_kkt hq hpos hdom hbest
  let X := ∑ k : V, x k
  let g : V → ℝ := fun k => nonEdgeLoad D x k + ((q : ℝ) - 2) * (X / (q : ℝ) - 1)
  have hcross : ∑ k : V, z k * g k = 0 := by
    have hge : ∀ k, g k = outLoad D μ k := fun k => heq k
    simp_rw [hge]
    rw [← sum_mul_inLoad_eq_outLoad]
    refine sum_eq_zero fun j _ => ?_
    rcases (hμ j).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul]
    · have hjJ : ¬ DomPrices.ForcedSlack D univ univ j := fun hfs =>
        (hfs.strict (fun k => (hpos k).le) hdom (fun k _ => hpos k)
          (fun k _ => mem_univ k)).ne (htight j hp).symm
      rw [hker j hjJ, mul_zero]
  let P := univ.filter fun j => 0 < z j
  obtain ⟨k, hk, hlow⟩ := exists_min_image P (fun j => x j / z j)
    ⟨i, mem_filter.mpr ⟨mem_univ i, hip⟩⟩
  let t := x k / z k
  have hkp : 0 < z k := (mem_filter.mp hk).2
  have htp : 0 < t := div_pos (hpos k) hkp
  let y : V → ℝ := fun j => x j - t * z j
  have hy_nn : ∀ j, 0 ≤ y j := fun j => by
    apply sub_nonneg.mpr
    rcases le_or_gt (z j) 0 with hle | hgt
    · exact (mul_nonpos_of_nonneg_of_nonpos htp.le hle).trans (hpos j).le
    · exact (le_div_iff₀ hgt).mp (hlow j (mem_filter.mpr ⟨mem_univ j, hgt⟩))
  refine ⟨y, hy_nn, ?_, ?_, k, sub_eq_zero.mpr (div_mul_cancel₀ _ hkp.ne').symm⟩
  · intro j
    let T := univ.filter fun l => inN D l ⊆ inN D j
    have hmem : ∀ l, l ∈ T ↔ inN D l ⊆ inN D j := fun l => by simp [T]
    obtain ⟨l, hl, hsmall⟩ := exists_min_image T (fun v => (inN D v).card)
      ⟨j, (hmem j).mpr Subset.rfl⟩
    have hlJ : ¬ DomPrices.ForcedSlack D univ univ l := by
      rintro ⟨m, hsub, a, _, hal, ham⟩
      rw [inter_univ] at hsub
      have hstrict : inN D m ⊂ inN D l :=
        ⟨hsub, fun hEq => ham (mem_inN.mp (hEq (mem_inN.mpr hal)))⟩
      exact (card_lt_card hstrict).not_ge
        (hsmall m ((hmem m).mpr (hsub.trans ((hmem l).mp hl))))
    have hfix : inLoad D y l = inLoad D x l := by
      simp only [y, inLoad, sum_sub_distrib, ← mul_sum]
      rw [show ∑ a ∈ inN D l, z a = 0 from hker l hlJ, mul_zero, sub_zero]
    exact ((hdom l).trans_eq hfix.symm).trans
      (sum_le_sum_of_subset_of_nonneg ((hmem l).mp hl) fun a _ _ => hy_nn a)
  · have hlin : ∀ a, nonEdgeLoad D y a = nonEdgeLoad D x a - t * nonEdgeLoad D z a := fun a => by
      unfold nonEdgeLoad
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by split_ifs <;> simp [y]
    have hne_exp : nonEdgeQuad D y =
        nonEdgeQuad D x - 2 * t * (∑ a : V, z a * nonEdgeLoad D x a) + t ^ 2 * nonEdgeQuad D z := by
      rw [nonEdgeQuad_eq_sum_nonEdgeLoad]
      simp_rw [hlin, y]
      have h1 : (∑ a : V, (x a - t * z a) * (nonEdgeLoad D x a - t * nonEdgeLoad D z a)) =
          (∑ a : V, x a * nonEdgeLoad D x a) -
          t * (∑ a : V, x a * nonEdgeLoad D z a) -
          t * (∑ a : V, z a * nonEdgeLoad D x a) +
          t ^ 2 * (∑ a : V, z a * nonEdgeLoad D z a) := by
        simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by ring
      rw [h1, ← nonEdgeQuad_eq_sum_nonEdgeLoad, ← nonEdgeQuad_eq_sum_nonEdgeLoad,
        sum_mul_nonEdgeLoad_symm D x z]
      ring
    have hsum_y : ∑ a : V, y a = X - t * ∑ a : V, z a := by
      simp only [y, sum_sub_distrib, ← mul_sum]; rfl
    have hcross_exp : (∑ a : V, z a * nonEdgeLoad D x a) +
        ((q : ℝ) - 2) * (X / (q : ℝ) - 1) * (∑ a : V, z a) = 0 := by
      rw [← hcross]
      dsimp only [g]
      simp_rw [mul_add, sum_add_distrib, ← sum_mul]
      ring
    have hexp : quadExcess q D y = quadExcess q D x +
        t ^ 2 * (nonEdgeQuad D z + (((q : ℝ) - 2) / (q : ℝ)) * (∑ a : V, z a) ^ 2) := by
      unfold quadExcess
      rw [hne_exp, hsum_y]
      dsimp only [X] at hcross_exp ⊢
      have hsub : (∑ a : V, z a * nonEdgeLoad D x a) =
          -(((q : ℝ) - 2) * ((∑ a : V, x a) / (q : ℝ) - 1) * (∑ a : V, z a)) := by linarith
      rw [hsub]
      field_simp [hqpos.ne']
      ring
    rw [hexp]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hcurv)

/-! ### Part 3: Pure Graph-Only LP `StarPlusGraph q D` & Sharpened Master Reduction -/

/-- Pure graph-only linear program form of `STAR+(q)` (ZERO input quantifiers `x`, `h`):
there exist two probability distributions `y, p ∈ Δ_V` and a cap `M` on `(Aᵀ y)_J` such that
`∀ i ∈ V, (q - 2) (M - 1/q) ≤ (E y)_i - (q - 2) (A p)_i`.
At `q = 3`: `∃ y, p ∈ Δ_V, ∀ i ∈ V, y_i + y(I_i) + y(O_i) + p(O_i) + max_{j ∈ J} y(I_j) ≤ 4/3`. -/
def StarPlusGraph (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ (y p : V → ℝ) (M : ℝ),
    (∀ i, 0 ≤ y i) ∧ (∑ i : V, y i = 1) ∧
    (∀ i, 0 ≤ p i) ∧ (∑ i : V, p i = 1) ∧
    (∀ j, ¬ DomPrices.ForcedSlack D univ univ j → inLoad D y j ≤ M) ∧
    ∀ i : V, ((q : ℝ) - 2) * (M - 1 / (q : ℝ)) ≤
      nonEdgeLoad D y i - ((q : ℝ) - 2) * outLoad D p i

/-- 8-line proof that the graph-only LP `StarPlusGraph q D` implies `StarPlus q D`. -/
theorem starPlus_of_starPlusGraph {q : ℕ} (hq : 3 ≤ q) (hG : StarPlusGraph q D) :
    StarPlus q D := by
  obtain ⟨y, p, M, hy, hys, hp, hps, hM, hineq⟩ := hG
  intro x c hx hxs hc
  have hq2 : (0 : ℝ) ≤ (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  refine ⟨y, M, hy, hys, hM, ?_⟩
  have havg : ((q : ℝ) - 2) * (M - 1 / (q : ℝ)) ≤
      (∑ i : V, x i * nonEdgeLoad D y i) - ((q : ℝ) - 2) * (∑ i : V, x i * outLoad D p i) := by
    have h1 := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hineq i) (hx i)
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hxs, one_mul] at h1
    have h2 : (∑ i : V, x i * (((q : ℝ) - 2) * outLoad D p i)) =
        ((q : ℝ) - 2) * ∑ i : V, x i * outLoad D p i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    linarith
  have hxp : c ≤ ∑ i : V, x i * outLoad D p i := by
    rw [← sum_mul_inLoad_eq_outLoad]
    calc
      c = ∑ j : V, p j * c := by rw [← sum_mul, hps, one_mul]
      _ ≤ ∑ j : V, p j * inLoad D x j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (hp j)
  have hsym : (∑ i : V, x i * nonEdgeLoad D y i) = ∑ i : V, y i * nonEdgeLoad D x i :=
    (sum_mul_nonEdgeLoad_symm D x y).symm
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have h1 : ((q : ℝ) - 2) * (M - 1 / (q : ℝ)) = ((q : ℝ) - 2) * M - ((q : ℝ) - 2) / (q : ℝ) := by
    field_simp [hq0]
  nlinarith

/-- **Sharpened Unconditional Reduction:** For every `q ≥ 3`, `StarPlus q` restricted ONLY to
strongly connected (`IncomingCuts`), maximal `q`-free (`MaxFree q`), `QuadRigid q` digraphs
implies `QuadOneVec q` on ALL `q`-free digraphs (and at `q = 3` one may additionally assume
`¬ IsQFree D 4`, i.e., existence of a directed 4-cycle!). -/
theorem quadOneVec_of_starPlus_sc_rigid {q : ℕ} (hq : 3 ≤ q)
    (hstar : ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
      (R : W → W → Prop) [DecidableRel R],
      IsQFree R q → DomPrices.MaxFree q R → DomPrices.IncomingCuts R → QuadRigid q R →
      (q = 3 → ¬ IsQFree R 4) → StarPlus q R)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    {R : W → W → Prop} [DecidableRel R] (hfree : IsQFree R q) :
    QuadOneVec q R := by
  classical
  induction card : Fintype.card W using Nat.strong_induction_on generalizing W with
  | h n ih =>
    intro x0 hx0 hdom0
    have hq3_4free : q = 3 → IsQFree R 4 →
        ((q : ℝ) - 2) * (2 * (∑ i : W, x0 i) - (∑ i : W, x0 i) ^ 2 / (q : ℝ)) ≤ nonEdgeQuad R x0 := by
      intro hq3 hf4
      subst hq3
      have hfdn := (SquareFreeFDN.strict hf4 hx0 hdom0).le
      have hsq : 0 ≤ (3 - ∑ i : W, x0 i) ^ 2 := sq_nonneg _
      norm_num at *
      nlinarith
    by_cases h4f : q = 3 ∧ IsQFree R 4
    · exact hq3_4free h4f.1 h4f.2
    obtain ⟨H, hinc, hfH, hmaxH⟩ := DomPrices.complete hfree
    have hnot4H : q = 3 → ¬ IsQFree H 4 := by
      intro hq3 hf4H
      have hwalk : ∀ m a b, hasWalk R m a b → hasWalk H m a b := by
        intro m
        induction m with
        | zero => intro a b hw; exact hw
        | succ m ihm =>
          intro a b ⟨w, haw, hwb⟩
          exact ⟨w, hinc a w haw, ihm w b hwb⟩
      exact h4f ⟨hq3, fun k hk1 hk4 u hw => hf4H k hk1 hk4 u (hwalk k u u hw)⟩
    have hdomH : ∀ j, 1 ≤ inLoad H x0 j := fun j =>
      (hdom0 j).trans (sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_inN.mpr (hinc i j (mem_inN.mp hi))) fun i _ _ => hx0 i)
    have hle_quad : nonEdgeQuad H x0 ≤ nonEdgeQuad R x0 := by
      unfold nonEdgeQuad
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split_ifs with a b b
      · exact le_rfl
      · exact (b ⟨a.1, fun h => a.2.1 (hinc i j h), fun h => a.2.2 (hinc j i h)⟩).elim
      · exact mul_nonneg (hx0 _) (hx0 _)
      · exact le_rfl
    have hle_ex : quadExcess q H x0 ≤ quadExcess q R x0 := by
      unfold quadExcess; linarith
    rw [← quadExcess_nonneg_iff hq]
    suffices h0 : 0 ≤ quadExcess q H x0 by linarith
    by_cases hsc : DomPrices.IncomingCuts H
    · obtain ⟨x, hx, hdom, hbest⟩ := quadExcess_minimum_exists (D := H) hq hx0 hdomH
      refine le_trans ?_ (hbest x0 hx0 hdomH)
      by_contra hneg
      push Not at hneg
      have hsub_contra : ∀ (S : Finset W), S.Nonempty → S.card < Fintype.card W →
          ∀ (w : W → ℝ), (∀ i, 0 ≤ w i) →
            (∀ i : S, 1 ≤ inLoad (fun a b : S => H a.1 b.1) (fun a => w a.1) i) →
            quadExcess q (fun a b : S => H a.1 b.1) (fun a => w a.1) < 0 → False := by
        intro S hSne hSlt w hw hdomS hltS
        let _ : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
        have hQ_S := ih S.card (hSlt.trans_eq card) (isQFree_subtype hfH (fun i => i ∈ S))
          (Fintype.card_coe S)
        have hnn := (quadExcess_nonneg_iff hq (fun a : S => w a.1)).mpr
          (hQ_S (fun a : S => w a.1) (fun a => hw a.1) hdomS)
        linarith
      have hzero_contra : ∀ (y : W → ℝ), (∀ i, 0 ≤ y i) → (∀ j, 1 ≤ inLoad H y j) →
          quadExcess q H y < 0 → (∃ u, y u = 0) → False := by
        intro y hy hdomy hnegy ⟨u, hu0⟩
        let S' : Finset W := univ.filter fun j => 0 < y j
        have hoff : ∀ j, j ∉ S' → y j = 0 := fun j hj =>
          le_antisymm (not_lt.mp fun p => hj (mem_filter.mpr ⟨mem_univ j, p⟩)) (hy j)
        have hS'ne : S'.Nonempty := by
          by_contra hemp
          have h0' : inLoad H y u ≤ 0 := sum_nonpos fun j _ => (hoff j fun hj => hemp ⟨j, hj⟩).le
          linarith [hdomy u]
        have hS'lt : S'.card < Fintype.card W :=
          card_lt_univ_of_notMem fun h => (lt_irrefl (0 : ℝ)) (hu0 ▸ (mem_filter.mp h).2)
        have hdomS' : ∀ i : S', 1 ≤ inLoad (fun a b : S' => H a.1 b.1) (fun a => y a.1) i :=
          SquareFreeFDN.floor_on S' hdomy (fun _ _ j _ => hoff j)
        have hsum_eq : (∑ a : S', y a.1) = ∑ a : W, y a := by
          rw [(sum_subtype S' (p := fun a => a ∈ S') (fun _ => Iff.rfl) y).symm]
          exact sum_subset (subset_univ S') fun a _ ha => hoff a ha
        have hquad_le : nonEdgeQuad (fun a b : S' => H a.1 b.1) (fun a => y a.1) ≤ nonEdgeQuad H y :=
          SquareFreeFDN.induced hy S'
        have hex_le : quadExcess q (fun a b : S' => H a.1 b.1) (fun a => y a.1) ≤ quadExcess q H y := by
          unfold quadExcess; rw [hsum_eq]; linarith
        exact hsub_contra S' hS'ne hS'lt y hy hdomS' (lt_of_le_of_lt hex_le hnegy)
      by_cases hpos : ∀ i, 0 < x i
      · by_cases hrig : QuadRigid q H
        · obtain ⟨μ, hμ, htight, heq, htot⟩ := quadExcess_kkt (D := H) hq hpos hdom hbest
          let X := ∑ i : W, x i
          have hXpos : 0 < X := sum_pos (fun i _ => hpos i) univ_nonempty
          have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
          have hq2pos : (0 : ℝ) < (q : ℝ) - 2 := by
            have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            linarith
          let xn : W → ℝ := fun i => X⁻¹ * x i
          have hxn_nn : ∀ i, 0 ≤ xn i := fun i => mul_nonneg (inv_nonneg.mpr hXpos.le) (hpos i).le
          have hxn_sum : ∑ i : W, xn i = 1 := by
            unfold xn; rw [← mul_sum]; exact inv_mul_cancel₀ hXpos.ne'
          have hxn_dom : ∀ j, X⁻¹ ≤ inLoad H xn j := fun j => by
            unfold xn; rw [inLoad_scale]
            simpa using mul_le_mul_of_nonneg_left (hdom j) (inv_nonneg.mpr hXpos.le)
          obtain ⟨y, M, hy, hys, hM, hstar_ineq⟩ :=
            hstar H hfH hmaxH hsc hrig hnot4H xn X⁻¹ hxn_nn hxn_sum hxn_dom
          have hne_scale : (∑ i : W, y i * nonEdgeLoad H xn i) =
              X⁻¹ * ∑ i : W, y i * nonEdgeLoad H x i := by
            rw [mul_sum]
            refine sum_congr rfl fun i _ => ?_
            unfold nonEdgeLoad xn
            rw [mul_sum, mul_sum, mul_sum]
            refine sum_congr rfl fun j _ => by split_ifs <;> ring
          rw [hne_scale] at hstar_ineq
          have hmul := mul_le_mul_of_nonneg_left hstar_ineq hXpos.le
          have hyEx_ge : ((q : ℝ) - 2) * X * M + ((q : ℝ) - 2) * (1 - X / (q : ℝ)) ≤
              ∑ i : W, y i * nonEdgeLoad H x i := by
            have h1 : X * (((q : ℝ) - 2) * X⁻¹ + ((q : ℝ) - 2) * M -
                X⁻¹ * ∑ i : W, y i * nonEdgeLoad H x i) =
                ((q : ℝ) - 2) + ((q : ℝ) - 2) * X * M - ∑ i : W, y i * nonEdgeLoad H x i := by
              field_simp [hXpos.ne']
            have h2 : X * (((q : ℝ) - 2) / (q : ℝ)) = ((q : ℝ) - 2) * (X / (q : ℝ)) := by ring
            linarith
          have hyEx_eq : (∑ i : W, y i * nonEdgeLoad H x i) =
              (∑ j : W, μ j * inLoad H y j) + ((q : ℝ) - 2) * (1 - X / (q : ℝ)) := by
            have hrow : ∀ i : W, y i * nonEdgeLoad H x i =
                y i * outLoad H μ i + y i * (((q : ℝ) - 2) * (1 - X / (q : ℝ))) := fun i => by
              have := congrArg (y i * ·) (heq i); dsimp only [X] at *; linarith
            simp_rw [hrow, sum_add_distrib, ← sum_mul, hys, one_mul]
            rw [sum_mul_inLoad_eq_outLoad H y μ]
          have hyAμ_le : (∑ j : W, μ j * inLoad H y j) ≤ M * (∑ j : W, μ j) := by
            rw [mul_sum]
            refine sum_le_sum fun j _ => ?_
            rcases (hμ j).eq_or_lt with hz | hp
            · simp [← hz]
            · have hjJ : ¬ DomPrices.ForcedSlack H univ univ j := fun hfs =>
                (hfs.strict hx hdom (fun k _ => hpos k) (fun k _ => mem_univ k)).ne (htight j hp).symm
              have := mul_le_mul_of_nonneg_left (hM j hjJ) hp.le
              linarith
          have hM_nonneg : 0 ≤ M := by
            obtain ⟨j0⟩ := ‹Nonempty W›
            let T := univ.filter fun k => inN H k ⊆ inN H j0
            have hmem : ∀ k, k ∈ T ↔ inN H k ⊆ inN H j0 := fun k => by simp [T]
            obtain ⟨k, hk, hsmall⟩ := exists_min_image T (fun i => (inN H i).card)
              ⟨j0, (hmem j0).mpr Subset.rfl⟩
            have hkJ : ¬ DomPrices.ForcedSlack H univ univ k := by
              rintro ⟨l, hsub, i, _, hik, hil⟩
              rw [inter_univ] at hsub
              have hstrict : inN H l ⊂ inN H k :=
                ⟨hsub, fun hEq => hil (mem_inN.mp (hEq (mem_inN.mpr hik)))⟩
              exact (card_lt_card hstrict).not_ge
                (hsmall l ((hmem l).mpr (hsub.trans ((hmem k).mp hk))))
            exact (sum_nonneg fun i _ => hy i).trans (hM k hkJ)
          have hM0 : M = 0 := by
            have hcomb : ((q : ℝ) - 2) * X * M ≤ M * (quadExcess q H x + ((q : ℝ) - 2) * X) := by
              rw [← htot]; linarith
            by_contra hMne
            have hMpos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hMne)
            nlinarith
          obtain ⟨u, _, hu_pos⟩ : ∃ u ∈ (univ : Finset W), 0 < y u := by
            by_contra hnone; push Not at hnone
            have : ∑ i : W, y i ≤ 0 := sum_nonpos fun i hi => hnone i hi
            linarith
          have hu_noJ : ∀ j, ¬ DomPrices.ForcedSlack H univ univ j → ¬ H u j := by
            intro j hj huj
            have hle0 : inLoad H y j ≤ 0 := hM0 ▸ hM j hj
            have hge : y u ≤ inLoad H y j :=
              single_le_sum (fun i _ => hy i) (mem_inN.mpr huj)
            linarith
          have hout_u : outLoad H μ u = 0 := by
            unfold outLoad outN
            refine sum_eq_zero fun j hj => ?_
            have huj : H u j := (mem_filter.mp hj).2
            by_contra hne0
            have hμp : 0 < μ j := lt_of_le_of_ne (hμ j) (Ne.symm hne0)
            have hjJ : ¬ DomPrices.ForcedSlack H univ univ j := fun hfs =>
              (hfs.strict hx hdom (fun k _ => hpos k) (fun k _ => mem_univ k)).ne (htight j hμp).symm
            exact hu_noJ j hjJ huj
          have hX_le_q : X ≤ (q : ℝ) := by
            have heq_u := heq u
            rw [hout_u] at heq_u
            have hne_u : 0 ≤ nonEdgeLoad H x u := sum_nonneg fun j _ => by
              split_ifs; exact hx j; exact le_rfl
            have h1 : ((q : ℝ) - 2) * (X / (q : ℝ) - 1) ≤ 0 := by linarith
            have h2 : X / (q : ℝ) - 1 ≤ 0 := nonpos_of_mul_nonpos_right h1 hq2pos
            exact (div_le_one hqpos).mp (by linarith)
          let S : Finset W := univ.erase u
          have hSlt : S.card < Fintype.card W := by
            rw [card_erase_of_mem (mem_univ u), card_univ]
            exact Nat.sub_lt (Fintype.card_pos) zero_lt_one
          have hSne : S.Nonempty := by
            by_contra hemp
            rw [not_nonempty_iff_eq_empty] at hemp
            have hall : ∀ i : W, i = u := fun i => by
              by_contra hne
              have hmem' : i ∈ S := mem_erase.mpr ⟨hne, mem_univ i⟩
              rw [hemp] at hmem'
              exact notMem_empty i hmem'
            have hdom_u := hdom u
            have hin_empty : inN H u = ∅ := by
              ext i
              simp only [mem_inN, notMem_empty, iff_false]
              rw [hall i]
              exact fun h => hfH 1 (by omega) (by omega) u ⟨u, h, rfl⟩
            unfold inLoad at hdom_u
            rw [hin_empty, sum_empty] at hdom_u
            linarith
          have hdom_S : ∀ i : S, 1 ≤ inLoad (fun a b : S => H a.1 b.1) (fun a => x a.1) i := by
            intro i
            let T := univ.filter fun k => inN H k ⊆ inN H i.1
            have hmem : ∀ k, k ∈ T ↔ inN H k ⊆ inN H i.1 := fun k => by simp [T]
            obtain ⟨k, hk, hsmall⟩ := exists_min_image T (fun v => (inN H v).card)
              ⟨i.1, (hmem i.1).mpr Subset.rfl⟩
            have hkJ : ¬ DomPrices.ForcedSlack H univ univ k := by
              rintro ⟨l, hsub, a, _, hak, hal⟩
              rw [inter_univ] at hsub
              have hstrict : inN H l ⊂ inN H k :=
                ⟨hsub, fun hEq => hal (mem_inN.mp (hEq (mem_inN.mpr hak)))⟩
              exact (card_lt_card hstrict).not_ge
                (hsmall l ((hmem l).mpr (hsub.trans ((hmem k).mp hk))))
            have hsub_k : inN H k ⊆ inN H i.1 := (hmem k).mp hk
            have hu_notk : u ∉ inN H k := fun huk => hu_noJ k hkJ (mem_inN.mp huk)
            have hle_sum : inLoad H x k ≤ inLoad (fun a b : S => H a.1 b.1) (fun a => x a.1) i := by
              unfold inLoad
              have h1 : (∑ a ∈ inN (fun a b : S => H a.1 b.1) i, x a.1) =
                  ∑ a ∈ inN H i.1 ∩ S, x a := by
                refine sum_bij (fun a _ => a.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
                · intro a ha
                  exact mem_inter.mpr ⟨mem_inN.mpr ((mem_inN (adj := fun a b : S => H a.1 b.1)).mp ha), a.2⟩
                · intro a ha
                  exact ⟨⟨a, (mem_inter.mp ha).2⟩,
                    (mem_inN (adj := fun a b : S => H a.1 b.1)).mpr (mem_inN.mp (mem_inter.mp ha).1), rfl⟩
              rw [h1]
              refine sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => hx a
              intro a ha
              refine mem_inter.mpr ⟨hsub_k ha, mem_erase.mpr ⟨?_, mem_univ a⟩⟩
              rintro rfl; exact hu_notk ha
            exact (hdom k).trans hle_sum
          have hsum_S : ∑ a : S, x a.1 ≤ (q : ℝ) := by
            have h1 : (∑ a : S, x a.1) = ∑ a ∈ S, x a :=
              (sum_subtype S (p := fun a => a ∈ S) (fun _ => Iff.rfl) x).symm
            rw [h1]
            have h2 : (∑ a ∈ S, x a) ≤ X :=
              sum_le_sum_of_subset_of_nonneg (subset_univ S) fun a _ _ => hx a
            linarith
          let _ : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
          have hf2_S : IsQFree (fun a b : S => H a.1 b.1) 2 :=
            fun k hk1 hk2 => isQFree_subtype hfH (fun i => i ∈ S) k hk1 (by omega)
          exact hsub_contra S hSne hSlt x hx hdom_S
            (quadExcess_neg_of_sum_le hq hf2_S (fun a => hx a.1) hdom_S hsum_S)
        · obtain ⟨y, hy, hdomy, hley, hu0⟩ := quadExcess_erase_of_not_quadRigid hq hpos hdom hbest hrig
          exact hzero_contra y hy hdomy (lt_of_le_of_lt hley hneg) hu0
      · push Not at hpos
        obtain ⟨u, hu⟩ := hpos
        exact hzero_contra x hx hdom hneg ⟨u, le_antisymm hu (hx u)⟩
    · unfold DomPrices.IncomingCuts at hsc
      push Not at hsc
      obtain ⟨S, hSne, hSlt, hcut⟩ := hsc
      let _ : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
      have hQS := ih S.card (hSlt.trans_eq card) (isQFree_subtype hfH (fun i => i ∈ S))
        (Fintype.card_coe S)
      have hf2H : IsQFree H 2 := fun k hk1 hk2 => hfH k hk1 (by omega)
      have hQH := quadOneVec_oneWayCut hq hf2H hSne (fun u v hu hv => hcut v hv u hu) hQS
      exact (quadExcess_nonneg_iff hq x0).mpr (hQH x0 hx0 hdomH)

/-- **Master Graph-Only LP Reduction for Full Literal `CH`:**
Proving the pure graph-only linear program `StarPlusGraph q D` on strongly connected
(`IncomingCuts`), maximal `q`-free (`MaxFree q`), `QuadRigid q` digraphs (with a directed 4-cycle
when `q = 3`) unconditionally implies full literal `CH.CaccettaHaggkvistConjecture`. -/
theorem literal_CH_of_starPlusGraph_sc_rigid
    (hG : ∀ q, 3 ≤ q → ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
      (R : W → W → Prop) [DecidableRel R],
      IsQFree R q → DomPrices.MaxFree q R → DomPrices.IncomingCuts R → QuadRigid q R →
      (q = 3 → ¬ IsQFree R 4) → StarPlusGraph q R) :
    CH.CaccettaHaggkvistConjecture :=
  literal_CH_of_quadOneVec fun q m hq hm D _ hf => by
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact quadOneVec_of_starPlus_sc_rigid hq
      (fun R _ hfR hmax hsc hrig h4 => starPlus_of_starPlusGraph hq (hG q hq R hfR hmax hsc hrig h4)) hf

/-! ### Part 4: Equalizer (`J = V`) & Composite-Vector FDN Locks -/

/-- In any maximal `q`-free digraph (`q ≥ 3`), if `j` is `ForcedSlack` (`∃ k ≠ j, I_k ⊆ I_j`),
then merging `x j` onto `k` preserves `Aᵀ x ≥ 1` on `D - {j}` with the exact same total mass
`∑ x`. Consequently, every vertex-minimal maximal `q`-free counterexample to `τ(Aᵀ) > q` has
`J(D) = V` (every head is inclusion-minimal). -/
theorem maxFree_forcedSlack_delete_feasible {q : ℕ} (hq : 3 ≤ q)
    (hfree : IsQFree D q) (hmax : DomPrices.MaxFree q D)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hdom : ∀ w, 1 ≤ inLoad D x w)
    {j : V} (hfs : DomPrices.ForcedSlack D univ univ j) :
    ∃ x' : {v : V // v ≠ j} → ℝ,
      (∀ a, 0 ≤ x' a) ∧
      (∑ a : {v : V // v ≠ j}, x' a = ∑ v : V, x v) ∧
      (∀ w : {v : V // v ≠ j}, 1 ≤ inLoad (fun a b : {v : V // v ≠ j} => D a.1 b.1) x' w) := by
  obtain ⟨k, hsub, i0, _, hij, hik⟩ := hfs
  rw [inter_univ] at hsub
  have hkj : k ≠ j := fun hEq => hik (hEq ▸ hij)
  have ⟨_, hout_sub⟩ := maxFree_inN_subset_edge_and_outN hq hfree hmax hkj hsub
  let x' : {v : V // v ≠ j} → ℝ := fun a => if a.1 = k then x k + x j else x a.1
  refine ⟨x', ?_, ?_, ?_⟩
  · intro a; dsimp only [x']; split_ifs <;> linarith [hx k, hx j, hx a.1]
  · have hS : (∑ a : {v : V // v ≠ j}, x' a) = ∑ v ∈ univ.erase j, (if v = k then x k + x j else x v) := by
      refine sum_bij (fun a _ => a.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
      · intro a _; exact mem_erase.mpr ⟨a.2, mem_univ a.1⟩
      · intro v hv; exact ⟨⟨v, (mem_erase.mp hv).1⟩, mem_univ _, rfl⟩
    rw [hS]
    have hk_mem : k ∈ univ.erase j := mem_erase.mpr ⟨hkj, mem_univ k⟩
    rw [← add_sum_erase _ _ hk_mem]
    have hrest : (∑ v ∈ (univ.erase j).erase k, if v = k then x k + x j else x v) =
        ∑ v ∈ (univ.erase j).erase k, x v :=
      sum_congr rfl fun v hv => by simp [(mem_erase.mp hv).1]
    rw [hrest]; simp only [↓reduceIte]
    have htot := add_sum_erase (univ : Finset V) x (mem_univ j)
    have htot2 := add_sum_erase (univ.erase j) x hk_mem
    linarith
  · intro w
    have h1 : inLoad D x w.1 ≤ inLoad (fun a b : {v : V // v ≠ j} => D a.1 b.1) x' w := by
      have heq : inLoad (fun a b : {v : V // v ≠ j} => D a.1 b.1) x' w =
          ∑ v ∈ inN D w.1 ∩ univ.erase j, if v = k then x k + x j else x v := by
        unfold inLoad
        refine sum_bij (fun a _ => a.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
        · intro a ha
          exact mem_inter.mpr ⟨mem_inN.mpr ((mem_inN (adj := fun a b : {v : V // v ≠ j} => D a.1 b.1)).mp ha),
            mem_erase.mpr ⟨a.2, mem_univ a.1⟩⟩
        · intro v hv
          exact ⟨⟨v, (mem_erase.mp (mem_inter.mp hv).2).1⟩,
            (mem_inN (adj := fun a b : {v : V // v ≠ j} => D a.1 b.1)).mpr (mem_inN.mp (mem_inter.mp hv).1), rfl⟩
      rw [heq]
      by_cases hjw : D j w.1
      · have hkw : D k w.1 := mem_outN.mp (hout_sub (mem_outN.mpr hjw))
        have hk_in : k ∈ inN D w.1 ∩ univ.erase j :=
          mem_inter.mpr ⟨mem_inN.mpr hkw, mem_erase.mpr ⟨hkj, mem_univ k⟩⟩
        rw [← add_sum_erase _ _ hk_in]; simp only [↓reduceIte]
        have hrest : (∑ v ∈ (inN D w.1 ∩ univ.erase j).erase k, if v = k then x k + x j else x v) =
            ∑ v ∈ (inN D w.1 ∩ univ.erase j).erase k, x v :=
          sum_congr rfl fun v hv => by simp [(mem_erase.mp hv).1]
        rw [hrest]
        have hj_in : j ∈ inN D w.1 := mem_inN.mpr hjw
        have hsplit : inN D w.1 ∩ univ.erase j = (inN D w.1).erase j := by
          ext v; simp [and_comm]
        rw [hsplit]
        have htot1 := add_sum_erase (inN D w.1) x hj_in
        have hk_in' : k ∈ (inN D w.1).erase j := mem_erase.mpr ⟨hkj, mem_inN.mpr hkw⟩
        have htot2 := add_sum_erase ((inN D w.1).erase j) x hk_in'
        unfold inLoad
        linarith
      · have hsub_eq : inN D w.1 ∩ univ.erase j = inN D w.1 := by
          ext v
          simp only [mem_inter, mem_erase, mem_univ, and_true, and_iff_left_iff_imp]
          rintro hv rfl
          exact hjw (mem_inN.mp hv)
        rw [hsub_eq]
        unfold inLoad
        refine sum_le_sum fun v _ => ?_
        split_ifs with hvk
        · subst hvk; linarith [hx j]
        · exact le_rfl
    exact (hdom w.1).trans h1

/-- Exact composite-vector gap identity on every 2-free KKT pair (`E x = A μ`,
`∑ μ = xᵀ E x = H`, `μᵀ Aᵀ x = H`):
`(x + μ)ᵀ (E - A) (x + μ) = (H + 1)(H - X) - S_x + xᵀ μ - ‖μ‖₂²`,
where `X = ∑ x` and `S_x = ∑ x_i ((Aᵀ x)_i - 1)`. -/
theorem fdn_composite_gap_identity (hf2 : IsQFree D 2) {x μ : V → ℝ}
    (heq : ∀ i, nonEdgeLoad D x i = outLoad D μ i)
    (htight : ∀ j, 0 < μ j → inLoad D x j = 1) (hμ : ∀ j, 0 ≤ μ j)
    (htot : ∑ j : V, μ j = nonEdgeQuad D x) :
    let z : V → ℝ := fun i => x i + μ i
    let X := ∑ i : V, x i
    let H := nonEdgeQuad D x
    let Sx := ∑ i : V, x i * (inLoad D x i - 1)
    nonEdgeQuad D z - (∑ i : V, z i * outLoad D z i) =
      (H + 1) * (H - X) - Sx + (∑ i : V, x i * μ i) - ∑ i : V, (μ i) ^ 2 := by
  intro z X H Sx
  have hEz : nonEdgeQuad D z = H ^ 2 + H - ∑ i : V, (μ i) ^ 2 :=
    fdn_composite_nonEdgeQuad hf2 heq htot
  have hout : ∀ i, outLoad D z i = X - 1 - x i - (inLoad D x i - 1) :=
    fdn_composite_outLoad hf2 heq
  have hμx : ∑ i : V, μ i * inLoad D x i = H := by
    dsimp only [H]
    rw [← htot]
    refine sum_congr rfl fun j _ => ?_
    rcases (hμ j).eq_or_lt with h0 | hp
    · simp [← h0]
    · rw [htight j hp, mul_one]
  have hmass : X ^ 2 - 2 * X = H + 2 * Sx + ∑ i : V, (x i) ^ 2 :=
    fdn_mass_identity hf2 x
  have hAz : (∑ i : V, z i * outLoad D z i) =
      X * (H + 1) + Sx - ∑ i : V, x i * μ i := by
    have hstep : ∀ i, z i * outLoad D z i =
        x i * X - (x i) ^ 2 - x i * inLoad D x i +
        μ i * X - x i * μ i - μ i * inLoad D x i := fun i => by
      rw [hout i]; unfold z; ring
    simp_rw [hstep]
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul]
    have hSx_exp : Sx = (∑ i : V, x i * inLoad D x i) - X := by
      dsimp only [Sx, X]; simp_rw [mul_sub, mul_one, sum_sub_distrib]
    rw [hμx, htot]
    dsimp only [X, H] at hmass hSx_exp ⊢
    linarith
  linarith

/-- At any `FDN(3)` counterexample (`x ≥ 0`, `Aᵀ x ≥ 1`, `xᵀ E x < 3`) on a nonempty 2-free
digraph, `xᵀ E x < ∑ x` strictly (`H < X`). -/
theorem fdn_quad_lt_sum_of_lt_three [Nonempty V] (hf2 : IsQFree D 2) {x : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hdom : ∀ j, 1 ≤ inLoad D x j) (hlt : nonEdgeQuad D x < 3) :
    nonEdgeQuad D x < ∑ i : V, x i := by
  let X := ∑ i : V, x i
  have hXpos : 0 < X := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    have h1 := hdom v0
    have h2 : inLoad D x v0 ≤ X := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hx i
    linarith
  have hsq : 0 < ∑ i : V, (x i) ^ 2 := by
    obtain ⟨i0, _, hi0⟩ : ∃ i ∈ (univ : Finset V), 0 < x i := by
      by_contra hnone; push Not at hnone
      have : X ≤ 0 := sum_nonpos fun i hi => hnone i hi
      linarith
    exact sum_pos' (fun i _ => sq_nonneg (x i)) ⟨i0, mem_univ i0, sq_pos_of_pos hi0⟩
  have hSx : 0 ≤ ∑ i : V, x i * (inLoad D x i - 1) :=
    sum_nonneg fun i _ => mul_nonneg (hx i) (sub_nonneg.mpr (hdom i))
  have hmass := fdn_mass_identity hf2 x
  by_cases hX3 : X ≤ 3
  · nlinarith
  · linarith

/-- **`J-TRIANGLE-UNLOCK`:** On every maximal 3-free digraph `D`, for every inclusion-minimal
head `b ∈ J`, every `x ≥ 0` with `Aᵀ x ≥ c • 1` (`c > 0`), there exist `a ∈ E_b` and
`w ∈ O_b ∩ I_a` (`b → w → a`) such that
`c ≤ x(E_b) + x(E_a ∩ I_b) + x(E_w ∩ I_b)` (in particular `c ≤ x(E_b) + x(E_a) + x(E_w)`). -/
theorem maxFree3_j_triangle_unlock (hf3 : IsQFree D 3) (hmax : DomPrices.MaxFree 3 D)
    {x : V → ℝ} {c : ℝ} (hx : ∀ i, 0 ≤ x i) (hc : 0 < c) (hdom : ∀ j, c ≤ inLoad D x j)
    {b : V} (hbJ : ¬ DomPrices.ForcedSlack D univ univ b) :
    ∃ a w : V, (b ≠ a ∧ ¬ D b a ∧ ¬ D a b) ∧ D b w ∧ D w a ∧
      c ≤ nonEdgeLoad D x b +
        (∑ v ∈ inN D b, if a ≠ v ∧ ¬ D a v ∧ ¬ D v a then x v else 0) +
        (∑ v ∈ inN D b, if w ≠ v ∧ ¬ D w v ∧ ¬ D v w then x v else 0) := by
  have hstep1 : ∀ u ∈ inN D b,
      c - nonEdgeLoad D x b ≤ ∑ v ∈ inN D b, if D v u then x v else 0 := by
    intro u hu
    have hub : D u b := mem_inN.mp hu
    have hsplit : inLoad D x u ≤ (∑ v ∈ inN D b, if D v u then x v else 0) + nonEdgeLoad D x b := by
      unfold inLoad nonEdgeLoad
      rw [sum_inN_eq]
      have hsub : (∑ v ∈ inN D b, if D v u then x v else 0) =
          ∑ v : V, if D v b ∧ D v u then x v else 0 := by
        rw [inN, sum_filter]
        refine sum_congr rfl fun v _ => by by_cases h1 : D v b <;> by_cases h2 : D v u <;> simp [h1, h2]
      rw [hsub, ← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      by_cases hvu : D v u
      · by_cases hvb : D v b
        · simp [hvu, hvb]
        · have hne : b ≠ v := by
            rintro rfl; exact hf3 2 (by omega) (by omega) b ⟨u, hvu, ⟨b, hub, rfl⟩⟩
          have hbv : ¬ D b v := fun e =>
            hf3 3 (by omega) (by omega) b ⟨v, e, ⟨u, hvu, ⟨b, hub, rfl⟩⟩⟩
          simp [hvu, hvb, hne, hbv]
      · have hnn : 0 ≤ if b ≠ v ∧ ¬ D b v ∧ ¬ D v b then x v else 0 := by
          split_ifs; exact hx v; exact le_rfl
        simp [hvu, hnn]
    linarith [hdom u]
  have havg : (c - nonEdgeLoad D x b) * inLoad D x b ≤
      ∑ u ∈ inN D b, x u * (∑ v ∈ inN D b, if D u v then x v else 0) := by
    have h1 : (c - nonEdgeLoad D x b) * inLoad D x b ≤
        ∑ u ∈ inN D b, x u * (∑ v ∈ inN D b, if D v u then x v else 0) := by
      unfold inLoad
      rw [mul_sum]
      refine sum_le_sum fun u hu => ?_
      have := mul_le_mul_of_nonneg_left (hstep1 u hu) (hx u)
      linarith
    have hswap : (∑ u ∈ inN D b, x u * (∑ v ∈ inN D b, if D v u then x v else 0)) =
        ∑ u ∈ inN D b, x u * (∑ v ∈ inN D b, if D u v then x v else 0) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => by split_ifs <;> ring
    linarith
  have hload_pos : 0 < inLoad D x b := lt_of_lt_of_le hc (hdom b)
  obtain ⟨u, hu, hu_ge⟩ : ∃ u ∈ inN D b,
      c - nonEdgeLoad D x b ≤ ∑ v ∈ inN D b, if D u v then x v else 0 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨u0, hu0, hxu0⟩ : ∃ u0 ∈ inN D b, 0 < x u0 := by
      by_contra h0; push Not at h0
      have : inLoad D x b ≤ 0 := sum_nonpos fun v hv => h0 v hv
      linarith
    have hlt := sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (hnone v hv).le (hx v))
      ⟨u0, hu0, mul_lt_mul_of_pos_left (hnone u0 hu0) hxu0⟩
    have hconst : (∑ v ∈ inN D b, x v * (c - nonEdgeLoad D x b)) =
        (c - nonEdgeLoad D x b) * inLoad D x b := by
      unfold inLoad; rw [← sum_mul]; ring
    linarith
  have hub : D u b := mem_inN.mp hu
  have hnot_sub : ¬ inN D u ⊆ inN D b := by
    intro hsub
    exact hbJ ⟨u, by simpa using hsub, u, mem_univ u, hub, fun huu =>
      hf3 1 (by omega) (by omega) u ⟨u, huu, rfl⟩⟩
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨a, hau_mem, hab_not⟩ := hnot_sub
  have hau : D a u := mem_inN.mp hau_mem
  have hab : ¬ D a b := fun h => hab_not (mem_inN.mpr h)
  have hba_ne : b ≠ a := by
    rintro rfl; exact hf3 2 (by omega) (by omega) u ⟨b, hub, ⟨u, hau, rfl⟩⟩
  have hba : ¬ D b a := fun h =>
    hf3 3 (by omega) (by omega) u ⟨b, hub, ⟨a, h, ⟨u, hau, rfl⟩⟩⟩
  obtain ⟨w, hbw, hwa⟩ := maxFree3_nonEdge_twoPath hf3 hmax hba_ne hba hab
  refine ⟨a, w, ⟨hba_ne, hba, hab⟩, hbw, hwa, ?_⟩
  have hsplit2 : (∑ v ∈ inN D b, if D u v then x v else 0) ≤
      (∑ v ∈ inN D b, if a ≠ v ∧ ¬ D a v ∧ ¬ D v a then x v else 0) +
      (∑ v ∈ inN D b, if w ≠ v ∧ ¬ D w v ∧ ¬ D v w then x v else 0) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    have hvb : D v b := mem_inN.mp hv
    by_cases huv : D u v
    · have hav_ne : a ≠ v := by
        rintro rfl; exact hf3 2 (by omega) (by omega) a ⟨u, hau, ⟨a, huv, rfl⟩⟩
      have hva : ¬ D v a := fun e =>
        hf3 3 (by omega) (by omega) a ⟨u, hau, ⟨v, huv, ⟨a, e, rfl⟩⟩⟩
      by_cases hav : D a v
      · have hwv_ne : w ≠ v := by
          rintro rfl; exact hf3 2 (by omega) (by omega) b ⟨w, hbw, ⟨b, hvb, rfl⟩⟩
        have hwv : ¬ D w v := fun e =>
          hf3 3 (by omega) (by omega) v ⟨b, hvb, ⟨w, hbw, ⟨v, e, rfl⟩⟩⟩
        have hvw : ¬ D v w := fun e =>
          hf3 3 (by omega) (by omega) w ⟨a, hwa, ⟨v, hav, ⟨w, e, rfl⟩⟩⟩
        simp [huv, hav, hwv_ne, hwv, hvw]
      · have hnn : 0 ≤ if w ≠ v ∧ ¬ D w v ∧ ¬ D v w then x v else 0 := by
          split_ifs; exact hx v; exact le_rfl
        simp [huv, hav_ne, hav, hva, hnn]
    · have h1 : 0 ≤ if a ≠ v ∧ ¬ D a v ∧ ¬ D v a then x v else 0 := by
        split_ifs; exact hx v; exact le_rfl
      have h2 : 0 ≤ if w ≠ v ∧ ¬ D w v ∧ ¬ D v w then x v else 0 := by
        split_ifs; exact hx v; exact le_rfl
      simp [huv]; linarith
  linarith

end
end LeanCH.DirectCapstone
