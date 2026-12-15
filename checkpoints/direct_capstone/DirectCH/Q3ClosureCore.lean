import checkpoints.direct_capstone.DirectCH.HarmonicBootstrap
import Mathlib.LinearAlgebra.Dimension.Finrank
import OAI.Combinatorics.SecondNeighborhood.Main

/-! # All-`r` `n ≤ 3r` Closure Core for Full Literal `CH(3)`

Retains the FULL `n ≤ 3r` minimal-counterexample structure (never dropping `n ≤ 3r`!):
1. **Exact Uncapped Poisson Equation (`exists_exact_poisson_potential`, `poisson_minimizer_dichotomy_at_3r`):**
   On any strongly connected `r`-out-regular `3`-free digraph on `n ≤ 3r` vertices, the stationary
   average deficit satisfies `c := ∑ α_v (r - |N₂⁺(v)|) ≥ 1`, and rank-nullity on `I - P` yields
   an EXACT uncapped nonnegative Poisson potential `h : V → ℝ≥0` (`min h = 0` attained at `u0`) solving
   `h v - (1 / r) ∑_{w ∈ outN v} h w = (|N₂⁺(v)| - r) + c` at EVERY vertex `v ∈ V`.
   At `u0`, EITHER `D` is `r`-regular on `n = 3r` vertices with `|N₂⁺(v)| = r - 1` EVERYWHERE,
   OR `r - |N₂⁺(u0)| = c + (1 / r) ∑_{outN(u0)} h ≥ 2`!
2. **Exact `n = 3r` Arc-Triangle Floor & `r`-Regular Four-Layer Conservation (`ch3_arc_triangle_floor_3r`,
   `ch3_r_regular_3r_four_layer`, `ch3_r_regular_3r_strict_eH_gt_r`):**
   Proves `d⁻(x) + d⁻(y) ≤ r + t(x, y)` on EVERY arc `x → y`, the exact 4-layer identities on
   `V = {v} ⊔ H ⊔ B ⊔ I` (`e_HI = 0`, `e_HB = r² - e_H`, `e_BI = r² - e_I`, `e_IB = e_H - e_B - r`,
   `e_BH = e_I - e_B - r`, `e_IH = r² - e_H - e_I + e_B`, `3 T(D) = n r² + ∑_v e_B(v) ≥ n r²`),
   and rules out `e_H(v) = r` for every vertex (`r + 1 ≤ e_H(v)` when `r ≥ 2`).
3. **75%-Density `3`-Free `local_tri_thin` Expansion (`local_tri_thin_three_quarters`):**
   Upgrades `cor:sub-two-thirds` from `2/3` to `3/4` (`|S| ≤ ((3r + 1) / 4) * k⁺`) using inductive
   `CH(3)` on `S⁺(u) ⊆ outN(u)`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.Q3ClosureCore

open Finset
open scoped Classical
open LeanCH.DirectCapstone
open LeanCH.DirectCapstone.ResidualFlow
open LeanCH.DirectCapstone.HarmonicBootstrap

noncomputable section

/-! ## Section 1: Exact Uncapped Poisson Equation via Rank-Nullity on Strongly Connected `r`-Out-Regular Digraphs -/

section ExactPoisson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Strong connectivity on all of `V`: every `a` reaches every `b` by a directed walk. -/
def IsStronglyConnected (D : V → V → Prop) : Prop :=
  ∀ a b : V, ∃ k : ℕ, hasWalk D k a b

omit [DecidableEq V] in
private lemma constant_of_harmonic_sc {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) (hreg : IsOutRegular D r) (hsc : IsStronglyConnected D)
    {h : V → ℝ} (hh : ∀ v : V, h v - (∑ w ∈ outN D v, h w) / (r : ℝ) = 0)
    (a b : V) : h a = h b := by
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have : Nonempty V := ⟨a⟩
  obtain ⟨uMax, _, hmax⟩ := exists_max_image univ h univ_nonempty
  -- First show `h v = h uMax` for every `v` reachable from `uMax`!
  have hwalk_eq : ∀ {k : ℕ} {x y : V}, hasWalk D k x y → h x = h uMax → h y = h uMax := by
    intro k
    induction k with
    | zero => intro x y h0 hx; subst h0; exact hx
    | succ k ih =>
      intro x y ⟨z, hxz, hzy⟩ hx
      have hsum_eq : ∑ w ∈ outN D x, h w = (r : ℝ) * h uMax := by
        have h1 := hh x
        rw [hx] at h1
        have hdiv : (∑ w ∈ outN D x, h w) / (r : ℝ) = h uMax := by linarith
        calc ∑ w ∈ outN D x, h w = ((∑ w ∈ outN D x, h w) / (r : ℝ)) * (r : ℝ) := (div_mul_cancel₀ _ hrp.ne').symm
          _ = (r : ℝ) * h uMax := by rw [hdiv]; ring
      have hdiff0 : ∑ w ∈ outN D x, (h uMax - h w) = 0 := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hreg x, hsum_eq, sub_self]
      have hall := (sum_eq_zero_iff_of_nonneg fun w _ => sub_nonneg.mpr (hmax w (mem_univ w))).mp hdiff0
      have hz_eq : h z = h uMax := by linarith [hall z (mem_outN.mpr hxz)]
      exact ih hzy hz_eq
  obtain ⟨ka, hka⟩ := hsc uMax a
  obtain ⟨kb, hkb⟩ := hsc uMax b
  rw [hwalk_eq hka rfl, hwalk_eq hkb rfl]

omit [DecidableEq V] in
/-- **Exact Uncapped Poisson Equation (Rank-Nullity / Fredholm Alternative):**
On ANY finite nonempty strongly connected `r`-out-regular digraph (`r ≥ 1`) with stationary
distribution `α`, for ANY zero-mean forcing `b : V → ℝ` (`∑ v, α v * b v = 0`), there exists
an exact nonnegative potential `h : V → ℝ` with `∀ v, 0 ≤ h v`, `∃ u0, h u0 = 0`, and
`h v - (∑ w ∈ outN D v, h w) / r = b v` at EVERY vertex `v ∈ V`! -/
theorem exists_exact_poisson_potential [Nonempty V] {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) (hreg : IsOutRegular D r) (hsc : IsStronglyConnected D)
    {α : V → ℝ} (hst : IsStationary D r α) {b : V → ℝ} (hb : ∑ v : V, α v * b v = 0) :
    ∃ h : V → ℝ, (∀ v, 0 ≤ h v) ∧ (∃ u0 : V, h u0 = 0) ∧
      ∀ v : V, h v - (∑ w ∈ outN D v, h w) / (r : ℝ) = b v := by
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  -- Linear operator `T : (V → ℝ) →ₗ[ℝ] (V → ℝ)`, `(T f) v = f v - (∑_{outN v} f) / r`.
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun f v => f v - (∑ w ∈ outN D v, f w) / (r : ℝ)
      map_add' := fun f g => by
        funext v; simp only [Pi.add_apply, sum_add_distrib, add_div]; ring
      map_smul' := fun c f => by
        funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum, mul_div_assoc]; ring }
  -- Linear functional `φ : (V → ℝ) →ₗ[ℝ] ℝ`, `φ g = ∑ v, α v * g v`.
  let φ : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∑ v : V, α v * g v
      map_add' := fun f g => by simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun c f => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm, ← mul_sum] }
  -- Step 1: `range T ≤ ker φ`:
  have hrange_le : LinearMap.range T ≤ LinearMap.ker φ := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ v : V, α v * (f v - (∑ w ∈ outN D v, f w) / (r : ℝ)) = 0
    have hpt : ∀ v : V, α v * (f v - (∑ w ∈ outN D v, f w) / (r : ℝ)) =
        α v * f v - (α v * ∑ w ∈ outN D v, f w) / (r : ℝ) := fun _ => by ring
    simp_rw [hpt, sum_sub_distrib, ← sum_div]
    have hswap : (∑ v : V, α v * ∑ w ∈ outN D v, f w) = ∑ w : V, f w * ∑ u ∈ inN D w, α u := by
      have h1 : (∑ v : V, α v * ∑ w ∈ outN D v, f w) =
          ∑ v : V, ∑ w : V, if D v w then α v * f w else 0 :=
        sum_congr rfl fun v _ => by
          rw [mul_sum, ← sum_filter]; refine sum_congr ?_ fun _ _ => rfl; ext w; simp [mem_outN]
      have h2 : (∑ w : V, f w * ∑ u ∈ inN D w, α u) =
          ∑ w : V, ∑ v : V, if D v w then α v * f w else 0 :=
        sum_congr rfl fun w _ => by
          rw [mul_sum, ← sum_filter]
          refine sum_congr (by ext v; simp [mem_inN]) fun v _ => by ring
      rw [h1, h2, sum_comm]
    rw [hswap]
    have hst_sum : (∑ w : V, f w * ∑ u ∈ inN D w, α u) = (r : ℝ) * ∑ w : V, α w * f w := by
      rw [mul_sum]
      refine sum_congr rfl fun w _ => by rw [hst.2.2 w]; ring
    rw [hst_sum, mul_div_cancel_left₀ _ hrp.ne', sub_self]
  -- Step 2: `ker T = span ℝ {1}`, so `finrank (ker T) = 1`:
  let ones : V → ℝ := fun _ => 1
  have hker_eq : LinearMap.ker T = Submodule.span ℝ ({ones} : Set (V → ℝ)) := by
    apply le_antisymm
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      have hh : ∀ v, f v - (∑ w ∈ outN D v, f w) / (r : ℝ) = 0 := fun v => congrFun hf v
      let v0 : V := Classical.arbitrary V
      have hconst : f = f v0 • ones := by
        funext v
        simp only [Pi.smul_apply, smul_eq_mul, ones, mul_one]
        exact constant_of_harmonic_sc hr hreg hsc hh v v0
      rw [hconst]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ones))
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      funext v
      change (1 : ℝ) - (∑ _w ∈ outN D v, (1 : ℝ)) / (r : ℝ) = 0
      rw [sum_const, nsmul_eq_mul, mul_one, hreg v, div_self hrp.ne', sub_self]
  have hones_ne : ones ≠ 0 := fun h => by
    have := congrFun h (Classical.arbitrary V)
    simp only [ones, Pi.zero_apply] at this
    norm_num at this
  have hker_dim : Module.finrank ℝ (LinearMap.ker T) = 1 := by
    rw [hker_eq, finrank_span_singleton hones_ne]
  -- Step 3: `φ` is surjective (`φ ones = ∑ α = 1 ≠ 0`), so `finrank (ker φ) = finrank (V → ℝ) - 1 = finrank (range T)`:
  have hφ_surj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨c • ones, ?_⟩
    change ∑ v : V, α v * (c * 1) = c
    simp only [mul_one]
    rw [← sum_mul, hst.2.1, one_mul]
  have hrk_T := LinearMap.finrank_range_add_finrank_ker T
  have hrk_φ := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφ_surj, finrank_top, Module.finrank_self] at hrk_φ
  have hdim_eq : Module.finrank ℝ (LinearMap.range T) = Module.finrank ℝ (LinearMap.ker φ) := by omega
  have hrange_eq : LinearMap.range T = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hrange_le hdim_eq
  -- Step 4: Since `b ∈ ker φ = range T`, extract `h0` with `T h0 = b`, and shift by `min h0`!
  have hb_mem : b ∈ LinearMap.range T := by
    rw [hrange_eq, LinearMap.mem_ker]; exact hb
  obtain ⟨h0, hh0⟩ := hb_mem
  obtain ⟨u0, _, hu0_min⟩ := exists_min_image univ h0 univ_nonempty
  let h : V → ℝ := fun v => h0 v - h0 u0
  refine ⟨h, fun v => sub_nonneg.mpr (hu0_min v (mem_univ v)), ⟨u0, sub_self _⟩, fun v => ?_⟩
  have hv := congrFun hh0 v
  dsimp only [h]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hreg v, sub_div, mul_div_cancel_left₀ _ hrp.ne']
  change h0 v - (∑ w ∈ outN D v, h0 w) / (r : ℝ) = b v at hv
  linarith

private lemma four_layer_bound_3r {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hf : IsQFree D 3) (hreg : IsOutRegular D r) (hsize : Fintype.card V ≤ 3 * r) (v : V) :
    (inN D v).card + (secondOutN D v).card + 1 ≤ 2 * r := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  have hdisj1 : Disjoint ({v} : Finset V) (outN D v) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 => by
      have hvz : D v z := mem_outN.mp hz2
      exact isQFree_irrefl (by omega) hf2 v ((mem_singleton.mp hz1) ▸ hvz)
  have hdisj2 : Disjoint (insert v (outN D v)) (inN D v) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 => by
      rcases mem_insert.mp hz1 with rfl | hzo
      · exact isQFree_irrefl (by omega) hf2 z (mem_inN.mp hz2)
      · exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hzo) (mem_inN.mp hz2)
  have hdisj3 : Disjoint (insert v (outN D v) ∪ inN D v) (secondOutN D v) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨hne, hnvz, y, hvy, hyz⟩ := mem_secondOutN.mp hz2
      rcases mem_union.mp hz1 with h1 | hzi
      · rcases mem_insert.mp h1 with rfl | hzo
        · exact hne rfl
        · exact hnvz (mem_outN.mp hzo)
      · exact isQFree_no_tri hf hvy hyz (mem_inN.mp hzi)
  have hle : ((insert v (outN D v) ∪ inN D v) ∪ secondOutN D v).card ≤ Fintype.card V := card_le_univ _
  rw [card_union_of_disjoint hdisj3, card_union_of_disjoint hdisj2,
    card_insert_of_notMem (Finset.disjoint_left.mp hdisj1 (mem_singleton_self v)), hreg v] at hle
  omega

private lemma inReg_of_c_eq_one [Nonempty V] {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) (hf : IsQFree D 3) (hreg : IsOutRegular D r) (hsc : IsStronglyConnected D)
    (hsize : Fintype.card V ≤ 3 * r) {α : V → ℝ} (hst : IsStationary D r α)
    (hc1 : (∑ v : V, α v * ((r : ℝ) - ((secondOutN D v).card : ℝ))) = 1) :
    (∀ v : V, 0 < α v) ∧ (∀ v : V, (inN D v).card = r) := by
  have hfour := four_layer_bound_3r hf hreg hsize
  have hJ := theoremJ_stationary_inDeg hr hreg hst
  have hle : ∑ v : V, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ)) ≤ (2 * (r : ℝ) - 1) := by
    calc ∑ v : V, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ))
        ≤ ∑ v : V, α v * (2 * (r : ℝ) - 1) := sum_le_sum fun v _ => by
          apply mul_le_mul_of_nonneg_left _ (hst.1 v)
          have hR : ((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ) + 1 ≤ 2 * (r : ℝ) := by
            exact_mod_cast hfour v
          linarith
      _ = (2 * (r : ℝ) - 1) := by rw [← sum_mul, hst.2.1, one_mul]
  have hsp : ∑ v : V, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ)) =
      (∑ v : V, α v * ((inN D v).card : ℝ)) + (∑ v : V, α v * ((secondOutN D v).card : ℝ)) := by
    simp only [mul_add, sum_add_distrib]
  have hc_eq : (∑ v : V, α v * ((r : ℝ) - ((secondOutN D v).card : ℝ))) =
      (r : ℝ) - ∑ v : V, α v * ((secondOutN D v).card : ℝ) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hst.2.1, one_mul]
  have hJ_eq : (∑ v : V, α v * ((inN D v).card : ℝ)) = (r : ℝ) := by linarith
  have hα_pos : ∀ v : V, 0 < α v := fun v => by
    have hex_pos : ∃ u : V, 0 < α u := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ u : V, α u ≤ 0 := sum_nonpos fun u _ => hall u
      linarith [hst.2.1]
    obtain ⟨u, hu⟩ := hex_pos
    obtain ⟨k, hwalk⟩ := hsc u v
    have hprop : ∀ {m : ℕ} {x y : V}, hasWalk D m x y → 0 < α x → 0 < α y := by
      intro m; induction m with
      | zero => intro x y h0 hx; subst h0; exact hx
      | succ m ih => intro x y ⟨z, hxz, hzy⟩ hx; exact ih hzy (stationary_support_outClosed hr hst hx hxz)
    exact hprop hwalk hu
  have hlog_nn : ∀ u : V, ∀ v ∈ outN D u,
      0 ≤ (α v - α u) - (α u * Real.log (α v) - α u * Real.log (α u)) := fun u v _ => by
    have hup := hα_pos u; have hvp := hα_pos v
    have hratio := Real.log_le_sub_one_of_pos (div_pos hvp hup)
    rw [Real.log_div hvp.ne' hup.ne'] at hratio
    have hmul := mul_le_mul_of_nonneg_left hratio hup.le
    have hmul' : α u * (α v / α u - 1) = α v - α u := by field_simp [hup.ne']
    linarith
  have hlog_sum0 : ∑ u : V, ∑ v ∈ outN D u, (α u * Real.log (α v) - α u * Real.log (α u)) = 0 := by
    simp only [sum_sub_distrib]
    have h1 : (∑ u : V, ∑ v ∈ outN D u, α u * Real.log (α v)) =
        ∑ v : V, (r : ℝ) * α v * Real.log (α v) := by
      have hp : (∑ u : V, ∑ v ∈ outN D u, α u * Real.log (α v)) =
          ∑ u : V, ∑ v : V, if D u v then α u * Real.log (α v) else 0 :=
        sum_congr rfl fun u _ => by simp [outN, sum_filter]
      rw [hp, sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, ← sum_mul]
      change (∑ u ∈ inN D v, α u) * Real.log (α v) = _
      rw [hst.2.2 v]
    have h2 : (∑ u : V, ∑ _v ∈ outN D u, α u * Real.log (α u)) =
        ∑ u : V, (r : ℝ) * α u * Real.log (α u) :=
      sum_congr rfl fun u _ => by rw [sum_const, nsmul_eq_mul, hreg u]; ring
    rw [h1, h2, sub_self]
  have hlin_sum0 : ∑ u : V, ∑ v ∈ outN D u, (α v - α u) = 0 := by
    simp only [sum_sub_distrib]
    have h1 : (∑ u : V, ∑ v ∈ outN D u, α v) = ∑ v : V, α v * ((inN D v).card : ℝ) := by
      simp only [outN, inN, sum_filter]; rw [sum_comm]
      refine sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have h2 : (∑ u : V, ∑ _v ∈ outN D u, α u) = (r : ℝ) := by
      have : ∀ u : V, (∑ _v ∈ outN D u, α u) = (r : ℝ) * α u := fun u => by rw [sum_const, nsmul_eq_mul, hreg u]
      rw [sum_congr rfl fun u _ => this u, ← mul_sum, hst.2.1, mul_one]
    rw [h1, h2, hJ_eq, sub_self]
  have htot0 : ∑ u : V, ∑ v ∈ outN D u, ((α v - α u) - (α u * Real.log (α v) - α u * Real.log (α u))) = 0 := by
    have h1 : ∀ u : V, ∑ v ∈ outN D u, ((α v - α u) - (α u * Real.log (α v) - α u * Real.log (α u))) =
        (∑ v ∈ outN D u, (α v - α u)) - ∑ v ∈ outN D u, (α u * Real.log (α v) - α u * Real.log (α u)) :=
      fun u => by rw [sum_sub_distrib]
    rw [sum_congr rfl fun u _ => h1 u, sum_sub_distrib, hlin_sum0, hlog_sum0, sub_self]
  have hall_u := (sum_eq_zero_iff_of_nonneg fun u _ => sum_nonneg fun v hv => hlog_nn u v hv).mp htot0
  have hα_arc : ∀ u v : V, D u v → α u = α v := fun u v huv => by
    have hall_v := (sum_eq_zero_iff_of_nonneg fun w hw => hlog_nn u w hw).mp (hall_u u (mem_univ u))
    have heq0 := hall_v v (mem_outN.mpr huv)
    have hup := hα_pos u; have hvp := hα_pos v
    by_contra hne
    have hdiv_ne1 : α v / α u ≠ 1 := fun h1 => hne (by have := (div_eq_one_iff_eq hup.ne').mp h1; exact this.symm)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hvp hup) hdiv_ne1
    rw [Real.log_div hvp.ne' hup.ne'] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hup
    have hmul' : α u * (α v / α u - 1) = α v - α u := by field_simp [hup.ne']
    linarith
  have hα_const : ∀ u v : V, α u = α v := fun u v => by
    obtain ⟨k, hwalk⟩ := hsc u v
    have hprop : ∀ {m : ℕ} {x y : V}, hasWalk D m x y → α x = α y := by
      intro m; induction m with
      | zero => intro x y h0; subst h0; rfl
      | succ m ih => intro x y ⟨z, hxz, hzy⟩; exact (hα_arc x z hxz).trans (ih hzy)
    exact hprop hwalk
  refine ⟨hα_pos, fun v => ?_⟩
  have hsum := hst.2.2 v
  have hrew : ∑ u ∈ inN D v, α u = ((inN D v).card : ℝ) * α v := by
    rw [sum_congr rfl fun u _ => hα_const u v, sum_const, nsmul_eq_mul]
  rw [hrew] at hsum
  have hcast_eq : ((inN D v).card : ℝ) = (r : ℝ) := mul_right_cancel₀ (hα_pos v).ne' hsum
  exact_mod_cast hcast_eq

/-- **Exact `n ≤ 3r` Poisson Minimizer Dichotomy:**
On ANY strongly connected `r`-out-regular `3`-free digraph on `n ≤ 3r` vertices (`r ≥ 1`),
with stationary `α` and `c := ∑ v, α v * (r - |N₂⁺(v)|)`:
1. `1 ≤ c`,
2. There exists an exact uncapped nonnegative Poisson potential `h : V → ℝ≥0` (`h u0 = 0`)
   satisfying `h v - (1/r) ∑_{outN v} h = (|N₂⁺(v)| - r) + c` at EVERY vertex `v ∈ V`,
3. At `u0`, `r - |N₂⁺(u0)| = c + (1/r) ∑_{outN(u0)} h ≥ 1`, AND
4. If `r - |N₂⁺(u0)| = 1` (i.e. `|N₂⁺(u0)| = r - 1`), then `c = 1`, `h ≡ 0` everywhere,
   `|N₂⁺(v)| = r - 1` at EVERY vertex `v ∈ V`, and `∑ v, α v * d⁻(v) = r`! -/
theorem poisson_minimizer_dichotomy_at_3r [Nonempty V] {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) (hf : IsQFree D 3) (hreg : IsOutRegular D r) (hsc : IsStronglyConnected D)
    (hsize : Fintype.card V ≤ 3 * r) {α : V → ℝ} (hst : IsStationary D r α) :
    let c : ℝ := ∑ v : V, α v * ((r : ℝ) - ((secondOutN D v).card : ℝ))
    (1 : ℝ) ≤ c ∧
    ∃ h : V → ℝ, ∃ u0 : V,
      (∀ v, 0 ≤ h v) ∧ h u0 = 0 ∧
      (∀ v, h v - (∑ w ∈ outN D v, h w) / (r : ℝ) = (((secondOutN D v).card : ℝ) - (r : ℝ)) + c) ∧
      ((r : ℝ) - ((secondOutN D u0).card : ℝ) = c + (∑ w ∈ outN D u0, h w) / (r : ℝ)) ∧
      ((secondOutN D u0).card = r - 1 →
        c = 1 ∧ (∀ v, (inN D v).card = r) ∧ (∀ v, h v = 0) ∧ (∀ v, (secondOutN D v).card = r - 1)) := by
  intro c
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hfour := four_layer_bound_3r hf hreg hsize
  have hc_ge1 : (1 : ℝ) ≤ c := by
    have hJ := theoremJ_stationary_inDeg hr hreg hst
    have hle : ∑ v : V, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ)) ≤ (2 * (r : ℝ) - 1) := by
      calc ∑ v : V, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ))
          ≤ ∑ v : V, α v * (2 * (r : ℝ) - 1) := sum_le_sum fun v _ => by
            apply mul_le_mul_of_nonneg_left _ (hst.1 v)
            have hR : ((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ) + 1 ≤ 2 * (r : ℝ) := by
              exact_mod_cast hfour v
            linarith
        _ = (2 * (r : ℝ) - 1) := by rw [← sum_mul, hst.2.1, one_mul]
    have hsp : ∑ v : V, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ)) =
        (∑ v : V, α v * ((inN D v).card : ℝ)) + (∑ v : V, α v * ((secondOutN D v).card : ℝ)) := by
      simp only [mul_add, sum_add_distrib]
    have hc_eq : c = (r : ℝ) - ∑ v : V, α v * ((secondOutN D v).card : ℝ) := by
      dsimp only [c]; simp only [mul_sub, sum_sub_distrib, ← sum_mul, hst.2.1, one_mul]
    linarith
  have hb_zero : ∑ v : V, α v * ((((secondOutN D v).card : ℝ) - (r : ℝ)) + c) = 0 := by
    have hpt : ∀ v : V, α v * ((((secondOutN D v).card : ℝ) - (r : ℝ)) + c) =
        -(α v * ((r : ℝ) - ((secondOutN D v).card : ℝ))) + α v * c := fun _ => by ring
    simp_rw [hpt, sum_add_distrib, sum_neg_distrib, ← sum_mul, hst.2.1, one_mul]
    dsimp only [c]; ring
  obtain ⟨h, hh0, ⟨u0, hu0⟩, hpois⟩ := exists_exact_poisson_potential hr hreg hsc hst hb_zero
  refine ⟨hc_ge1, h, u0, hh0, hu0, hpois, ?_, ?_⟩
  · have hu := hpois u0; rw [hu0] at hu; linarith
  · intro hu0_eq
    have hu := hpois u0; rw [hu0, hu0_eq] at hu
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcast] at hu
    have hsum_nn : 0 ≤ (∑ w ∈ outN D u0, h w) / (r : ℝ) :=
      div_nonneg (sum_nonneg fun w _ => hh0 w) hrp.le
    have hc1 : c = 1 := by linarith
    obtain ⟨hα_pos, hin_reg⟩ := inReg_of_c_eq_one hr hf hreg hsc hsize hst hc1
    have hN2_all : ∀ v : V, (secondOutN D v).card = r - 1 := by
      have hle_pt : ∀ v : V, (1 : ℝ) ≤ (r : ℝ) - ((secondOutN D v).card : ℝ) := fun v => by
        have h4 := hfour v; rw [hin_reg v] at h4
        have hR : ((secondOutN D v).card : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : (secondOutN D v).card + 1 ≤ r)
        linarith
      have hdiff0 : ∑ v : V, α v * (((r : ℝ) - ((secondOutN D v).card : ℝ)) - 1) = 0 := by
        have hpt : ∀ v, α v * (((r : ℝ) - ((secondOutN D v).card : ℝ)) - 1) =
            α v * ((r : ℝ) - ((secondOutN D v).card : ℝ)) - α v := fun _ => by ring
        simp_rw [hpt, sum_sub_distrib, hst.2.1]; change c - 1 = 0; linarith
      have hall := (sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (hst.1 v) (by linarith [hle_pt v])).mp hdiff0
      intro v
      have hv0 := hall v (mem_univ v)
      have hv1 : ((r : ℝ) - ((secondOutN D v).card : ℝ)) - 1 = 0 :=
        (mul_eq_zero.mp hv0).resolve_left (hα_pos v).ne'
      have hv_cast : ((secondOutN D v).card : ℝ) = ((r - 1 : ℕ) : ℝ) := by rw [hcast]; linarith
      exact_mod_cast hv_cast
    have hh_zero : ∀ v : V, h v = 0 := fun v => by
      have hharm : ∀ x : V, h x - (∑ w ∈ outN D x, h w) / (r : ℝ) = 0 := fun x => by
        rw [hpois x, hN2_all x, hcast, hc1]; ring
      rw [constant_of_harmonic_sc hr hreg hsc hharm v u0, hu0]
    exact ⟨hc1, hin_reg, hh_zero, hN2_all⟩

end ExactPoisson

/-! ## Section 2: Exact `n = 3r` Arc-Triangle Floor & `r`-Regular Four-Layer Conservation -/

section FourLayerAndArcTriangles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact `n ≤ 3r` Arc-Triangle Floor:**
In ANY `r`-out-regular `3`-free digraph on `n ≤ 3r` vertices, EVERY arc `x → y` satisfies
`d⁻(x) + d⁻(y) ≤ r + t_src(x, y) + t_mid(x, y) + t_sink(x, y)` (and on `r`-regular `n = 3r`,
every arc lies in AT LEAST `r` transitive triangles, forcing `3 T(D) ≥ n r²`!). -/
theorem ch3_arc_triangle_floor_3r {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hf : IsQFree D 3) (hreg : IsOutRegular D r) (hsize : Fintype.card V ≤ 3 * r)
    {x y : V} (hxy : D x y) :
    (inN D x).card + (inN D y).card ≤
      r + (outN D x ∩ outN D y).card + (outN D x ∩ inN D y).card + (inN D x ∩ inN D y).card := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  let Nx : Finset V := insert x (outN D x ∪ inN D x)
  let Ny : Finset V := insert y (outN D y ∪ inN D y)
  have hcardN : ∀ v : V, (insert v (outN D v ∪ inN D v)).card = 1 + r + (inN D v).card := fun v => by
    have hdj_oi : Disjoint (outN D v) (inN D v) :=
      Finset.disjoint_left.mpr fun z h1 h2 => isQFree_asymm (le_refl 2) hf2 (mem_outN.mp h1) (mem_inN.mp h2)
    have hv_not : v ∉ outN D v ∪ inN D v := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact isQFree_irrefl (by omega) hf2 v (mem_outN.mp h1)
      · exact isQFree_irrefl (by omega) hf2 v (mem_inN.mp h2)
    rw [card_insert_of_notMem hv_not, card_union_of_disjoint hdj_oi, hreg v]; omega
  -- Decompose `Nx ∩ Ny ⊆ {x, y} ∪ (outN x ∩ outN y) ∪ (outN x ∩ inN y) ∪ (inN x ∩ inN y)`!
  have hinter_sub : Nx ∩ Ny ⊆ ({x, y} : Finset V) ∪
      ((outN D x ∩ outN D y) ∪ ((outN D x ∩ inN D y) ∪ (inN D x ∩ inN D y))) := by
    intro z hz
    obtain ⟨hzx, hzy⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzx with rfl | hzx'
    · exact mem_union_left _ (mem_insert_self z _)
    rcases mem_insert.mp hzy with rfl | hzy'
    · exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self z))
    refine mem_union_right _ ?_
    rcases mem_union.mp hzx' with hxo | hxi <;> rcases mem_union.mp hzy' with hyo | hyi
    · exact mem_union_left _ (mem_inter.mpr ⟨hxo, hyo⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hxo, hyi⟩))
    · exfalso; exact isQFree_no_tri hf hxy (mem_outN.mp hyo) (mem_inN.mp hxi)
    · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hxi, hyi⟩))
  have hinter_le : (Nx ∩ Ny).card ≤
      2 + (outN D x ∩ outN D y).card + (outN D x ∩ inN D y).card + (inN D x ∩ inN D y).card := by
    have h1 := card_le_card hinter_sub
    have h2 : (({x, y} : Finset V) ∪
        ((outN D x ∩ outN D y) ∪ ((outN D x ∩ inN D y) ∪ (inN D x ∩ inN D y)))).card ≤
        ({x, y} : Finset V).card +
        ((outN D x ∩ outN D y).card + ((outN D x ∩ inN D y).card + (inN D x ∩ inN D y).card)) :=
      (card_union_le _ _).trans (Nat.add_le_add_left
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _)
    have hpair : ({x, y} : Finset V).card ≤ 2 := card_le_two
    omega
  have hu := card_union_add_card_inter Nx Ny
  have hu_le : (Nx ∪ Ny).card ≤ 3 * r := (card_le_univ _).trans hsize
  have hNx := hcardN x; have hNy := hcardN y
  dsimp only [Nx, Ny] at hu hNx hNy hinter_le hu_le
  omega

/-- **Global Transitive-Triangle Floor on `r`-Regular `n = 3r` Digraphs (`3 T(D) ≥ n r²`):**
Summing `ch3_arc_triangle_floor_3r` over all `n r` arcs proves `n r² ≤ 3 * ∑ v, e(D[outN D v])`! -/
theorem ch3_r_regular_3r_transitive_triangle_floor {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hf : IsQFree D 3) (hreg : IsOutRegular D r) (hin : ∀ v, (inN D v).card = r)
    (hsize : Fintype.card V ≤ 3 * r) :
    Fintype.card V * r * r ≤ 3 * ∑ v : V, ∑ x ∈ outN D v, (outN D x ∩ outN D v).card := by
  have hpt : ∀ x : V, ∀ y ∈ outN D x,
      r ≤ (outN D x ∩ outN D y).card + (outN D x ∩ inN D y).card + (inN D x ∩ inN D y).card := fun x y hy => by
    have h := ch3_arc_triangle_floor_3r hf hreg hsize (mem_outN.mp hy)
    rw [hin x, hin y] at h; omega
  have hsum : Fintype.card V * r * r ≤
      (∑ x : V, ∑ y ∈ outN D x, (outN D x ∩ outN D y).card) +
      (∑ x : V, ∑ y ∈ outN D x, (outN D x ∩ inN D y).card) +
      (∑ x : V, ∑ y ∈ outN D x, (inN D x ∩ inN D y).card) := by
    have hlhs : ∑ x : V, ∑ _y ∈ outN D x, r = Fintype.card V * r * r := by
      have : ∀ x : V, ∑ _y ∈ outN D x, r = r * r := fun x => by rw [sum_const, smul_eq_mul, hreg x]
      rw [sum_congr rfl fun x _ => this x, sum_const, card_univ, smul_eq_mul]; ring
    have hge := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) => sum_le_sum fun y hy => hpt x y hy
    simp only [sum_add_distrib] at hge
    omega
  -- All three sums equal `T(D) = ∑ v, ∑ x ∈ outN D v, (outN D x ∩ outN D v).card`!
  let T := ∑ v : V, ∑ x ∈ outN D v, (outN D x ∩ outN D v).card
  have hT_ind : ∀ a b c : V, (if D a b ∧ D b c ∧ D a c then (1 : ℕ) else 0) =
      if D a b then if D b c then if D a c then 1 else 0 else 0 else 0 := fun a b c => by
    split_ifs <;> tauto
  have hT_triple : T = ∑ a : V, ∑ b : V, ∑ c : V, if D a b ∧ D b c ∧ D a c then 1 else 0 := by
    dsimp only [T]
    refine sum_congr rfl fun a _ => ?_
    have h1 : (∑ b ∈ outN D a, (outN D b ∩ outN D a).card) =
        ∑ b : V, if D a b then ∑ c : V, if D b c ∧ D a c then 1 else 0 else 0 := by
      rw [← sum_filter]
      refine sum_congr (by ext b; simp [mem_outN]) fun b _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1; ext c; simp [mem_inter, mem_outN]
    rw [h1]
    refine sum_congr rfl fun b _ => ?_
    by_cases hab : D a b
    · simp only [hab, true_and, ↓reduceIte]
    · simp only [hab, false_and, ↓reduceIte, sum_const_zero]
  have h1 : (∑ x : V, ∑ y ∈ outN D x, (outN D x ∩ outN D y).card) = T := by
    rw [hT_triple]
    have hl : (∑ x : V, ∑ y ∈ outN D x, (outN D x ∩ outN D y).card) =
        ∑ x : V, ∑ y : V, ∑ z : V, if D x y ∧ D y z ∧ D x z then 1 else 0 := by
      refine sum_congr rfl fun x _ => ?_
      have hx : (∑ y ∈ outN D x, (outN D x ∩ outN D y).card) =
          ∑ y : V, if D x y then ∑ z : V, if D x z ∧ D y z then 1 else 0 else 0 := by
        rw [← sum_filter]
        refine sum_congr (by ext y; simp [mem_outN]) fun y _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext z; simp [mem_inter, mem_outN]
      rw [hx]; refine sum_congr rfl fun y _ => ?_
      by_cases hxy : D x y
      · simp only [hxy, true_and, ↓reduceIte, and_comm]
      · simp only [hxy, false_and, ↓reduceIte, sum_const_zero]
    exact hl
  have h2 : (∑ x : V, ∑ y ∈ outN D x, (outN D x ∩ inN D y).card) = T := by
    rw [hT_triple]
    have hl : (∑ x : V, ∑ y ∈ outN D x, (outN D x ∩ inN D y).card) =
        ∑ x : V, ∑ y : V, ∑ z : V, if D x z ∧ D z y ∧ D x y then 1 else 0 := by
      refine sum_congr rfl fun x _ => ?_
      have hx : (∑ y ∈ outN D x, (outN D x ∩ inN D y).card) =
          ∑ y : V, if D x y then ∑ z : V, if D x z ∧ D z y then 1 else 0 else 0 := by
        rw [← sum_filter]
        refine sum_congr (by ext y; simp [mem_outN]) fun y _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext z; simp [mem_inter, mem_outN, mem_inN]
      rw [hx]; refine sum_congr rfl fun y _ => ?_
      by_cases hxy : D x y
      · simp only [hxy, and_true, ↓reduceIte]
      · simp only [hxy, and_false, ↓reduceIte, sum_const_zero]
    rw [hl]
    refine sum_congr rfl fun x _ => by rw [sum_comm]
  have h3 : (∑ x : V, ∑ y ∈ outN D x, (inN D x ∩ inN D y).card) = T := by
    rw [hT_triple]
    have hl : (∑ x : V, ∑ y ∈ outN D x, (inN D x ∩ inN D y).card) =
        ∑ x : V, ∑ y : V, ∑ z : V, if D z x ∧ D x y ∧ D z y then 1 else 0 := by
      refine sum_congr rfl fun x _ => ?_
      have hx : (∑ y ∈ outN D x, (inN D x ∩ inN D y).card) =
          ∑ y : V, if D x y then ∑ z : V, if D z x ∧ D z y then 1 else 0 else 0 := by
        rw [← sum_filter]
        refine sum_congr (by ext y; simp [mem_outN]) fun y _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext z; simp [mem_inter, mem_inN]
      rw [hx]; refine sum_congr rfl fun y _ => ?_
      by_cases hxy : D x y
      · simp only [hxy, true_and, ↓reduceIte]
      · simp only [hxy, false_and, and_false, ↓reduceIte, sum_const_zero]
    rw [hl]
    calc ∑ x : V, ∑ y : V, ∑ z : V, (if D z x ∧ D x y ∧ D z y then 1 else 0)
        = ∑ x : V, ∑ z : V, ∑ y : V, (if D z x ∧ D x y ∧ D z y then 1 else 0) :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ z : V, ∑ x : V, ∑ y : V, (if D z x ∧ D x y ∧ D z y then 1 else 0) := sum_comm
  omega

/-- **No Complete `H → B` (`e(D[outN D v]) ≥ r + 1`) on `r`-Regular `n = 3r` Digraphs (`r ≥ 2`):**
In ANY `r`-regular `3`-free digraph on `n = 3r` vertices (`r ≥ 2`), EVERY vertex `v` satisfies
`r + 1 ≤ ∑ x ∈ outN D v, (outN D x ∩ outN D v).card`!
(5-line proof: `e_H = r ⇒ H → B` complete `⇒ B` independent `⇒ B → I` complete `⇒ e(I → H) = 0`
`⇒ e(I) = r(r - 1) > r(r - 1)/2`, impossible!) -/
theorem ch3_r_regular_3r_strict_eH_gt_r {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr2 : 2 ≤ r) (hf : IsQFree D 3) (hreg : IsOutRegular D r) (hin : ∀ v, (inN D v).card = r)
    (hsize : Fintype.card V ≤ 3 * r) (v : V) :
    r + 1 ≤ ∑ x ∈ outN D v, (outN D x ∩ outN D v).card := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  let H := outN D v
  let I := inN D v
  let B := univ \ (insert v (H ∪ I))
  have hH_card : H.card = r := hreg v
  have hI_card : I.card = r := hin v
  have hdj_HI : Disjoint H I :=
    Finset.disjoint_left.mpr fun z h1 h2 => isQFree_asymm (le_refl 2) hf2 (mem_outN.mp h1) (mem_inN.mp h2)
  have hv_notHI : v ∉ H ∪ I := fun h => by
    rcases mem_union.mp h with h1 | h2
    · exact isQFree_irrefl (by omega) hf2 v (mem_outN.mp h1)
    · exact isQFree_irrefl (by omega) hf2 v (mem_inN.mp h2)
  have hB_le : B.card ≤ r - 1 := by
    have hsub : insert v (H ∪ I) ⊆ univ := subset_univ _
    have hsd := card_sdiff_of_subset hsub
    rw [card_univ, card_insert_of_notMem hv_notHI, card_union_of_disjoint hdj_HI, hH_card, hI_card] at hsd
    dsimp only [B]; omega
  -- Every `x ∈ H` sends `0` arcs to `{v} ∪ I`, so `outN D x \ H ⊆ B`!
  have houtH_sub_B : ∀ x ∈ H, outN D x \ H ⊆ B := fun x hx y hy => by
    obtain ⟨hxy, hy_notH⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨mem_univ y, fun hm => ?_⟩
    rcases mem_insert.mp hm with rfl | hyHI
    · exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hx) (mem_outN.mp hxy)
    · rcases mem_union.mp hyHI with hyH | hyI
      · exact hy_notH hyH
      · exact isQFree_no_tri hf (mem_outN.mp hx) (mem_outN.mp hxy) (mem_inN.mp hyI)
  have hH_ns : ∀ x ∈ H, 1 ≤ (outN D x ∩ H).card := fun x hx => by
    have hsd := card_sdiff_add_card_inter (outN D x) H
    have hle := (card_le_card (houtH_sub_B x hx)).trans hB_le
    rw [hreg x] at hsd; omega
  have heH_ge_r : r ≤ ∑ x ∈ H, (outN D x ∩ H).card := by
    calc r = ∑ _x ∈ H, 1 := by rw [sum_const, smul_eq_mul, mul_one, hH_card]
      _ ≤ ∑ x ∈ H, (outN D x ∩ H).card := sum_le_sum hH_ns
  by_contra hlt
  change ¬ r + 1 ≤ ∑ x ∈ H, (outN D x ∩ H).card at hlt
  have heH_eq_r : (∑ x ∈ H, (outN D x ∩ H).card) = r := by omega
  -- Every `x ∈ H` has `d⁺_H(x) = 1`, hence `|outN x \ H| = r - 1 = |B|`, so `H → B` is COMPLETE!
  have hH_deg1 : ∀ x ∈ H, (outN D x ∩ H).card = 1 := fun x hx => by
    have hsp := add_sum_erase H (fun z => (outN D z ∩ H).card) hx
    have hge : r - 1 ≤ ∑ z ∈ H.erase x, (outN D z ∩ H).card := by
      calc r - 1 = (H.erase x).card := by rw [card_erase_of_mem hx, hH_card]
        _ = ∑ _z ∈ H.erase x, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ z ∈ H.erase x, (outN D z ∩ H).card := sum_le_sum fun z hz => hH_ns z (mem_of_mem_erase hz)
    have := hH_ns x hx; omega
  have hB_eq : B.card = r - 1 := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    have hsd := card_sdiff_add_card_inter (outN D x0) H
    have hle := card_le_card (houtH_sub_B x0 hx0)
    rw [hreg x0, hH_deg1 x0 hx0] at hsd; omega
  have hHB_comp : ∀ x ∈ H, ∀ b ∈ B, D x b := fun x hx b hb => by
    have hsd := card_sdiff_add_card_inter (outN D x) H
    rw [hreg x, hH_deg1 x hx] at hsd
    have heq : outN D x \ H = B := Finset.eq_of_subset_of_card_le (houtH_sub_B x hx) (by omega)
    exact mem_outN.mp (mem_sdiff.mp (heq.symm ▸ hb)).1
  -- Since `|H| = r` and `inN D b` has size `r`, `inN D b = H` for every `b ∈ B`, so `B → I` is COMPLETE!
  have hinB_eq_H : ∀ b ∈ B, inN D b = H := fun b hb =>
    (Finset.eq_of_subset_of_card_le (fun x hx => mem_inN.mpr (hHB_comp x hx b hb))
      (by rw [hin b, hH_card])).symm
  have hBI_comp : ∀ b ∈ B, ∀ y ∈ I, D b y := fun b hb y hy => by
    have houtB_sub_I : outN D b ⊆ I := fun z hz => by
      have hbz := mem_outN.mp hz
      by_contra hz_notI
      by_cases hzv : z = v
      · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
        exact isQFree_no_tri hf (mem_outN.mp hx0) (hHB_comp x0 hx0 b hb) (hzv ▸ hbz)
      · by_cases hzH : z ∈ H
        · exact isQFree_asymm (le_refl 2) hf2 (hHB_comp z hzH b hb) hbz
        · have hzB : z ∈ B := mem_sdiff.mpr ⟨mem_univ z, fun hm => by
            rcases mem_insert.mp hm with h1 | h2
            · exact hzv h1
            · rcases mem_union.mp h2 with hH | hI; exact hzH hH; exact hz_notI hI⟩
          have hb_in : b ∈ inN D z := mem_inN.mpr hbz
          rw [hinB_eq_H z hzB] at hb_in
          exact (mem_sdiff.mp hb).2 (mem_insert_of_mem (mem_union_left I hb_in))
    have heq : outN D b = I := Finset.eq_of_subset_of_card_le houtB_sub_I (by rw [hreg b, hI_card])
    exact mem_outN.mp (heq.symm ▸ hy)
  -- Now pick any `b0 ∈ B` (`r ≥ 2 ⇒ B.Nonempty`): every `y ∈ I` misses `H` (by `H → b0 → y`, `3`-free!)
  -- and misses `B` (by `B → I`, `2`-free!), so `outN D y \ {v} ⊆ I`, forcing `e(I) = r(r - 1)`!
  obtain ⟨b0, hb0B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hI_deg : ∀ y ∈ I, (outN D y ∩ I).card = r - 1 := fun y hy => by
    have hsub : outN D y \ {v} ⊆ outN D y ∩ I := fun z hz => by
      obtain ⟨hyz, hzv⟩ := mem_sdiff.mp hz
      refine mem_inter.mpr ⟨hyz, ?_⟩
      by_contra hz_notI
      by_cases hzH : z ∈ H
      · exact isQFree_no_tri hf (hHB_comp z hzH b0 hb0B) (hBI_comp b0 hb0B y hy) (mem_outN.mp hyz)
      · have hzB : z ∈ B := mem_sdiff.mpr ⟨mem_univ z, fun hm => by
          rcases mem_insert.mp hm with h1 | h2
          · exact hzv (mem_singleton.mpr h1)
          · rcases mem_union.mp h2 with hH | hI; exact hzH hH; exact hz_notI hI⟩
        exact isQFree_asymm (le_refl 2) hf2 (hBI_comp z hzB y hy) (mem_outN.mp hyz)
    have hv_mem : v ∈ outN D y := mem_outN.mpr (mem_inN.mp hy)
    have hsd := card_sdiff_of_subset (singleton_subset_iff.mpr hv_mem)
    rw [hreg y, card_singleton] at hsd
    have hge : r - 1 ≤ (outN D y ∩ I).card := by rw [← hsd]; exact card_le_card hsub
    have hle : (outN D y ∩ I).card ≤ r - 1 := by
      have hsub_er : outN D y ∩ I ⊆ I.erase y := fun z hz =>
        mem_erase.mpr ⟨fun h => by
          have hyz : D y z := mem_outN.mp (mem_inter.mp hz).1
          exact isQFree_irrefl (by omega) hf2 y (h ▸ hyz), (mem_inter.mp hz).2⟩
      have := card_le_card hsub_er; rw [card_erase_of_mem hy, hI_card] at this; exact this
    omega
  have heI_eq : (∑ y ∈ I, (outN D y ∩ I).card) = r * (r - 1) := by
    rw [sum_congr rfl hI_deg, sum_const, smul_eq_mul, hI_card]
  have heI_le := oriented_edges_le_choose_two hf2 I
  rw [heI_eq, hI_card] at heI_le
  -- `2 * r * (r - 1) ≤ r * (r - 1)` with `r ≥ 2`, contradiction!
  have hpos : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
  omega

end FourLayerAndArcTriangles

/-! ## Section 3: 75%-Density `3`-Free `local_tri_thin` Expansion (`|S| ≤ ((3r + 1) / 4) k⁺`) -/

section LocalTriThinThreeQuarters

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **75%-Density `3`-Free `local_tri_thin` Expansion (Inductive `CH(3)` on `S⁺(u)`):**
In any `r`-out-regular `3`-free digraph where every nonempty subset `X ⊆ outN D u` satisfies
`∃ y* ∈ X, 3 * |outN D y* ∩ X| + 1 ≤ |X|` (inductive `CH(3)` on subsets of size `≤ r`),
for EVERY arc subset `S ⊆ A` (represented by `S_out : V → Finset V` with `S_out u ⊆ outN D u`),
letting `k⁺ := |{u : (S_out u).Nonempty}|`:
`3 * |ℱ(S) \ S| + |S| ≥ k⁺ * (3r + 1)`.
In particular, whenever `4 * |S| ≤ k⁺ * (3r + 1)` (`75%` arc density, arbitrary transitive triangles!),
already `|ℱ(S) \ S| ≥ |S|` (hence `|supp(M + MA)| ≥ 2 |S|`)! -/
theorem local_tri_thin_three_quarters {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hreg : IsOutRegular D r)
    (hCH_sub : ∀ X : Finset V, X.Nonempty → X.card ≤ r → ∃ y ∈ X, 3 * (outN D y ∩ X).card + 1 ≤ X.card)
    (S_out : V → Finset V) (hS_sub : ∀ u : V, S_out u ⊆ outN D u) :
    let active := univ.filter fun u : V => (S_out u).Nonempty
    let sizeS := ∑ u : V, (S_out u).card
    let fwdNew := ∑ u ∈ active, (extOutN D (S_out u)).card
    active.card * (3 * r + 1) ≤ 3 * fwdNew + sizeS ∧
    (4 * sizeS ≤ active.card * (3 * r + 1) → sizeS ≤ fwdNew) := by
  intro active sizeS fwdNew
  have hpt : ∀ u ∈ active, 3 * r + 1 ≤ 3 * (extOutN D (S_out u)).card + (S_out u).card := fun u hu => by
    have hne : (S_out u).Nonempty := (mem_filter.mp hu).2
    have hle_r : (S_out u).card ≤ r := (card_le_card (hS_sub u)).trans (hreg u).le
    obtain ⟨y, hyS, hy_deg⟩ := hCH_sub (S_out u) hne hle_r
    have hsub_ext : outN D y \ S_out u ⊆ extOutN D (S_out u) := fun z hz =>
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨y, hyS, (mem_sdiff.mp hz).1⟩, (mem_sdiff.mp hz).2⟩
    have hsd := card_sdiff_add_card_inter (outN D y) (S_out u)
    have hcard_le := card_le_card hsub_ext
    rw [hreg y] at hsd; omega
  have hsize_eq : sizeS = ∑ u ∈ active, (S_out u).card := by
    dsimp only [sizeS]
    rw [← sum_subset (subset_univ active)]
    intro u _ hu
    have h0 : ¬ (S_out u).Nonempty := fun h => hu (mem_filter.mpr ⟨mem_univ u, h⟩)
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, card_empty]
  have hmain : active.card * (3 * r + 1) ≤ 3 * fwdNew + sizeS := by
    calc active.card * (3 * r + 1) = ∑ _u ∈ active, (3 * r + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ active, (3 * (extOutN D (S_out u)).card + (S_out u).card) := sum_le_sum hpt
      _ = 3 * fwdNew + sizeS := by rw [sum_add_distrib, ← mul_sum, hsize_eq]
  exact ⟨hmain, fun h4 => by omega⟩

end LocalTriThinThreeQuarters

/-! ## Section 4: Exact 4-Layer Identities on the Regular `n = 3r` Core -/

section Regular3RFourLayer

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of arcs from `X` to `Y` in `D`. -/
def arcCount (D : V → V → Prop) [DecidableRel D] (X Y : Finset V) : ℕ :=
  ∑ x ∈ X, (outN D x ∩ Y).card

private lemma arcCount_eq_in (D : V → V → Prop) [DecidableRel D] (X Y : Finset V) :
    arcCount D X Y = ∑ y ∈ Y, (inN D y ∩ X).card := by
  have h1 : arcCount D X Y = ∑ x ∈ X, ∑ y ∈ Y, if D x y then 1 else 0 := by
    dsimp only [arcCount]
    refine sum_congr rfl fun x _ => ?_
    symm
    rw [← sum_filter, show Y.filter (fun y => D x y) = outN D x ∩ Y by ext y; simp [mem_outN, and_comm],
      sum_const, smul_eq_mul, mul_one]
  have h2 : (∑ y ∈ Y, (inN D y ∩ X).card) = ∑ y ∈ Y, ∑ x ∈ X, if D x y then 1 else 0 := by
    refine sum_congr rfl fun y _ => ?_
    symm
    rw [← sum_filter, show X.filter (fun x => D x y) = inN D y ∩ X by ext x; simp [mem_inN, and_comm],
      sum_const, smul_eq_mul, mul_one]
  rw [h1, h2, sum_comm]

private lemma arcCount_union_right (D : V → V → Prop) [DecidableRel D] (X Y Z : Finset V)
    (hdisj : Disjoint Y Z) :
    arcCount D X (Y ∪ Z) = arcCount D X Y + arcCount D X Z := by
  dsimp only [arcCount]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [inter_union_distrib_left, card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right)]

private lemma arcCount_union_left (D : V → V → Prop) [DecidableRel D] (X Y Z : Finset V)
    (hdisj : Disjoint X Y) :
    arcCount D (X ∪ Y) Z = arcCount D X Z + arcCount D Y Z := by
  dsimp only [arcCount]
  exact sum_union hdisj

/-- **Exact 4-Layer Architecture of the Regular `n = 3r` Core:**
On ANY `r`-regular `3`-free digraph on `n ≤ 3r` vertices with `|N₂⁺(v)| = r - 1` everywhere:
1. `n = 3r` EXACTLY,
2. For every `v`, `N₂⁺(v) = B_v := V \ ({v} ∪ N⁺(v) ∪ N⁻(v))` has size `r - 1`,
3. `u ∈ N₂⁺(v) ↔ v ∈ N₂⁺(u)` (so `N₂⁺(v) = N₂⁻(v) = B_v`, every non-edge is a directed `4`-cycle diagonal!),
4. ALL six 4-layer arc-block equations hold at every vertex `v`:
   - `e(H → I) = 0`,
   - `e(H → B) + e(H) = r²`,
   - `e(B → I) + e(I) = r²`,
   - `e(I → B) + e(B) + r = e(H)`,
   - `e(B → H) + e(B) + r = e(I)`,
   - `e(I → H) + e(H) + e(I) = r² + e(B)`! -/
theorem ch3_r_regular_3r_four_layer_identities [Nonempty V] {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) (hf : IsQFree D 3) (hreg : IsOutRegular D r) (hin : ∀ v, (inN D v).card = r)
    (hsize : Fintype.card V ≤ 3 * r) (hN2 : ∀ v, (secondOutN D v).card = r - 1) :
    Fintype.card V = 3 * r ∧
    (∀ v : V, secondOutN D v = univ \ insert v (outN D v ∪ inN D v)) ∧
    (∀ u v : V, u ∈ secondOutN D v ↔ v ∈ secondOutN D u) ∧
    ∀ v : V,
      let H := outN D v
      let I := inN D v
      let B := secondOutN D v
      arcCount D H I = 0 ∧
      arcCount D H B + arcCount D H H = r * r ∧
      arcCount D B I + arcCount D I I = r * r ∧
      arcCount D I B + arcCount D B B + r = arcCount D H H ∧
      arcCount D B H + arcCount D B B + r = arcCount D I I ∧
      arcCount D I H + arcCount D H H + arcCount D I I = r * r + arcCount D B B := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  have hlayer : ∀ v : V,
      Disjoint (outN D v) (inN D v) ∧
      v ∉ outN D v ∪ inN D v ∧
      secondOutN D v = univ \ insert v (outN D v ∪ inN D v) ∧
      Fintype.card V = 3 * r := fun v => by
    have hHI : Disjoint (outN D v) (inN D v) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 =>
        isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hz1) (mem_inN.mp hz2)
    have hv_not : v ∉ outN D v ∪ inN D v := fun hm => by
      rcases mem_union.mp hm with h1 | h2
      · exact isQFree_irrefl (by omega) hf2 v (mem_outN.mp h1)
      · exact isQFree_irrefl (by omega) hf2 v (mem_inN.mp h2)
    have hsub : secondOutN D v ⊆ univ \ insert v (outN D v ∪ inN D v) := fun z hz => by
      obtain ⟨hne, hnvz, y, hvy, hyz⟩ := mem_secondOutN.mp hz
      refine mem_sdiff.mpr ⟨mem_univ z, fun hm => ?_⟩
      rcases mem_insert.mp hm with rfl | h1
      · exact hne rfl
      · rcases mem_union.mp h1 with h2 | h3
        · exact hnvz (mem_outN.mp h2)
        · exact isQFree_no_tri hf hvy hyz (mem_inN.mp h3)
    have hcard_ins : (insert v (outN D v ∪ inN D v)).card = 2 * r + 1 := by
      rw [card_insert_of_notMem hv_not, card_union_of_disjoint hHI, hreg v, hin v]; omega
    have hcard_sd : (univ \ insert v (outN D v ∪ inN D v)).card = Fintype.card V - (2 * r + 1) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard_ins]
    have hge : 2 * r + 1 ≤ Fintype.card V := by rw [← hcard_ins]; exact card_le_univ _
    have hle := card_le_card hsub
    rw [hN2 v, hcard_sd] at hle
    have hcardV : Fintype.card V = 3 * r := by omega
    have heq : secondOutN D v = univ \ insert v (outN D v ∪ inN D v) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hN2 v, hcard_sd, hcardV]; omega)
    exact ⟨hHI, hv_not, heq, hcardV⟩
  have hcardV : Fintype.card V = 3 * r := (hlayer (Classical.arbitrary V)).2.2.2
  have hB_eq : ∀ v, secondOutN D v = univ \ insert v (outN D v ∪ inN D v) := fun v => (hlayer v).2.2.1
  have hsymm : ∀ u v : V, u ∈ secondOutN D v ↔ v ∈ secondOutN D u := fun u v => by
    rw [hB_eq v, hB_eq u]
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_union, mem_outN, mem_inN]
    tauto
  refine ⟨hcardV, hB_eq, hsymm, fun v => ?_⟩
  intro H I B
  have hHI : Disjoint H I := (hlayer v).1
  have hv_not : v ∉ H ∪ I := (hlayer v).2.1
  have hB_def : B = univ \ insert v (H ∪ I) := hB_eq v
  have hvH : Disjoint ({v} : Finset V) H :=
    Finset.disjoint_singleton_left.mpr fun hm => hv_not (mem_union_left I hm)
  have hvI : Disjoint ({v} : Finset V) I :=
    Finset.disjoint_singleton_left.mpr fun hm => hv_not (mem_union_right H hm)
  have hvB : Disjoint ({v} : Finset V) B :=
    Finset.disjoint_singleton_left.mpr fun hm => by rw [hB_def] at hm; exact (mem_sdiff.mp hm).2 (mem_insert_self v _)
  have hHB : Disjoint H B :=
    Finset.disjoint_left.mpr fun x hx hb => by
      rw [hB_def] at hb; exact (mem_sdiff.mp hb).2 (mem_insert_of_mem (mem_union_left I hx))
  have hIB : Disjoint I B :=
    Finset.disjoint_left.mpr fun x hx hb => by
      rw [hB_def] at hb; exact (mem_sdiff.mp hb).2 (mem_insert_of_mem (mem_union_right H hx))
  have hpart : ({v} : Finset V) ∪ H ∪ B ∪ I = univ := by
    ext z
    simp only [mem_univ, iff_true, mem_union, mem_singleton]
    by_cases hzv : z = v
    · exact Or.inl (Or.inl (Or.inl hzv))
    · by_cases hzH : z ∈ H
      · exact Or.inl (Or.inl (Or.inr hzH))
      · by_cases hzI : z ∈ I
        · exact Or.inr hzI
        · refine Or.inl (Or.inr ?_)
          rw [hB_def]
          exact mem_sdiff.mpr ⟨mem_univ z, fun hm => by
            rcases mem_insert.mp hm with h1 | h2
            · exact hzv h1
            · rcases mem_union.mp h2 with h3 | h4; exact hzH h3; exact hzI h4⟩
  -- Out-degree and in-degree decompositions over `{v} ⊔ H ⊔ B ⊔ I = univ`:
  have hout_sum : ∀ S : Finset V,
      arcCount D S {v} + arcCount D S H + arcCount D S B + arcCount D S I = S.card * r := fun S => by
    have hdisj1 : Disjoint ({v} ∪ H) B := Finset.disjoint_union_left.mpr ⟨hvB, hHB⟩
    have hdisj2 : Disjoint ({v} ∪ H ∪ B) I :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hvI, hHI⟩, hIB.symm⟩
    rw [← arcCount_union_right D S {v} H hvH, ← arcCount_union_right D S ({v} ∪ H) B hdisj1,
      ← arcCount_union_right D S ({v} ∪ H ∪ B) I hdisj2, hpart]
    dsimp only [arcCount]
    simp only [inter_univ]
    rw [sum_congr rfl fun x _ => hreg x, sum_const, smul_eq_mul]
  have hin_sum : ∀ S : Finset V,
      arcCount D {v} S + arcCount D H S + arcCount D B S + arcCount D I S = S.card * r := fun S => by
    have hdisj1 : Disjoint ({v} ∪ H) B := Finset.disjoint_union_left.mpr ⟨hvB, hHB⟩
    have hdisj2 : Disjoint ({v} ∪ H ∪ B) I :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hvI, hHI⟩, hIB.symm⟩
    rw [← arcCount_union_left D {v} H S hvH, ← arcCount_union_left D ({v} ∪ H) B S hdisj1,
      ← arcCount_union_left D ({v} ∪ H ∪ B) I S hdisj2, hpart, arcCount_eq_in]
    simp only [inter_univ]
    rw [sum_congr rfl fun y _ => hin y, sum_const, smul_eq_mul]
  -- Singleton block counts and `e(H → I) = 0`:
  have heHI : arcCount D H I = 0 := by
    dsimp only [arcCount]
    refine sum_eq_zero fun x hx => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
    exact isQFree_no_tri hf (mem_outN.mp hx) (mem_outN.mp (mem_inter.mp hy).1) (mem_inN.mp (mem_inter.mp hy).2)
  have heHv : arcCount D H {v} = 0 := by
    dsimp only [arcCount]
    refine sum_eq_zero fun x hx => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
    have hyx : D x y := mem_outN.mp (mem_inter.mp hy).1
    have hyv : y = v := mem_singleton.mp (mem_inter.mp hy).2
    exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hx) (hyv ▸ hyx)
  have heBv : arcCount D B {v} = 0 := by
    dsimp only [arcCount]
    refine sum_eq_zero fun x hx => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
    have hyx : D x y := mem_outN.mp (mem_inter.mp hy).1
    have hyv : y = v := mem_singleton.mp (mem_inter.mp hy).2
    rw [hB_def] at hx
    exact (mem_sdiff.mp hx).2 (mem_insert_of_mem (mem_union_right H (mem_inN.mpr (hyv ▸ hyx))))
  have heIv : arcCount D I {v} = r := by
    dsimp only [arcCount]
    have h1 : ∀ y ∈ I, (outN D y ∩ {v}).card = 1 := fun y hy => by
      have heq : outN D y ∩ {v} = {v} := by
        ext z; simp only [mem_inter, mem_outN, mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ mem_inN.mp hy, h⟩⟩
      rw [heq, card_singleton]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one, hin v]
  have hevI : arcCount D {v} I = 0 := by
    dsimp only [arcCount]
    rw [sum_singleton]
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
      isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hy).1) (mem_inN.mp (mem_inter.mp hy).2))
  have hevB : arcCount D {v} B = 0 := by
    dsimp only [arcCount]
    rw [sum_singleton]
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by
      have hyB := (mem_inter.mp hy).2
      rw [hB_def] at hyB
      exact (mem_sdiff.mp hyB).2 (mem_insert_of_mem (mem_union_left I (mem_inter.mp hy).1)))
  have h1 := hout_sum H; rw [hreg v, heHv, heHI] at h1
  have h2 := hin_sum I; rw [hin v, hevI, heHI] at h2
  have h3 := hin_sum B; rw [hN2 v, hevB] at h3
  have h4 := hout_sum B; rw [hN2 v, heBv] at h4
  have h5 := hout_sum I; rw [hin v, heIv] at h5
  have hr_sub : (r - 1) * r + r = r * r := by
    have : (r - 1 + 1) * r = r * r := by rw [Nat.sub_add_cancel hr]
    linarith
  exact ⟨heHI, by omega, by omega, by omega, by omega, by omega⟩

end Regular3RFourLayer

/-! ## Section 5: Minimal Sink SCC & Master Two-Subgoal Reduction of Full Literal `CH(3)` -/

section MasterQ3Reduction

private lemma hasWalk_trans {V : Type*} {D : V → V → Prop} :
    ∀ {k₁ k₂ : ℕ} {a b c : V}, hasWalk D k₁ a b → hasWalk D k₂ b c → hasWalk D (k₁ + k₂) a c
  | 0, _, _, _, _, rfl, h2 => by simpa using h2
  | k₁ + 1, k₂, a, b, c, ⟨z, haz, hzb⟩, h2 => by
      rw [Nat.succ_add]
      exact ⟨z, haz, hasWalk_trans hzb h2⟩

/-- **Minimal Sink Strongly Connected Component:**
Every finite nonempty digraph `(V, D)` contains a nonempty, out-closed, strongly connected subset `S ⊆ V`. -/
theorem exists_minimal_sink_scc {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] :
    ∃ S : Finset V, S.Nonempty ∧
      (∀ u ∈ S, ∀ w : V, D u w → w ∈ S) ∧
      IsStronglyConnected (fun x y : S => D x.1 y.1) := by
  classical
  let reach : V → Finset V := fun v => univ.filter fun w => ∃ k : ℕ, hasWalk D k v w
  have hv_mem : ∀ v : V, v ∈ reach v := fun v => mem_filter.mpr ⟨mem_univ v, 0, rfl⟩
  have hreach_sub : ∀ u v : V, v ∈ reach u → reach v ⊆ reach u := fun u v hvu w hw => by
    obtain ⟨k₁, h1⟩ := (mem_filter.mp hvu).2
    obtain ⟨k₂, h2⟩ := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ w, k₁ + k₂, hasWalk_trans h1 h2⟩
  obtain ⟨v0, _, hv0_min⟩ := exists_min_image univ (fun v => (reach v).card) univ_nonempty
  refine ⟨reach v0, ⟨v0, hv_mem v0⟩, ?_, ?_⟩
  · intro u hu w huw
    obtain ⟨k, hk⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ w, k + 1, hasWalk_trans hk ⟨w, huw, rfl⟩⟩
  · have hout : ∀ u ∈ reach v0, ∀ w : V, D u w → w ∈ reach v0 := fun u hu w huw => by
      obtain ⟨k, hk⟩ := (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨mem_univ w, k + 1, hasWalk_trans hk ⟨w, huw, rfl⟩⟩
    have hlift : ∀ {k : ℕ} (a b : reach v0), hasWalk D k a.1 b.1 →
        hasWalk (fun x y : reach v0 => D x.1 y.1) k a b := by
      intro k
      induction k with
      | zero => intro a b h; exact Subtype.ext h
      | succ k ih =>
        intro a b ⟨z, haz, hzb⟩
        have hz : z ∈ reach v0 := hout a.1 a.2 z haz
        exact ⟨⟨z, hz⟩, haz, ih ⟨z, hz⟩ b hzb⟩
    intro a b
    have hsub := hreach_sub v0 a.1 a.2
    have heq : reach a.1 = reach v0 :=
      Finset.eq_of_subset_of_card_le hsub (hv0_min a.1 (mem_univ a.1))
    have hb_in : b.1 ∈ reach a.1 := by rw [heq]; exact b.2
    obtain ⟨k, hk⟩ := (mem_filter.mp hb_in).2
    exact ⟨k, hlift a b hk⟩

private lemma edgesFrom_to_hasWalk {m : ℕ} {G : CH.Digraph} :
    ∀ (l : List ℕ) (a : ℕ) (ha : a < m),
      (∀ v ∈ l, v < m) → CH.EdgesFrom G a l →
      ∃ hb : l.getLastD a < m, hasWalk (chAdj G m) l.length ⟨a, ha⟩ ⟨l.getLastD a, hb⟩
  | [], a, ha, _, _ => ⟨ha, rfl⟩
  | b :: rest, a, ha, hbnd, ⟨hab, hrest⟩ => by
      have hb : b < m := hbnd b (List.Mem.head rest)
      obtain ⟨hlast, hw⟩ := edgesFrom_to_hasWalk rest b hb (fun v hv => hbnd v (List.mem_cons_of_mem b hv)) hrest
      refine ⟨by rw [List.getLastD_cons]; exact hlast, ?_⟩
      have hfin : (⟨(b :: rest).getLastD a, by rw [List.getLastD_cons]; exact hlast⟩ : Fin m) =
          ⟨rest.getLastD b, hlast⟩ := Fin.ext (List.getLastD_cons (a := a))
      rw [List.length_cons, hfin]
      exact ⟨⟨b, hb⟩, hab, hw⟩

private lemma hasDirectedCycleAtMost_to_not_isQFree {m q : ℕ} {G : CH.Digraph}
    (hcyc : CH.HasDirectedCycleAtMost G m q) : ¬ IsQFree (chAdj G m) q := by
  intro hf
  obtain ⟨verts, hcy, hlen⟩ := hcyc
  cases verts with
  | nil => exact hcy
  | cons first rest =>
      rcases hcy with ⟨hne, _, hbnd, hedges, hclose⟩
      have hfirst : first < m := hbnd first (List.Mem.head rest)
      obtain ⟨hlast, hw⟩ := edgesFrom_to_hasWalk rest first hfirst
        (fun v hv => hbnd v (List.mem_cons_of_mem first hv)) hedges
      have hcw : hasWalk (chAdj G m) (rest.length + 1) ⟨first, hfirst⟩ ⟨first, hfirst⟩ :=
        hasWalk_trans hw ⟨⟨first, hfirst⟩, hclose, rfl⟩
      have hpos : 1 ≤ rest.length + 1 := by omega
      have hle : rest.length + 1 ≤ q := by simpa [List.length_cons] using hlen
      exact hf (rest.length + 1) hpos hle ⟨first, hfirst⟩ hcw

/-- **Master Two-Subgoal Reduction of Full Literal `CH(3)` (`n ≤ 3r`, ALL `r ≥ 1`):**
Full literal Caccetta–Häggkvist at `q = 3` (`∀ n r G, 0 < n → 0 < r → n ≤ 3r → ...`) reduces
with zero loss of hypotheses (preserving `n ≤ 3r`, strong connectivity, AND full proper-subset
inductive `CH(3)`) to ruling out ONLY TWO exact regimes:
1. **Regular `n = 3r` Core:** `|V| = 3r`, `D` is `r`-regular, `3`-free, strongly connected,
   `|N₂⁺(v)| = r - 1` at EVERY `v`, with inductive `CH(3)` on every nonempty proper subset `X ⊂ V`.
2. **Non-Regular Poisson Core:** `|V| ≤ 3r`, `D` is `r`-out-regular, `3`-free, strongly connected,
   with inductive `CH(3)` on every nonempty proper subset `X ⊂ V`, stationary `α`, and exact
   uncapped Poisson potential `h ≥ 0` (`h u0 = 0`) satisfying
   `h v - (∑_{outN v} h)/r = (|N₂⁺(v)| - r) + c` everywhere and `|N₂⁺(u0)| + 2 ≤ r`! -/
theorem literal_CH3_of_regular_and_poisson_3r
    (hRegCore : ∀ (r : ℕ), 0 < r →
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop) [DecidableRel D],
        Fintype.card V = 3 * r →
        IsQFree D 3 →
        IsOutRegular D r →
        (∀ v, (inN D v).card = r) →
        IsStronglyConnected D →
        (∀ v, (secondOutN D v).card = r - 1) →
        (∀ X : Finset V, X.Nonempty → X.card < Fintype.card V →
          ∃ y ∈ X, 3 * (outN D y ∩ X).card + 1 ≤ X.card) →
        False)
    (hPoisCore : ∀ (r : ℕ), 0 < r →
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop) [DecidableRel D],
        Fintype.card V ≤ 3 * r →
        IsQFree D 3 →
        IsOutRegular D r →
        IsStronglyConnected D →
        (∀ X : Finset V, X.Nonempty → X.card < Fintype.card V →
          ∃ y ∈ X, 3 * (outN D y ∩ X).card + 1 ≤ X.card) →
        ∀ (α : V → ℝ), IsStationary D r α →
        ∀ (h : V → ℝ) (u0 : V),
          (∀ v, 0 ≤ h v) → h u0 = 0 →
          (∀ v, h v - (∑ w ∈ outN D v, h w) / (r : ℝ) =
            (((secondOutN D v).card : ℝ) - (r : ℝ)) +
              ∑ x : V, α x * ((r : ℝ) - ((secondOutN D x).card : ℝ))) →
          (secondOutN D u0).card + 2 ≤ r →
        False) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r G hn hr hsize hloop hdeg
    by_cases h2 : n ≤ 2 * r
    · exact ch_q_le_two hn hr hloop hdeg h2
    have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
    have : NeZero n := ⟨hn.ne'⟩
    by_contra hbad
    have hfree : IsQFree (chAdj G n) 3 :=
      fun k hk h => ch_noCycle_to_isQFree hloop hbad k hk (h.trans hq)
    obtain ⟨D', _, hfree', hreg'⟩ :=
      exists_outReg_sub_q3 (chAdj G n) hfree (ch_minOutdeg_to_finset_card hdeg)
    obtain ⟨S, hSne, hSout, hSsc⟩ := exists_minimal_sink_scc D'
    let DS : S → S → Prop := fun x y => D' x.1 y.1
    have : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
    have hcardS_le_n : Fintype.card S ≤ n := by
      rw [Fintype.card_coe]; exact (card_le_univ S).trans (by simp)
    have hcardS_le : Fintype.card S ≤ 3 * r := hcardS_le_n.trans hsize
    have hfreeS : IsQFree DS 3 := by
      intro k hk1 hk3 u hw
      have hlift : ∀ {k : ℕ} {a b : S}, hasWalk DS k a b → hasWalk D' k a.1 b.1 := by
        intro k; induction k with
        | zero => intro a b h; exact congrArg Subtype.val h
        | succ k ihk => intro a b ⟨z, haz, hzb⟩; exact ⟨z.1, haz, ihk hzb⟩
      exact hfree' k hk1 hk3 u.1 (hlift hw)
    have hregS : IsOutRegular DS r := fun u => by
      have himg : (outN DS u).image Subtype.val = outN D' u.1 := by
        ext w
        simp only [mem_image, mem_outN, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, huw⟩ => huw, fun huw => ⟨hSout u.1 u.2 w huw, huw⟩⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, hreg' u.1]
    -- Proper-subset inductive `CH(3)` on `DS`:
    have hCH_sub : ∀ X : Finset S, X.Nonempty → X.card < Fintype.card S →
        ∃ y ∈ X, 3 * (outN DS y ∩ X).card + 1 ≤ X.card := by
      intro X hXne hXlt
      by_contra hall
      push Not at hall
      let m := X.card
      have hm_pos : 0 < m := Finset.card_pos.mpr hXne
      have hm_lt : m < n := lt_of_lt_of_le hXlt hcardS_le_n
      let r' := (m + 2) / 3
      have hr'_pos : 0 < r' := by omega
      have hm_le_3r' : m ≤ 3 * r' := by omega
      have hceil_le : CH.ceilDiv m r' ≤ 3 := by
        dsimp [CH.ceilDiv]; exact (Nat.div_le_iff_le_mul_add_pred hr'_pos).mpr (by omega)
      let e : X ≃ Fin m := X.equivFin
      let GX : CH.Digraph := fun i j =>
        if hi : i < m then
          if hj : j < m then
            decide (DS (e.symm ⟨i, hi⟩).1 (e.symm ⟨j, hj⟩).1)
          else false
        else false
      have hGX_loop : CH.Loopless GX m := fun i hi => by
        dsimp only [GX]
        simp only [hi, ↓reduceDIte, decide_eq_false_iff_not]
        exact isQFree_irrefl (by omega : 1 ≤ 3) hfreeS _
      have hGX_deg : CH.MinOutdegreeAtLeast GX m r' := fun i hi => by
        let u : X := e.symm ⟨i, hi⟩
        have hdeg_u : r' ≤ (outN DS u.1 ∩ X).card := by
          have := hall u.1 u.2; omega
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdeg_u
        let L : List ℕ := T.toList.map fun v =>
          if hv : v ∈ X then (e ⟨v, hv⟩).val else 0
        refine ⟨L, by simp [L, hTcard], ?_, ?_⟩
        · refine List.Nodup.map_on ?_ (Finset.nodup_toList T)
          intro x hx y hy hxy
          have hxX : x ∈ X := (mem_inter.mp (hTsub (Finset.mem_toList.mp hx))).2
          have hyX : y ∈ X := (mem_inter.mp (hTsub (Finset.mem_toList.mp hy))).2
          simp only [hxX, hyX, ↓reduceDIte] at hxy
          have := e.injective (Fin.ext hxy)
          exact congrArg Subtype.val this
        · intro w hw
          obtain ⟨v, hvL, rfl⟩ := List.mem_map.mp hw
          have hvT : v ∈ T := Finset.mem_toList.mp hvL
          have hv_inter := hTsub hvT
          have hvX : v ∈ X := (mem_inter.mp hv_inter).2
          have huv : DS u.1 v := mem_outN.mp (mem_inter.mp hv_inter).1
          simp only [hvX, ↓reduceDIte]
          refine ⟨(e ⟨v, hvX⟩).isLt, ?_⟩
          dsimp only [GX]
          simp only [hi, (e ⟨v, hvX⟩).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, decide_eq_true_eq]
          exact huv
      have hcyc_m : CH.HasDirectedCycleAtMost GX m (CH.ceilDiv m r') :=
        ih m hm_lt r' GX hm_pos hr'_pos hm_le_3r' hGX_loop hGX_deg
      have hcyc_3 : CH.HasDirectedCycleAtMost GX m 3 := by
        obtain ⟨vs, hvcy, hvlen⟩ := hcyc_m
        exact ⟨vs, hvcy, hvlen.trans hceil_le⟩
      have hnotfree := hasDirectedCycleAtMost_to_not_isQFree hcyc_3
      apply hnotfree
      intro k hk1 hk3 a hw
      have hmap : ∀ {k : ℕ} {x y : Fin m}, hasWalk (chAdj GX m) k x y →
          hasWalk DS k (e.symm x).1 (e.symm y).1 := by
        intro k; induction k with
        | zero => intro x y h; exact congrArg (fun t => (e.symm t).1) h
        | succ k ihk =>
          intro x y ⟨z, hxz, hzy⟩
          have hxz' : DS (e.symm x).1 (e.symm z).1 := by
            dsimp only [chAdj, GX] at hxz
            simp only [x.isLt, z.isLt, ↓reduceDIte, Fin.eta, decide_eq_true_eq] at hxz
            exact hxz
          exact ⟨(e.symm z).1, hxz', ihk hzy⟩
      exact hfreeS k hk1 hk3 (e.symm a).1 (hmap hw)
    -- Apply exact uncapped `n ≤ 3r` Poisson minimizer dichotomy on `DS`!
    obtain ⟨α, hst⟩ := exists_stationary_of_outReg hregS
    obtain ⟨hc_ge1, h, u0, hh0, hu0, hpois, hu0_eq, hreg_case⟩ :=
      poisson_minimizer_dichotomy_at_3r hr hfreeS hregS hSsc hcardS_le hst
    have hu0_le : (secondOutN DS u0).card ≤ r - 1 := by
      have hsum_nn : 0 ≤ (∑ w ∈ outN DS u0, h w) / (r : ℝ) :=
        div_nonneg (sum_nonneg fun w _ => hh0 w) (Nat.cast_nonneg r)
      have hR : ((secondOutN DS u0).card : ℝ) ≤ (r : ℝ) - 1 := by linarith
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
      rw [← hcast] at hR
      exact_mod_cast hR
    by_cases hcase : (secondOutN DS u0).card = r - 1
    · obtain ⟨_, hinS, _, hN2S⟩ := hreg_case hcase
      have hcard3r := (ch3_r_regular_3r_four_layer_identities hr hfreeS hregS hinS hcardS_le hN2S).1
      exact hRegCore r hr S DS hcard3r hfreeS hregS hinS hSsc hN2S hCH_sub
    · exact hPoisCore r hr S DS hcardS_le hfreeS hregS hSsc hCH_sub α hst h u0 hh0 hu0 hpois (by omega)

/-- **Unconditional All-`r` Closure of `δ⁺ ≥ r, δ⁻ ≥ r` (Regular / Behzad–Chartrand–Wall Girth-4 `CH(3)`):**
By `OAI.SeymourSecondNeighborhood.exists_goodVertex`, EVERY finite nonempty oriented digraph has
a vertex `v` with `|N₂⁺(v)| ≥ |N⁺(v)|`. On any `3`-free digraph on `n ≤ 3r` vertices with
`∀ v, r ≤ |N⁺(v)|`, that vertex forces `d⁻(v) ≤ r - 1 < r`! In particular, NO `3`-free digraph on
`n ≤ 3r` vertices can satisfy `δ⁺ ≥ r` and `δ⁻ ≥ r` (killing ALL `r`-regular `n = 3r` cores!). -/
theorem ch3_of_minInDeg_ge_r_3r {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hf : IsQFree D 3) (hdeg_out : ∀ v : V, r ≤ (outN D v).card)
    (hsize : Fintype.card V ≤ 3 * r) :
    ∃ v : V, r ≤ (secondOutN D v).card ∧ (inN D v).card < r := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  have hori : OAI.SeymourSecondNeighborhood.IsOriented D :=
    ⟨fun v hv => isQFree_irrefl (by omega) hf2 v hv,
     fun {_ _} huv hvu => isQFree_asymm (le_refl 2) hf2 huv hvu⟩
  obtain ⟨v, hv⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex D hori
  have h1 : OAI.SeymourSecondNeighborhood.firstNeighbors D v = outN D v := by
    ext x; simp [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, mem_outN]
  have h2 : OAI.SeymourSecondNeighborhood.secondNeighbors D v = secondOutN D v := by
    ext x; simp [OAI.SeymourSecondNeighborhood.mem_secondNeighbors, mem_secondOutN]
  dsimp only [OAI.SeymourSecondNeighborhood.GoodVertex] at hv
  rw [h1, h2] at hv
  have hN2_ge : r ≤ (secondOutN D v).card := (hdeg_out v).trans hv
  have hdisj1 : Disjoint ({v} : Finset V) (outN D v) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 => by
      have hvz : D v z := mem_outN.mp hz2
      exact isQFree_irrefl (by omega) hf2 v ((mem_singleton.mp hz1) ▸ hvz)
  have hdisj2 : Disjoint (insert v (outN D v)) (inN D v) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 => by
      rcases mem_insert.mp hz1 with rfl | hzo
      · exact isQFree_irrefl (by omega) hf2 z (mem_inN.mp hz2)
      · exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hzo) (mem_inN.mp hz2)
  have hdisj3 : Disjoint (insert v (outN D v) ∪ inN D v) (secondOutN D v) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨hne, hnvz, y, hvy, hyz⟩ := mem_secondOutN.mp hz2
      rcases mem_union.mp hz1 with h1 | hzi
      · rcases mem_insert.mp h1 with rfl | hzo
        · exact hne rfl
        · exact hnvz (mem_outN.mp hzo)
      · exact isQFree_no_tri hf hvy hyz (mem_inN.mp hzi)
  have hle : ((insert v (outN D v) ∪ inN D v) ∪ secondOutN D v).card ≤ Fintype.card V := card_le_univ _
  rw [card_union_of_disjoint hdisj3, card_union_of_disjoint hdisj2,
    card_insert_of_notMem (Finset.disjoint_left.mp hdisj1 (mem_singleton_self v))] at hle
  have hvo := hdeg_out v
  exact ⟨v, hN2_ge, by omega⟩

/-- **Strict Non-Regularity & `c > 1` on EVERY `n ≤ 3r` Poisson Core:**
Combining `poisson_minimizer_dichotomy_at_3r` with `ch3_of_minInDeg_ge_r_3r` eliminates `c = 1`
and `|N₂⁺(u0)| = r - 1` unconditionally: EVERY strongly connected `r`-out-regular `3`-free digraph
on `n ≤ 3r` vertices has `1 < c` STRICTLY, `|N₂⁺(u0)| + 2 ≤ r`, and a Seymour witness `v_snc`
with `|N₂⁺(v_snc)| ≥ r`, `d⁻(v_snc) < r`, and `h(v_snc) ≥ c > 1`! -/
theorem poisson_strict_nonregular_at_3r {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) (hf : IsQFree D 3) (hreg : IsOutRegular D r) (hsc : IsStronglyConnected D)
    (hsize : Fintype.card V ≤ 3 * r) {α : V → ℝ} (hst : IsStationary D r α) :
    let c : ℝ := ∑ v : V, α v * ((r : ℝ) - ((secondOutN D v).card : ℝ))
    (1 : ℝ) < c ∧
    ∃ h : V → ℝ, ∃ u0 v_snc : V,
      (∀ v, 0 ≤ h v) ∧ h u0 = 0 ∧
      (∀ v, h v - (∑ w ∈ outN D v, h w) / (r : ℝ) = (((secondOutN D v).card : ℝ) - (r : ℝ)) + c) ∧
      (secondOutN D u0).card + 2 ≤ r ∧
      r ≤ (secondOutN D v_snc).card ∧ (inN D v_snc).card < r ∧ c ≤ h v_snc := by
  intro c
  obtain ⟨hc_ge1, h, u0, hh0, hu0, hpois, hu0_eq, _⟩ :=
    poisson_minimizer_dichotomy_at_3r hr hf hreg hsc hsize hst
  obtain ⟨v_snc, hv_N2, hv_in⟩ := ch3_of_minInDeg_ge_r_3r hf (fun v => (hreg v).ge) hsize
  have hc_gt1 : (1 : ℝ) < c := by
    by_contra hle1
    have hc1 : c = 1 := le_antisymm (not_lt.mp hle1) hc_ge1
    have hin_all := (inReg_of_c_eq_one hr hf hreg hsc hsize hst hc1).2 v_snc
    omega
  have hu0_gap : (secondOutN D u0).card + 2 ≤ r := by
    have hsum_nn : 0 ≤ (∑ w ∈ outN D u0, h w) / (r : ℝ) :=
      div_nonneg (sum_nonneg fun w _ => hh0 w) (Nat.cast_nonneg r)
    have hlt : ((secondOutN D u0).card : ℝ) + 1 < (r : ℝ) := by linarith
    have hltN : (secondOutN D u0).card + 1 < r := by exact_mod_cast hlt
    omega
  have hv_h : c ≤ h v_snc := by
    have hp := hpois v_snc
    have hsum_nn : 0 ≤ (∑ w ∈ outN D v_snc, h w) / (r : ℝ) :=
      div_nonneg (sum_nonneg fun w _ => hh0 w) (Nat.cast_nonneg r)
    have hN2R : (r : ℝ) ≤ ((secondOutN D v_snc).card : ℝ) := by exact_mod_cast hv_N2
    linarith
  exact ⟨hc_gt1, h, u0, v_snc, hh0, hu0, hpois, hu0_gap, hv_N2, hv_in, hv_h⟩

/-- **Single-Subgoal Master Reduction of Full Literal `CH(3)` (`n ≤ 3r`, ALL `r ≥ 1`):**
Eliminates the entire regular `n = 3r` core unconditionally via `OAI.SeymourSecondNeighborhood`!
Full literal Caccetta–Häggkvist at `q = 3` reduces to ruling out ONE SINGLE non-regular regime:
a strongly connected `r`-out-regular `3`-free digraph on `n ≤ 3r` vertices with full proper-subset
inductive `CH(3)`, stationary `α`, strict drift `c > 1`, exact uncapped Poisson potential `h ≥ 0`
(`h u0 = 0`, `|N₂⁺(u0)| + 2 ≤ r`), and an explicit Seymour witness `v_snc` (`|N₂⁺(v_snc)| ≥ r`,
`d⁻(v_snc) < r`, `h(v_snc) ≥ c > 1`)! -/
theorem literal_CH3_of_poisson_core_3r
    (hPoisCore : ∀ (r : ℕ), 0 < r →
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop) [DecidableRel D],
        Fintype.card V ≤ 3 * r →
        IsQFree D 3 →
        IsOutRegular D r →
        IsStronglyConnected D →
        (∀ X : Finset V, X.Nonempty → X.card < Fintype.card V →
          ∃ y ∈ X, 3 * (outN D y ∩ X).card + 1 ≤ X.card) →
        ∀ (α : V → ℝ), IsStationary D r α →
        let c : ℝ := ∑ x : V, α x * ((r : ℝ) - ((secondOutN D x).card : ℝ))
        (1 : ℝ) < c →
        ∀ (h : V → ℝ) (u0 v_snc : V),
          (∀ v, 0 ≤ h v) → h u0 = 0 →
          (∀ v, h v - (∑ w ∈ outN D v, h w) / (r : ℝ) =
            (((secondOutN D v).card : ℝ) - (r : ℝ)) + c) →
          (secondOutN D u0).card + 2 ≤ r →
          r ≤ (secondOutN D v_snc).card → (inN D v_snc).card < r → c ≤ h v_snc →
        False) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_regular_and_poisson_3r ?_ ?_
  · intro r _ V _ _ _ D _ hcard3r hf hreg hin _ _ _
    obtain ⟨v, _, hv_in⟩ := ch3_of_minInDeg_ge_r_3r hf (fun w => (hreg w).ge) hcard3r.le
    have := hin v; omega
  · intro r hr V _ _ _ D _ hsize hf hreg hsc hCH α hst _ _ _ _ _ _
    obtain ⟨hc_gt1, h', u0', v_snc, hh0', hu0', hpois', hu0_gap, hv_N2, hv_in, hv_h⟩ :=
      poisson_strict_nonregular_at_3r hr hf hreg hsc hsize hst
    exact hPoisCore r hr V D hsize hf hreg hsc hCH α hst hc_gt1 h' u0' v_snc hh0' hu0' hpois' hu0_gap hv_N2 hv_in hv_h

end MasterQ3Reduction

end

/-! ## Section 6: Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.Q3ClosureCore.exists_exact_poisson_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_exact_poisson_potential

/--
info: 'LeanCH.DirectCapstone.Q3ClosureCore.poisson_minimizer_dichotomy_at_3r' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms poisson_minimizer_dichotomy_at_3r

/--
info: 'LeanCH.DirectCapstone.Q3ClosureCore.ch3_arc_triangle_floor_3r' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ch3_arc_triangle_floor_3r

/--
info: 'LeanCH.DirectCapstone.Q3ClosureCore.ch3_r_regular_3r_transitive_triangle_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ch3_r_regular_3r_transitive_triangle_floor

/--
info: 'LeanCH.DirectCapstone.Q3ClosureCore.ch3_r_regular_3r_strict_eH_gt_r' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ch3_r_regular_3r_strict_eH_gt_r

/--
info: 'LeanCH.DirectCapstone.Q3ClosureCore.local_tri_thin_three_quarters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms local_tri_thin_three_quarters

/--
info: 'LeanCH.DirectCapstone.Q3ClosureCore.ch3_r_regular_3r_four_layer_identities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ch3_r_regular_3r_four_layer_identities

/--
info: 'LeanCH.DirectCapstone.Q3ClosureCore.exists_minimal_sink_scc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_minimal_sink_scc

/--
info: 'LeanCH.DirectCapstone.Q3ClosureCore.literal_CH3_of_regular_and_poisson_3r' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_regular_and_poisson_3r

/--
info: 'LeanCH.DirectCapstone.Q3ClosureCore.ch3_of_minInDeg_ge_r_3r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ch3_of_minInDeg_ge_r_3r

/--
info: 'LeanCH.DirectCapstone.Q3ClosureCore.poisson_strict_nonregular_at_3r' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms poisson_strict_nonregular_at_3r

/--
info: 'LeanCH.DirectCapstone.Q3ClosureCore.literal_CH3_of_poisson_core_3r' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_poisson_core_3r

end LeanCH.DirectCapstone.Q3ClosureCore
