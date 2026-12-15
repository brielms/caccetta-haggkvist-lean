import checkpoints.direct_capstone.DirectCH.Primitives
import LeanCH.BR.BRFiniteDual

/-! # Focused Residual-Flow & Eulerian Capstone for Literal `CH(3)`

Clean, self-contained capstone for the locked stationary-walk residual-flow route to
literal `CH(3)` (`CaccettaHaggkvistFixedQ 3`), formalizing every proved reduction on
the path and exposing the single exact open goal:

* **Stationary existence (`exists_stationary_of_outReg`):** Pure Farkas/minimax
  existence of a stationary distribution `α ∈ Δ(V)` (`∑_{u ∈ I_v} α u = r * α v`)
  on every nonempty `r`-out-regular digraph, with out-closed positive support.
* **Theorem J (`theoremJ_stationary_inDeg`):** Exact stationary Jensen inequality
  `r ≤ ∑ v, α v * d⁻(v)` on every `r`-out-regular digraph.
* **1-line `CH(3)` bridge (`literal_CH3_of_targetC`):** `TargetC`
  (`2r ≤ ∑ v, α v * (d⁻(v) + |N₂⁺(v)|)`) on 3-free `r`-out-regular digraphs implies
  literal `CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r)`.
* **Lossless canonical half-flow `f_BWD` (`resBwdTri_surplus_identity`,
  `literal_CH3_of_resBwdTri`):** Subtracting `f_BWD` (`s₀ = α(I_u ∩ I_v)/r` on self
  and `b₀ = α_x/r` on backward `N₂`) reduces full literal `CH(3)` losslessly to
  feasibility of the weighted-Eulerian residual flow `ResBwdTriFeasible`.
* **Theorem BWD (`theoremBWD_column_hall`):** Unconditional 5-line column Hall bound
  proving half of the `bwd_tri_only` Hall inequality for all `r ≥ 1`.
* **Eulerian Step-1 Core (`eulerian_targetA_of_eulerianQ`,
  `thomasse_kral_of_eulerianTargetA`):** `EulerianQ` (`ρ(diag(|N₂⁺|⁻¹) A) ≤ 1`)
  implies `EulerianGeomA`, which implies Sullivan (2006) Conjecture 6.15
  (`∑ |N₂⁺(v)| ≥ |A|`), which implies Thomassé–Král' Conjecture 6.16 (`|A| < n²/3`
  for 3-free Eulerian digraphs).
* **Transitive-triangle identity & All-TTF non-regular closure (`transitiveTriangle_degree_bound`,
  `stationary_bwd_cap_identity`, `resBwdTri_tt_deficit_bound`,
  `resBwdTri_of_noTransitiveTriangle`):** Unconditional oriented identity
  `∑ u, d⁺(u) * (d⁻(u) - |N₂⁺(u)|) ≤ tt(D)` (Ai–Gerke–Gutin–Wang–Yeo–Zhou, Theorem 6),
  exact universal backward-capacity identity and transitive-triangle deficit bound for all
  `r`-out-regular oriented digraphs, and explicit closed-form closure of `ResBwdTriFeasible`
  for ALL non-regular `r`-out-regular transitive-triangle-free digraphs.
* **Gale Charge-Relay Bridges & Minimal-Subset Peeling (`MF1`, `MF2`, `MFTC2`,
  `literal_CH3_of_mfTC2`, `mf1_minimal_vertex_peeling`, `mf2_minimal_vertex_peeling`,
  `mfTC2_minimal_vertex_peeling`):** Pure vertex-subset Max-Flow Min-Cut reformulations
  collapsing Conjecture 6.15 (`MF1`/`MF2`) and full literal `CH(3)` (`MFTC2`), together with
  their exact minimal-violating-subset vertex-peeling obstructions.

### Single Exact Open Goals
1. **Step 1 (Eulerian Core):** `EulerianQ D` or `MF1 D` / `MF2 D` (→ `EulerianTargetA D`) for
   all finite Eulerian oriented / 3-free digraphs `D` (Sullivan Conjecture 6.15).
2. **Step 2 (Full Literal `CH(3)`):** `ResBwdTriFeasible D r α` or `MFTC2 D α` (→ `TargetC D r α`)
   for all finite strongly connected `r`-out-regular 3-free digraphs `D`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.ResidualFlow

open Finset
open scoped Classical

noncomputable section

section CoreDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Proper second out-neighborhood `N₂⁺(u)`: vertices `w ≠ u` not in `outN D u`
reachable from `u` in exactly two directed steps. -/
def secondOutN (D : V → V → Prop) [DecidableRel D] (u : V) : Finset V :=
  univ.filter fun w => w ≠ u ∧ ¬ D u w ∧ ∃ v, D u v ∧ D v w

lemma mem_secondOutN {D : V → V → Prop} [DecidableRel D] {u w : V} :
    w ∈ secondOutN D u ↔ w ≠ u ∧ ¬ D u w ∧ ∃ v, D u v ∧ D v w := by
  simp [secondOutN]

/-- `D` is `r`-out-regular: every vertex has out-degree exactly `r`. -/
def IsOutRegular (D : V → V → Prop) [DecidableRel D] (r : ℕ) : Prop :=
  ∀ u, (outN D u).card = r

/-- `D` is Eulerian (balanced): every vertex has `d⁺(u) = d⁻(u)`. -/
def IsEulerian (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ u, (outN D u).card = (inN D u).card

/-- `α` is a stationary distribution of the uniform outgoing walk on an `r`-out-regular digraph. -/
def IsStationary (D : V → V → Prop) [DecidableRel D] (r : ℕ) (α : V → ℝ) : Prop :=
  (∀ v, 0 ≤ α v) ∧ (∑ v, α v = 1) ∧ ∀ v, (∑ u ∈ inN D v, α u) = (r : ℝ) * α v

/-- Target C (`Stationary-Walk V1_min`): stationary average of `d⁻(v) + |N₂⁺(v)|` is at least `2r`. -/
def TargetC (D : V → V → Prop) [DecidableRel D] (r : ℕ) (α : V → ℝ) : Prop :=
  2 * (r : ℝ) ≤ ∑ v, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ))

/-- Exact residual arc capacity on `(a → c) ∈ A` after subtracting `f_BWD`:
`c_res(a → c) = (1 / r) * α(I_c \ I_a)`. -/
def resArcCap (D : V → V → Prop) [DecidableRel D] (r : ℕ) (α : V → ℝ) (a c : V) : ℝ :=
  (∑ x ∈ inN D c \ inN D a, α x) / (r : ℝ)

/-- Exact residual `N₂` capacity on `(a, c) ∈ N₂(D)` after subtracting `f_BWD`:
`c_res(a, c) = ((r - |O_a ∩ I_c|) / r) * α_a`. -/
def resN2Cap (D : V → V → Prop) [DecidableRel D] (r : ℕ) (α : V → ℝ) (a c : V) : ℝ :=
  (((r : ℝ) - ((outN D a ∩ inN D c).card : ℝ)) / (r : ℝ)) * α a

/-- Feasibility of the lossless residual flow `res_bwd_tri`:
every arc `(u → v)` routes its remaining supply `α u` using:
* `fA (u, v) (a, c)` to self (`a = u ∧ c = v`) or backward transitive-triangle companion
  (`D a u ∧ D a c ∧ c = v`), respecting `resArcCap D r α a c`;
* `fN2 (u, v) (a, c)` to forward `N₂` (`a = u ∧ D v c`) or backward `N₂` (`D a u ∧ c = v`),
  respecting `resN2Cap D r α a c`. -/
def ResBwdTriFeasible (D : V → V → Prop) [DecidableRel D] (r : ℕ) (α : V → ℝ) : Prop :=
  ∃ (fA fN2 : V → V → V → V → ℝ),
    (∀ u v a c, 0 ≤ fA u v a c) ∧
    (∀ u v a c, 0 ≤ fN2 u v a c) ∧
    (∀ u v a c, fA u v a c ≠ 0 →
      D u v ∧ D a c ∧ ((a = u ∧ c = v) ∨ (D a u ∧ c = v))) ∧
    (∀ u v a c, fN2 u v a c ≠ 0 →
      D u v ∧ c ∈ secondOutN D a ∧ ((a = u ∧ D v c) ∨ (D a u ∧ c = v))) ∧
    (∀ u v, D u v →
      (∑ a, ∑ c, fA u v a c) + (∑ a, ∑ c, fN2 u v a c) = α u) ∧
    (∀ a c, D a c → (∑ u, ∑ v, fA u v a c) ≤ resArcCap D r α a c) ∧
    (∀ a c, c ∈ secondOutN D a → (∑ u, ∑ v, fN2 u v a c) ≤ resN2Cap D r α a c)

/-- Sullivan (2006) Conjecture 6.15 (`Eulerian Target A`):
average second out-neighborhood is at least average first out-neighborhood. -/
def EulerianTargetA (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∑ v, (outN D v).card ≤ ∑ v, (secondOutN D v).card

/-- Spectral Perron strengthening `Eulerian Q`: `ρ(diag(|N₂⁺|⁻¹) A) ≤ 1`
in Collatz–Wielandt witness form `∃ y > 0, A y ≤ diag(|N₂⁺|) y`. -/
def EulerianQ (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ y : V → ℝ, (∀ v, 0 < y v) ∧
    ∀ u, (∑ v ∈ outN D u, y v) ≤ ((secondOutN D u).card : ℝ) * y u

/-- Gale unit-capacity charge-relay condition (`MF-1`) on an Eulerian digraph:
for every vertex subset `U ⊆ V`, `∑ u ∈ U, |N₂⁺(u)| ≥ e_D(U)`. -/
def MF1 (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ U : Finset V, (∑ u ∈ U, (outN D u ∩ U).card) ≤ ∑ u ∈ U, (secondOutN D u).card

/-- Gale capacity-2 charge-relay condition (`MF-2`) on an Eulerian digraph:
for every vertex subset `U ⊆ V`, `∑ u ∈ U, (d⁺(u) + |N₂⁺(u)|) ≥ 2 * e_D(U)`. -/
def MF2 (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ U : Finset V,
    2 * (∑ u ∈ U, (outN D u ∩ U).card) ≤ ∑ u ∈ U, ((outN D u).card + (secondOutN D u).card)

/-- Weighted-Eulerian Gale capacity-2 charge-relay condition (`MF-TC(2)`) for `TargetC`:
for every vertex subset `U ⊆ V`, `∑ u ∈ U, α u * (d⁻(u) + |N₂⁺(u)|) ≥ 2 * w(E_D(U))`. -/
def MFTC2 (D : V → V → Prop) [DecidableRel D] (α : V → ℝ) : Prop :=
  ∀ U : Finset V,
    2 * (∑ u ∈ U, α u * ((outN D u ∩ U).card : ℝ)) ≤
      ∑ u ∈ U, α u * (((inN D u).card : ℝ) + ((secondOutN D u).card : ℝ))

end CoreDefs

/-! ## Section 1: Basic 3-Free Layer Packing & Out-Regular Trimming -/

section BasicLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma isQFree_irrefl {D : V → V → Prop} {q : ℕ} (hq : 1 ≤ q) (hf : IsQFree D q) (u : V) :
    ¬ D u u :=
  fun h => hf 1 (by omega) hq u ⟨u, h, rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma isQFree_asymm {D : V → V → Prop} {q : ℕ} (hq : 2 ≤ q) (hf : IsQFree D q) {u v : V}
    (huv : D u v) : ¬ D v u :=
  fun hvu => hf 2 (by omega) hq u ⟨v, huv, u, hvu, rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma isQFree_no_tri {D : V → V → Prop} (hf : IsQFree D 3) {u v w : V}
    (huv : D u v) (hvw : D v w) : ¬ D w u :=
  fun hwu => hf 3 (by omega) (le_refl 3) u ⟨v, huv, w, hvw, u, hwu, rfl⟩

omit [Fintype V] in
lemma sum_sdiff_add_inter (s t : Finset V) (f : V → ℝ) :
    (∑ x ∈ s \ t, f x) + (∑ x ∈ s ∩ t, f x) = ∑ x ∈ s, f x := by
  rw [← sum_union (disjoint_sdiff_inter s t), sdiff_union_inter]

/-- Trim any 3-free digraph of minimum out-degree `≥ r` to an `r`-out-regular 3-free subdigraph. -/
lemma exists_outReg_sub_q3 (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3) {r : ℕ}
    (hdeg : ∀ v, r ≤ (outN D v).card) :
    ∃ D' : V → V → Prop, ∃ _ : DecidableRel D', IsQFree D' 3 ∧ IsOutRegular D' r := by
  have hch : ∀ v : V, ∃ S : Finset V, S ⊆ outN D v ∧ S.card = r :=
    fun v => Finset.exists_subset_card_eq (hdeg v)
  choose S hSsub hScard using hch
  let D' : V → V → Prop := fun u v => v ∈ S u
  refine ⟨D', inferInstance, isQFree_mono (fun u v huv => mem_outN.mp (hSsub u huv)) hf, ?_⟩
  intro v
  have heq : outN D' v = S v := by
    ext u
    simp [outN, D']
  rw [heq]
  exact hScard v

/-- On any 3-free digraph, `{u}`, `outN D u`, `inN D u`, and `secondOutN D u` are pairwise disjoint,
giving `1 + d⁺(u) + d⁻(u) + |N₂⁺(u)| ≤ |V|`. -/
lemma card_four_layers_le_of_isQFree3 {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (u : V) :
    1 + (outN D u).card + (inN D u).card + (secondOutN D u).card ≤ Fintype.card V := by
  have hirr : ¬ D u u := isQFree_irrefl (by omega) hf u
  have hd1 : Disjoint ({u} : Finset V) (outN D u) := by
    rw [disjoint_singleton_left, mem_outN]
    exact hirr
  have hd2 : Disjoint ({u} ∪ outN D u) (inN D u) := by
    rw [disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [disjoint_singleton_left, mem_inN]
      exact hirr
    · rw [Finset.disjoint_left]
      intro v hvo hvi
      exact isQFree_asymm (by omega) hf (mem_outN.mp hvo) (mem_inN.mp hvi)
  have hd3 : Disjoint (({u} ∪ outN D u) ∪ inN D u) (secondOutN D u) := by
    rw [Finset.disjoint_left]
    intro w hw h2
    obtain ⟨hne, hno, v, huv, hvw⟩ := mem_secondOutN.mp h2
    simp only [mem_union, mem_singleton, mem_outN, mem_inN] at hw
    rcases hw with (rfl | huw) | hwu
    · exact hne rfl
    · exact hno huw
    · exact isQFree_no_tri hf huv hvw hwu
  have hsub : (({u} ∪ outN D u) ∪ inN D u) ∪ secondOutN D u ⊆ univ := subset_univ _
  have hle := card_le_card hsub
  rw [card_univ, card_union_of_disjoint hd3, card_union_of_disjoint hd2,
    card_union_of_disjoint hd1, card_singleton] at hle
  exact hle

end BasicLemmas

/-! ## Section 2: Pure-Farkas Existence of Stationary Distribution & Theorem J -/

section StationaryAndTheoremJ

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every finite nonempty `r`-out-regular digraph admits a stationary probability distribution
`α ∈ Δ(V)` with `∑ u ∈ inN D v, α u = r * α v`, proved in 15 lines from `BRFiniteDual`. -/
theorem exists_stationary_of_outReg [Nonempty V] {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hreg : IsOutRegular D r) :
    ∃ α : V → ℝ, IsStationary D r α := by
  let M : V → V → ℝ := fun u v =>
    (if u = v then (r : ℝ) else 0) - (if D u v then 1 else 0)
  have hrow : ∀ w : V → ℝ, ∀ u : V,
      LeanCH.BR.FiniteDual.row M w u = (r : ℝ) * w u - ∑ v ∈ outN D u, w v := by
    intro w u
    unfold LeanCH.BR.FiniteDual.row M
    simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, one_mul,
      sum_ite_eq, mem_univ, ↓reduceIte, outN, sum_filter]
  have hcol : ∀ α : V → ℝ, ∀ v : V,
      LeanCH.BR.FiniteDual.col M α v = (r : ℝ) * α v - ∑ u ∈ inN D v, α u := by
    intro α v
    unfold LeanCH.BR.FiniteDual.col M
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, mul_one,
      sum_ite_eq', mem_univ, ↓reduceIte, inN, sum_filter, mul_comm (α v)]
  have hno : ¬ ∃ w ∈ LeanCH.BR.FiniteDual.simplex (V := V),
      ∀ u, LeanCH.BR.FiniteDual.row M w u < 0 := by
    rintro ⟨w, _, hlt⟩
    obtain ⟨u, _, hmax⟩ := exists_max_image univ w univ_nonempty
    have hle : ∑ v ∈ outN D u, w v ≤ ∑ _v ∈ outN D u, w u :=
      sum_le_sum fun v _ => hmax v (mem_univ v)
    rw [sum_const, nsmul_eq_mul, hreg u] at hle
    have hu := hlt u
    rw [hrow w u] at hu
    linarith
  obtain ⟨α, ⟨hαnn, hαsum⟩, hcolnn⟩ := LeanCH.BR.FiniteDual.fair_of_no_bad M hno
  have hdiff_nn : ∀ v, 0 ≤ (r : ℝ) * α v - ∑ u ∈ inN D v, α u := by
    intro v
    simpa [hcol] using hcolnn v
  have hsum_zero : ∑ v, ((r : ℝ) * α v - ∑ u ∈ inN D v, α u) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, hαsum, mul_one]
    have hflip : (∑ v, ∑ u ∈ inN D v, α u) = ∑ u, α u * ((outN D u).card : ℝ) := by
      simp only [inN, outN, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [hflip]
    unfold IsOutRegular at hreg
    simp_rw [hreg]
    rw [← sum_mul, hαsum, one_mul, sub_self]
  have heq_zero : ∀ v ∈ (univ : Finset V), (r : ℝ) * α v - ∑ u ∈ inN D v, α u = 0 :=
    (sum_eq_zero_iff_of_nonneg fun v _ => hdiff_nn v).mp hsum_zero
  refine ⟨α, hαnn, hαsum, fun v => ?_⟩
  linarith [heq_zero v (mem_univ v)]

omit [DecidableEq V] in
/-- The positive support of any stationary distribution of an `r`-out-regular digraph (`r ≥ 1`)
is out-closed: if `α u > 0` and `D u v`, then `α v > 0`. -/
lemma stationary_support_outClosed {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    {α : V → ℝ} (hst : IsStationary D r α) {u v : V} (hu : 0 < α u) (huv : D u v) :
    0 < α v := by
  have hle : α u ≤ ∑ x ∈ inN D v, α x :=
    single_le_sum (fun x _ => hst.1 x) (mem_inN.mpr huv)
  rw [hst.2.2 v] at hle
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  nlinarith

omit [DecidableEq V] in
/-- **Theorem J (3-line Jensen):** For every `r`-out-regular digraph (`r ≥ 1`) and every
stationary distribution `α`, the stationary average in-degree satisfies `r ≤ ∑ v, α v * d⁻(v)`. -/
theorem theoremJ_stationary_inDeg {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    {α : V → ℝ} (hreg : IsOutRegular D r) (hst : IsStationary D r α) :
    (r : ℝ) ≤ ∑ v, α v * ((inN D v).card : ℝ) := by
  let S : Finset V := univ.filter fun v => 0 < α v
  have hzero : ∀ v, v ∉ S → α v = 0 := by
    intro v hv
    have hle : α v ≤ 0 := by
      simpa [S, not_lt] using hv
    exact le_antisymm hle (hst.1 v)
  have hlog : ∀ u ∈ S, ∀ v ∈ outN D u,
      α u * Real.log (α v) - α u * Real.log (α u) ≤ α v - α u := by
    intro u hu v hv
    have hup : 0 < α u := (mem_filter.mp hu).2
    have hvp : 0 < α v := stationary_support_outClosed hr hst hup (mem_outN.mp hv)
    have hratio := Real.log_le_sub_one_of_pos (div_pos hvp hup)
    rw [Real.log_div hvp.ne' hup.ne'] at hratio
    have hmul := mul_le_mul_of_nonneg_left hratio hup.le
    have hmul' : α u * (α v / α u - 1) = α v - α u := by
      field_simp [hup.ne']
    linarith
  have hsum_ineq :
      ∑ u ∈ S, ∑ v ∈ outN D u, (α u * Real.log (α v) - α u * Real.log (α u)) ≤
      ∑ u ∈ S, ∑ v ∈ outN D u, (α v - α u) :=
    sum_le_sum fun u hu => sum_le_sum fun v hv => hlog u hu v hv
  have hLHS : ∑ u ∈ S, ∑ v ∈ outN D u, (α u * Real.log (α v) - α u * Real.log (α u)) = 0 := by
    simp only [sum_sub_distrib]
    have h1 : (∑ u ∈ S, ∑ v ∈ outN D u, α u * Real.log (α v)) =
        ∑ v ∈ S, (r : ℝ) * α v * Real.log (α v) := by
      have hpad : (∑ u ∈ S, ∑ v ∈ outN D u, α u * Real.log (α v)) =
          ∑ u, ∑ v, if D u v then α u * Real.log (α v) else 0 := by
        rw [← sum_subset (subset_univ S) (fun u _ hu => by simp [hzero u hu])]
        refine sum_congr rfl fun u _ => ?_
        simp [outN, sum_filter]
      rw [hpad, sum_comm]
      have hpad2 : (∑ v, ∑ u, if D u v then α u * Real.log (α v) else 0) =
          ∑ v, (r : ℝ) * α v * Real.log (α v) := by
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter, ← sum_mul]
        change (∑ u ∈ inN D v, α u) * Real.log (α v) = _
        rw [hst.2.2 v]
      rw [hpad2, ← sum_subset (subset_univ S) (fun v _ hv => by simp [hzero v hv])]
    have h2 : (∑ u ∈ S, ∑ _v ∈ outN D u, α u * Real.log (α u)) =
        ∑ u ∈ S, (r : ℝ) * α u * Real.log (α u) := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_const, nsmul_eq_mul, hreg u]
      ring
    rw [h1, h2, sub_self]
  have hRHS : ∑ u ∈ S, ∑ v ∈ outN D u, (α v - α u) ≤
      (∑ v, α v * ((inN D v).card : ℝ)) - (r : ℝ) := by
    simp only [sum_sub_distrib]
    have h2 : (∑ u ∈ S, ∑ _v ∈ outN D u, α u) = (r : ℝ) := by
      have h2a : (∑ u ∈ S, ∑ _v ∈ outN D u, α u) = ∑ u ∈ S, (r : ℝ) * α u := by
        refine sum_congr rfl fun u _ => ?_
        rw [sum_const, nsmul_eq_mul, hreg u]
      rw [h2a, ← mul_sum, sum_subset (subset_univ S) (fun u _ hu => hzero u hu), hst.2.1, mul_one]
    have h1 : (∑ u ∈ S, ∑ v ∈ outN D u, α v) ≤ ∑ v, α v * ((inN D v).card : ℝ) := by
      have hle1 : (∑ u ∈ S, ∑ v ∈ outN D u, α v) ≤ ∑ u, ∑ v ∈ outN D u, α v :=
        sum_le_univ_sum_of_nonneg fun u => sum_nonneg fun v _ => hst.1 v
      refine hle1.trans_eq ?_
      simp only [outN, inN, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    linarith
  linarith

end StationaryAndTheoremJ

/-! ## Section 3: 1-Line Bridge `TargetC` → Literal `CH(3)` -/

section TargetCBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `TargetC` on an `r`-out-regular 3-free digraph gives `3r < |V|` in 5 lines. -/
theorem order_gt_three_mul_of_targetC [Nonempty V] {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    {α : V → ℝ} (hf : IsQFree D 3) (hreg : IsOutRegular D r)
    (hαnn : ∀ v, 0 ≤ α v) (hαsum : ∑ v, α v = 1) (hTC : TargetC D r α) :
    3 * r < Fintype.card V := by
  have hsum_le :
      ∑ v, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ)) ≤
      (Fintype.card V : ℝ) - 1 - (r : ℝ) := by
    have hpt : ∀ v, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ)) ≤
        α v * ((Fintype.card V : ℝ) - 1 - (r : ℝ)) := by
      intro v
      have h4 : (1 : ℝ) + ((outN D v).card : ℝ) + ((inN D v).card : ℝ) +
          ((secondOutN D v).card : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast card_four_layers_le_of_isQFree3 hf v
      rw [hreg v] at h4
      exact mul_le_mul_of_nonneg_left (by linarith) (hαnn v)
    calc
      ∑ v, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ))
          ≤ ∑ v, α v * ((Fintype.card V : ℝ) - 1 - (r : ℝ)) := sum_le_sum fun v _ => hpt v
      _ = (∑ v, α v) * ((Fintype.card V : ℝ) - 1 - (r : ℝ)) := (sum_mul ..).symm
      _ = (Fintype.card V : ℝ) - 1 - (r : ℝ) := by rw [hαsum, one_mul]
  have hreal : (3 * r : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
    unfold TargetC at hTC
    linarith
  exact_mod_cast (by linarith : (3 * r : ℝ) < (Fintype.card V : ℝ))

/-- **Literal `CH(3)` from `TargetC`:** if every `r`-out-regular 3-free digraph on `Fin n`
satisfies `TargetC` for its stationary distribution `α`, then literal `CH` holds at `q = 3`. -/
theorem literal_CH3_of_targetC
    (hTargetC : ∀ (n r : ℕ) [NeZero n] (D : Fin n → Fin n → Prop) [DecidableRel D]
      (α : Fin n → ℝ), 0 < r → IsQFree D 3 → IsOutRegular D r → IsStationary D r α →
      TargetC D r α)
    {G : CH.Digraph} {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (hsize : n ≤ 3 * r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases h2 : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hdeg h2
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have : NeZero n := ⟨hn.ne'⟩
  by_contra hbad
  have hfree : IsQFree (chAdj G n) 3 :=
    fun k hk h => ch_noCycle_to_isQFree hloop hbad k hk (h.trans hq)
  obtain ⟨D', _, hfree', hreg'⟩ :=
    exists_outReg_sub_q3 (chAdj G n) hfree (ch_minOutdeg_to_finset_card hdeg)
  obtain ⟨α, hst⟩ := exists_stationary_of_outReg hreg'
  have hTC := hTargetC n r D' α hr hfree' hreg' hst
  have hgt := order_gt_three_mul_of_targetC hfree' hreg' hst.1 hst.2.1 hTC
  rw [Fintype.card_fin] at hgt
  omega

end TargetCBridge

/-! ## Section 4: Lossless Canonical Half-Flow `f_BWD` → `ResBwdTriFeasible` & `Theorem BWD` -/

section ResidualFlowReduction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact Lossless Capacity Identity for `res_bwd_tri`:**
For every oriented (`2`-free) `r`-out-regular digraph (`r ≥ 1`) and every stationary `α`,
the sum of all residual arc and `N₂` capacities minus total residual supply `r` equals
`∑ v, α v * (d⁻(v) + |N₂⁺(v)| - 2r)` (exact `TargetC` surplus, ZERO loss!). -/
theorem resBwdTri_surplus_identity {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    {α : V → ℝ} (hf2 : IsQFree D 2) (hreg : IsOutRegular D r) (hst : IsStationary D r α) :
    (∑ a, ∑ c ∈ outN D a, resArcCap D r α a c) +
    (∑ a, ∑ c ∈ secondOutN D a, resN2Cap D r α a c) =
    (∑ v, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ))) - (r : ℝ) := by
  have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  -- Step 1: Total two-step arc-weighted sum `∑ a, ∑ c ∈ outN a, α(I_a ∩ I_c)` +
  --         `∑ a, ∑ c ∈ secondOutN a, |O_a ∩ I_c| * α_a = r²`!
  -- Proof: for fixed `a` and `b ∈ outN D a`, every `c ∈ outN D b` satisfies `c ≠ a`
  -- (by 2-freeness) and therefore `c ∈ outN D a ⊔ secondOutN D a`.
  have hpart : ∀ a : V,
      (∑ c ∈ outN D a, ((outN D a ∩ inN D c).card : ℝ)) +
      (∑ c ∈ secondOutN D a, ((outN D a ∩ inN D c).card : ℝ)) = (r : ℝ) * (r : ℝ) := by
    intro a
    have hdisj : Disjoint (outN D a) (secondOutN D a) := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      exact (mem_secondOutN.mp h2).2.1 (mem_outN.mp h1)
    rw [← sum_union hdisj]
    have hcount :
        (∑ c ∈ outN D a ∪ secondOutN D a, ((outN D a ∩ inN D c).card : ℝ)) =
        ∑ b ∈ outN D a, ((outN D b).card : ℝ) := by
      have hnat :
          (∑ c ∈ outN D a ∪ secondOutN D a, (outN D a ∩ inN D c).card) =
          ∑ b ∈ outN D a, (outN D b).card := by
        calc
          ∑ c ∈ outN D a ∪ secondOutN D a, (outN D a ∩ inN D c).card
              = ∑ c ∈ outN D a ∪ secondOutN D a, ∑ b ∈ outN D a, if D b c then 1 else 0 := by
                  refine sum_congr rfl fun c _ => ?_
                  rw [← sum_filter]
                  have heq : (outN D a).filter (fun b => D b c) = outN D a ∩ inN D c := by
                    ext b; simp [mem_inter, mem_outN, mem_inN]
                  rw [heq, sum_const, smul_eq_mul, mul_one]
          _ = ∑ b ∈ outN D a, ∑ c ∈ outN D a ∪ secondOutN D a, if D b c then 1 else 0 :=
                sum_comm
          _ = ∑ b ∈ outN D a, (outN D b).card := by
                refine sum_congr rfl fun b hb => ?_
                rw [← sum_filter]
                have heq : (outN D a ∪ secondOutN D a).filter (fun c => D b c) = outN D b := by
                  ext c
                  simp only [mem_filter, mem_union, mem_outN, mem_secondOutN]
                  constructor
                  · exact fun h => h.2
                  · intro hbc
                    refine ⟨?_, hbc⟩
                    by_cases hac : D a c
                    · exact Or.inl hac
                    · refine Or.inr ⟨?_, hac, b, mem_outN.mp hb, hbc⟩
                      rintro rfl
                      exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hb) hbc
                rw [heq, sum_const, smul_eq_mul, mul_one]
      exact_mod_cast hnat
    rw [hcount]
    have hreg' : ∀ b, (outN D b).card = r := hreg
    simp_rw [hreg']
    rw [sum_const, nsmul_eq_mul, hreg' a]
  -- Step 2: Re-index `∑ a, ∑ c ∈ outN a, α(I_a ∩ I_c)` by `x ∈ I_a` into `∑ x, α x * ∑ c ∈ outN x, |O_x ∩ I_c|`!
  have htri_swap :
      (∑ a, ∑ c ∈ outN D a, ∑ x ∈ inN D a ∩ inN D c, α x) =
      ∑ x, α x * ∑ c ∈ outN D x, ((outN D x ∩ inN D c).card : ℝ) := by
    have h1 : (∑ a, ∑ c ∈ outN D a, ∑ x ∈ inN D a ∩ inN D c, α x) =
        ∑ a, ∑ c, ∑ x, if D x a ∧ D a c ∧ D x c then α x else 0 := by
      refine sum_congr rfl fun a _ => ?_
      rw [outN, sum_filter]
      refine sum_congr rfl fun c _ => ?_
      split_ifs with hac
      · rw [← sum_filter]
        have heq : univ.filter (fun x => D x a ∧ D a c ∧ D x c) = inN D a ∩ inN D c := by
          ext x; simp [inN, hac]
        rw [heq]
      · simp [hac]
    have h2 : (∑ x, α x * ∑ c ∈ outN D x, ((outN D x ∩ inN D c).card : ℝ)) =
        ∑ x, ∑ c, ∑ a, if D x a ∧ D a c ∧ D x c then α x else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      conv_lhs => rw [outN, sum_filter]
      refine sum_congr rfl fun c _ => ?_
      split_ifs with hxc
      · rw [← sum_filter]
        have heq : univ.filter (fun a => D x a ∧ D a c ∧ D x c) = outN D x ∩ inN D c := by
          ext a; simp [outN, inN, hxc]
        rw [heq, sum_const, nsmul_eq_mul, mul_comm]
        rfl
      · simp [hxc]
    rw [h1, h2]
    calc
      ∑ a, ∑ c, ∑ x, (if D x a ∧ D a c ∧ D x c then α x else 0)
          = ∑ a, ∑ x, ∑ c, (if D x a ∧ D a c ∧ D x c then α x else 0) :=
              sum_congr rfl fun a _ => sum_comm
      _ = ∑ x, ∑ a, ∑ c, (if D x a ∧ D a c ∧ D x c then α x else 0) := sum_comm
      _ = ∑ x, ∑ c, ∑ a, (if D x a ∧ D a c ∧ D x c then α x else 0) :=
              sum_congr rfl fun x _ => sum_comm
  -- Step 3: Expand `resArcCap` using `α(I_c \ I_a) = r * α_c - α(I_a ∩ I_c)`!
  have harc :
      (∑ a, ∑ c ∈ outN D a, resArcCap D r α a c) =
      (∑ c, α c * ((inN D c).card : ℝ)) -
      (∑ x, α x * ∑ c ∈ outN D x, ((outN D x ∩ inN D c).card : ℝ)) / (r : ℝ) := by
    have hpt : ∀ a c, resArcCap D r α a c =
        α c - (∑ x ∈ inN D a ∩ inN D c, α x) / (r : ℝ) := by
      intro a c
      unfold resArcCap
      have hsdiff : (∑ x ∈ inN D c \ inN D a, α x) + (∑ x ∈ inN D a ∩ inN D c, α x) =
          ∑ x ∈ inN D c, α x := by
        rw [inter_comm, sum_sdiff_add_inter]
      rw [hst.2.2 c] at hsdiff
      have hnum : (∑ x ∈ inN D c \ inN D a, α x) =
          (r : ℝ) * α c - ∑ x ∈ inN D a ∩ inN D c, α x := by linarith
      rw [hnum, sub_div, mul_div_cancel_left₀ _ hrne]
    simp_rw [hpt, sum_sub_distrib, ← sum_div]
    have hfirst : (∑ a, ∑ c ∈ outN D a, α c) = ∑ c, α c * ((inN D c).card : ℝ) := by
      simp only [outN, inN, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [hfirst, htri_swap]
  -- Step 4: Expand `resN2Cap`!
  have hn2 :
      (∑ a, ∑ c ∈ secondOutN D a, resN2Cap D r α a c) =
      (∑ a, α a * ((secondOutN D a).card : ℝ)) -
      (∑ a, α a * ∑ c ∈ secondOutN D a, ((outN D a ∩ inN D c).card : ℝ)) / (r : ℝ) := by
    have hpt : ∀ a c, resN2Cap D r α a c =
        α a - (α a * ((outN D a ∩ inN D c).card : ℝ)) / (r : ℝ) := by
      intro a c
      unfold resN2Cap
      rw [sub_div, div_self hrne, sub_mul, one_mul, mul_comm _ (α a), mul_div_assoc]
    simp_rw [hpt]
    simp only [sum_sub_distrib, ← sum_div, ← mul_sum]
    have hfirst : (∑ a, ∑ _c ∈ secondOutN D a, α a) =
        ∑ a, α a * ((secondOutN D a).card : ℝ) := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_const, nsmul_eq_mul, mul_comm]
    rw [hfirst]
  -- Step 5: Combine and apply `hpart`!
  rw [harc, hn2]
  have hcomb :
      (∑ a, α a * ∑ c ∈ outN D a, ((outN D a ∩ inN D c).card : ℝ)) / (r : ℝ) +
      (∑ a, α a * ∑ c ∈ secondOutN D a, ((outN D a ∩ inN D c).card : ℝ)) / (r : ℝ) =
      (r : ℝ) := by
    rw [← add_div, ← sum_add_distrib]
    have hsum : (∑ a, (α a * ∑ c ∈ outN D a, ((outN D a ∩ inN D c).card : ℝ) +
        α a * ∑ c ∈ secondOutN D a, ((outN D a ∩ inN D c).card : ℝ))) = (r : ℝ) * (r : ℝ) := by
      have hterm : ∀ a,
          α a * ∑ c ∈ outN D a, ((outN D a ∩ inN D c).card : ℝ) +
          α a * ∑ c ∈ secondOutN D a, ((outN D a ∩ inN D c).card : ℝ) =
          α a * ((r : ℝ) * (r : ℝ)) := by
        intro a
        rw [← mul_add, hpart a]
      simp_rw [hterm]
      rw [← sum_mul, hst.2.1, one_mul]
    rw [hsum, mul_div_cancel_left₀ _ hrne]
  have hmuladd : (∑ v, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ))) =
      (∑ v, α v * ((inN D v).card : ℝ)) + (∑ v, α v * ((secondOutN D v).card : ℝ)) := by
    simp only [mul_add, sum_add_distrib]
  linarith

/-- Any feasible flow in `ResBwdTriFeasible` implies `TargetC` in 6 lines! -/
theorem targetC_of_resBwdTriFeasible {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    {α : V → ℝ} (hf2 : IsQFree D 2) (hreg : IsOutRegular D r) (hst : IsStationary D r α)
    (hfeas : ResBwdTriFeasible D r α) :
    TargetC D r α := by
  obtain ⟨fA, fN2, _, _, hsuppA, hsuppN2, hsup, hcapA, hcapN2⟩ := hfeas
  -- Total supply equals `r`.
  have htot_sup :
      (∑ u, ∑ v, ∑ a, ∑ c, fA u v a c) + (∑ u, ∑ v, ∑ a, ∑ c, fN2 u v a c) = (r : ℝ) := by
    rw [← sum_add_distrib]
    have hinner : ∀ u, (∑ v, ∑ a, ∑ c, fA u v a c) + (∑ v, ∑ a, ∑ c, fN2 u v a c) =
        (r : ℝ) * α u := by
      intro u
      rw [← sum_add_distrib]
      have hterm : ∀ v, (∑ a, ∑ c, fA u v a c) + (∑ a, ∑ c, fN2 u v a c) =
          if D u v then α u else 0 := by
        intro v
        split_ifs with huv
        · exact hsup u v huv
        · have h0A : ∑ a, ∑ c, fA u v a c = 0 :=
            sum_eq_zero fun a _ => sum_eq_zero fun c _ =>
              by_contra fun hne => huv (hsuppA u v a c hne).1
          have h0N : ∑ a, ∑ c, fN2 u v a c = 0 :=
            sum_eq_zero fun a _ => sum_eq_zero fun c _ =>
              by_contra fun hne => huv (hsuppN2 u v a c hne).1
          linarith
      simp_rw [hterm]
      rw [← sum_filter]
      change ∑ _v ∈ outN D u, α u = _
      rw [sum_const, nsmul_eq_mul, hreg u]
    simp_rw [hinner]
    rw [← mul_sum, hst.2.1, mul_one]
  -- Total flow into `A` is bounded by `∑ a, ∑ c ∈ outN D a, resArcCap D r α a c`.
  have hflowA :
      (∑ u, ∑ v, ∑ a, ∑ c, fA u v a c) ≤ ∑ a, ∑ c ∈ outN D a, resArcCap D r α a c := by
    have hswap : (∑ u, ∑ v, ∑ a, ∑ c, fA u v a c) = ∑ a, ∑ c, ∑ u, ∑ v, fA u v a c := by
      calc
        ∑ u, ∑ v, ∑ a, ∑ c, fA u v a c
            = ∑ u, ∑ a, ∑ v, ∑ c, fA u v a c := sum_congr rfl fun u _ => sum_comm
        _ = ∑ a, ∑ u, ∑ v, ∑ c, fA u v a c := sum_comm
        _ = ∑ a, ∑ u, ∑ c, ∑ v, fA u v a c :=
              sum_congr rfl fun a _ => sum_congr rfl fun u _ => sum_comm
        _ = ∑ a, ∑ c, ∑ u, ∑ v, fA u v a c := sum_congr rfl fun a _ => sum_comm
    rw [hswap]
    refine sum_le_sum fun a _ => ?_
    rw [outN, sum_filter]
    refine sum_le_sum fun c _ => ?_
    split_ifs with hac
    · exact hcapA a c hac
    · exact le_of_eq (sum_eq_zero fun u _ => sum_eq_zero fun v _ =>
        by_contra fun hne => hac (hsuppA u v a c hne).2.1)
  -- Total flow into `N₂` is bounded by `∑ a, ∑ c ∈ secondOutN D a, resN2Cap D r α a c`.
  have hflowN2 :
      (∑ u, ∑ v, ∑ a, ∑ c, fN2 u v a c) ≤ ∑ a, ∑ c ∈ secondOutN D a, resN2Cap D r α a c := by
    have hswap : (∑ u, ∑ v, ∑ a, ∑ c, fN2 u v a c) = ∑ a, ∑ c, ∑ u, ∑ v, fN2 u v a c := by
      calc
        ∑ u, ∑ v, ∑ a, ∑ c, fN2 u v a c
            = ∑ u, ∑ a, ∑ v, ∑ c, fN2 u v a c := sum_congr rfl fun u _ => sum_comm
        _ = ∑ a, ∑ u, ∑ v, ∑ c, fN2 u v a c := sum_comm
        _ = ∑ a, ∑ u, ∑ c, ∑ v, fN2 u v a c :=
              sum_congr rfl fun a _ => sum_congr rfl fun u _ => sum_comm
        _ = ∑ a, ∑ c, ∑ u, ∑ v, fN2 u v a c := sum_congr rfl fun a _ => sum_comm
    rw [hswap]
    refine sum_le_sum fun a _ => ?_
    rw [← sum_filter_add_sum_filter_not univ (fun c => c ∈ secondOutN D a)]
    have hzero : ∑ c ∈ univ.filter (fun c => ¬ c ∈ secondOutN D a),
        ∑ u, ∑ v, fN2 u v a c = 0 :=
      sum_eq_zero fun c hc => sum_eq_zero fun u _ => sum_eq_zero fun v _ =>
        by_contra fun hne => (mem_filter.mp hc).2 (hsuppN2 u v a c hne).2.1
    rw [hzero, add_zero]
    have hfilt : univ.filter (fun c => c ∈ secondOutN D a) = secondOutN D a := by
      ext c; simp
    rw [hfilt]
    exact sum_le_sum fun c hc => hcapN2 a c hc
  have hid := resBwdTri_surplus_identity hr hf2 hreg hst
  unfold TargetC
  linarith

/-- **FULL LITERAL `CH(3)` CAPSTONE FROM `ResBwdTriFeasible`:**
Proving `ResBwdTriFeasible D r α` on every finite `r`-out-regular 3-free digraph `D`
and stationary `α` closes the Caccetta–Häggkvist Conjecture at `q = 3`. -/
theorem literal_CH3_of_resBwdTri
    (hRes : ∀ (n r : ℕ) [NeZero n] (D : Fin n → Fin n → Prop) [DecidableRel D]
      (α : Fin n → ℝ), 0 < r → IsQFree D 3 → IsOutRegular D r → IsStationary D r α →
      ResBwdTriFeasible D r α)
    {G : CH.Digraph} {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (hsize : n ≤ 3 * r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_targetC
    (fun n r _ D _ α hr' hf' hreg' hst' =>
      targetC_of_resBwdTriFeasible hr' (fun k hk h => hf' k hk (by omega)) hreg' hst'
        (hRes n r D α hr' hf' hreg' hst'))
    hn hr hloop hdeg hsize

/-- **Theorem BWD (5-line unconditional column Hall bound, all `r ≥ 1`):**
For any `r`-out-regular digraph `D`, stationary `α`, vertex `v`, and subset `Y ⊆ inN D v`,
letting `I_Y = ⋃_{u ∈ Y} inN D u` and `B = (Y ∪ I_Y) ∩ inN D v`, we have
`α v * |B| + α(I_Y \ inN D v) ≥ α(Y)`. -/
theorem theoremBWD_column_hall {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    {α : V → ℝ} (hst : IsStationary D r α) (v : V) (Y : Finset V) (hY : Y ⊆ inN D v) :
    let IY := Y.biUnion (inN D)
    let B := (Y ∪ IY) ∩ inN D v
    ∑ u ∈ Y, α u ≤ α v * (B.card : ℝ) + ∑ x ∈ IY \ inN D v, α x := by
  intro IY B
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  have hYsubB : Y ⊆ B := fun u hu => mem_inter.mpr ⟨mem_union_left _ hu, hY hu⟩
  have hcardB : (Y.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast card_le_card hYsubB
  have hQnn : 0 ≤ ∑ x ∈ IY \ inN D v, α x := sum_nonneg fun x _ => hst.1 x
  by_cases hbig : r < Y.card
  · have hle1 : ∑ u ∈ Y, α u ≤ ∑ u ∈ inN D v, α u :=
      sum_le_sum_of_subset_of_nonneg hY fun x _ _ => hst.1 x
    rw [hst.2.2 v] at hle1
    have hrcard : (r : ℝ) ≤ (B.card : ℝ) := by
      have : (r : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hbig.le
      linarith
    have hmul : (r : ℝ) * α v ≤ α v * (B.card : ℝ) := by
      rw [mul_comm (α v)]
      exact mul_le_mul_of_nonneg_right hrcard (hst.1 v)
    linarith
  · rcases Y.eq_empty_or_nonempty with rfl | hne
    · simp only [sum_empty]
      exact add_nonneg (mul_nonneg (hst.1 v) (Nat.cast_nonneg _)) hQnn
    · obtain ⟨u₀, hu₀, hmax⟩ := exists_max_image Y α hne
      have hP : ∑ x ∈ IY ∩ inN D v, α x ≤ (r : ℝ) * α v := by
        rw [← hst.2.2 v]
        exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ => hst.1 x
      have hPQ : (r : ℝ) * α u₀ ≤ (∑ x ∈ IY ∩ inN D v, α x) + (∑ x ∈ IY \ inN D v, α x) := by
        rw [add_comm, sum_sdiff_add_inter, ← hst.2.2 u₀]
        exact sum_le_sum_of_subset_of_nonneg
          (fun x hx => mem_biUnion.mpr ⟨u₀, hu₀, hx⟩) (fun x _ _ => hst.1 x)
      have hfrac_le : ((Y.card : ℝ) / (r : ℝ)) ≤ 1 := by
        rw [div_le_one hrp]
        exact_mod_cast (not_lt.mp hbig)
      have hsumY : ∑ u ∈ Y, α u ≤ (Y.card : ℝ) * α u₀ := by
        calc
          ∑ u ∈ Y, α u ≤ ∑ _u ∈ Y, α u₀ := sum_le_sum fun u hu => hmax u hu
          _ = (Y.card : ℝ) * α u₀ := by rw [sum_const, nsmul_eq_mul]
      have hstep : (Y.card : ℝ) * α u₀ ≤
          ((Y.card : ℝ) / (r : ℝ)) * ((r : ℝ) * α v + ∑ x ∈ IY \ inN D v, α x) := by
        have hcomb : (r : ℝ) * α u₀ ≤ (r : ℝ) * α v + ∑ x ∈ IY \ inN D v, α x := by linarith
        have hmul := mul_le_mul_of_nonneg_left hcomb
          (div_nonneg (Nat.cast_nonneg Y.card) hrp.le)
        have hlhs : ((Y.card : ℝ) / (r : ℝ)) * ((r : ℝ) * α u₀) = (Y.card : ℝ) * α u₀ := by
          field_simp [hrp.ne']
        linarith
      have hstep2 : ((Y.card : ℝ) / (r : ℝ)) * ((r : ℝ) * α v + ∑ x ∈ IY \ inN D v, α x) ≤
          α v * (Y.card : ℝ) + ∑ x ∈ IY \ inN D v, α x := by
        rw [mul_add]
        have ht1 : ((Y.card : ℝ) / (r : ℝ)) * ((r : ℝ) * α v) = α v * (Y.card : ℝ) := by
          field_simp [hrp.ne']
        have ht2 : ((Y.card : ℝ) / (r : ℝ)) * (∑ x ∈ IY \ inN D v, α x) ≤
            1 * (∑ x ∈ IY \ inN D v, α x) :=
          mul_le_mul_of_nonneg_right hfrac_le hQnn
        linarith
      have hstep3 : α v * (Y.card : ℝ) ≤ α v * (B.card : ℝ) :=
        mul_le_mul_of_nonneg_left hcardB (hst.1 v)
      linarith

/-- **1-Line Closure of `ResBwdTriFeasible` for `r`-Regular Transitive-Triangle-Free Digraphs:**
When `D` is `r`-regular and has no transitive triangles, `resArcCap = α_v = 1/n`, so
self-arcs alone close `ResBwdTriFeasible` (and `TargetC`). -/
theorem resBwdTri_of_regular_noTransitiveTriangle [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} (hr : 0 < r) (hreg : IsOutRegular D r) (hin : ∀ v, (inN D v).card = r)
    (hnoTT : ∀ a b c, D a b → D b c → ¬ D a c) :
    ResBwdTriFeasible D r (fun _ => (1 : ℝ) / (Fintype.card V : ℝ)) := by
  let α : V → ℝ := fun _ => (1 : ℝ) / (Fintype.card V : ℝ)
  have hnp : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hαnn : ∀ v, 0 ≤ α v := fun _ => by positivity
  let fA : V → V → V → V → ℝ := fun u v a c => if D u v ∧ a = u ∧ c = v then α u else 0
  let fN2 : V → V → V → V → ℝ := fun _ _ _ _ => 0
  refine ⟨fA, fN2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v a c; dsimp only [fA]; split_ifs <;> [exact hαnn u; exact le_refl 0]
  · intro u v a c; exact le_refl 0
  · intro u v a c hne
    dsimp only [fA] at hne
    split_ifs at hne with h
    · rcases h with ⟨huv, rfl, rfl⟩
      exact ⟨huv, huv, Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
  · intro u v a c hne; exact absurd rfl hne
  · intro u v huv
    simp only [fN2, sum_const_zero, add_zero, fA]
    trans (∑ a, if a = u then α u else 0)
    · refine sum_congr rfl fun a _ => ?_
      by_cases hau : a = u
      · subst hau
        simp only [↓reduceIte]
        trans (∑ c, if c = v then α a else 0)
        · refine sum_congr rfl fun c _ => by simp [huv]
        · rw [sum_ite_eq']
          simp only [mem_univ, ↓reduceIte]
      · simp only [hau, ↓reduceIte]
        exact sum_eq_zero fun c _ => by simp only [false_and, and_false, ↓reduceIte]
    · rw [sum_ite_eq']
      simp only [mem_univ, ↓reduceIte]
      rfl
  · intro a c hac
    have hsumA : (∑ u, ∑ v, fA u v a c) = α a := by
      dsimp only [fA]
      trans (∑ u, if a = u then α u else 0)
      · refine sum_congr rfl fun u _ => ?_
        by_cases hau : a = u
        · subst hau
          simp only [↓reduceIte]
          trans (∑ v, if v = c then α a else 0)
          · refine sum_congr rfl fun v _ => by
              by_cases hvc : v = c
              · subst hvc; simp [hac]
              · simp [hvc, Ne.symm hvc]
          · rw [sum_ite_eq']
            simp only [mem_univ, ↓reduceIte]
        · simp only [hau, ↓reduceIte]
          exact sum_eq_zero fun v _ => by simp only [false_and, and_false, ↓reduceIte]
      · rw [sum_ite_eq]
        simp only [mem_univ, ↓reduceIte]
    rw [hsumA]
    unfold resArcCap
    have hdisj : inN D c \ inN D a = inN D c := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
      intro x hxc hxa
      exact hnoTT x a c (mem_inN.mp hxa) hac (mem_inN.mp hxc)
    rw [hdisj, sum_const, hin c, nsmul_eq_mul]
    have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    dsimp only [α]
    field_simp [hrne]
    exact le_refl _
  · intro a c _
    simp only [fN2, sum_const_zero]
    unfold resN2Cap
    have hle : (outN D a ∩ inN D c).card ≤ r := by
      rw [← hreg a]
      exact card_le_card inter_subset_left
    have hdiff : (0 : ℝ) ≤ (r : ℝ) - ((outN D a ∩ inN D c).card : ℝ) := by
      have : ((outN D a ∩ inN D c).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hle
      linarith
    exact mul_nonneg (div_nonneg hdiff (Nat.cast_nonneg r)) (hαnn a)

/-- **Universal Stationary Backward-Capacity Identity (All `r`-Out-Regular Digraphs,
Even With Transitive Triangles):**
For every `r`-out-regular digraph `D` (`r ≥ 1`), stationary `α`, and vertices `x, y : V`,
`r * (α x - α y) ≤ ∑ u ∈ inN D x, resN2Cap D r α u y`. -/
theorem stationary_bwd_cap_identity {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    {α : V → ℝ} (hst : IsStationary D r α) (x y : V) :
    (r : ℝ) * (α x - α y) ≤ ∑ u ∈ inN D x, resN2Cap D r α u y := by
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  have hrne : (r : ℝ) ≠ 0 := hrp.ne'
  have hpt : ∀ u : V, resN2Cap D r α u y =
      α u - (α u * ((outN D u ∩ inN D y).card : ℝ)) / (r : ℝ) := by
    intro u
    unfold resN2Cap
    rw [sub_div, div_self hrne, sub_mul, one_mul, mul_comm _ (α u), mul_div_assoc]
  simp_rw [hpt, sum_sub_distrib, ← sum_div]
  rw [hst.2.2 x]
  have hdouble :
      (∑ u ∈ inN D x, α u * ((outN D u ∩ inN D y).card : ℝ)) ≤ (r : ℝ) * ((r : ℝ) * α y) := by
    have hexpand :
        (∑ u ∈ inN D x, α u * ((outN D u ∩ inN D y).card : ℝ)) =
        ∑ z ∈ inN D y, ∑ u ∈ inN D x ∩ inN D z, α u := by
      have hL : (∑ u ∈ inN D x, α u * ((outN D u ∩ inN D y).card : ℝ)) =
          ∑ u ∈ inN D x, ∑ z ∈ inN D y, if D u z then α u else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        have hset : (inN D y).filter (fun z => D u z) = outN D u ∩ inN D y := by
          ext z
          simp [mem_inter, mem_outN, mem_inN, and_comm]
        rw [hset]
      have hR : (∑ z ∈ inN D y, ∑ u ∈ inN D x ∩ inN D z, α u) =
          ∑ z ∈ inN D y, ∑ u ∈ inN D x, if D u z then α u else 0 := by
        refine sum_congr rfl fun z _ => ?_
        rw [← sum_filter]
        congr 1
        ext u
        simp [mem_inter, mem_inN]
      rw [hL, hR, sum_comm]
    rw [hexpand]
    calc
      ∑ z ∈ inN D y, ∑ u ∈ inN D x ∩ inN D z, α u
          ≤ ∑ z ∈ inN D y, ∑ u ∈ inN D z, α u :=
            sum_le_sum fun z _ => sum_le_sum_of_subset_of_nonneg inter_subset_right
              fun u _ _ => hst.1 u
      _ = ∑ z ∈ inN D y, (r : ℝ) * α z := sum_congr rfl fun z _ => hst.2.2 z
      _ = (r : ℝ) * ∑ z ∈ inN D y, α z := (mul_sum ..).symm
      _ = (r : ℝ) * ((r : ℝ) * α y) := by rw [hst.2.2 y]
  have hdiv :
      (∑ u ∈ inN D x, α u * ((outN D u ∩ inN D y).card : ℝ)) / (r : ℝ) ≤ (r : ℝ) * α y := by
    have h := div_le_div_of_nonneg_right hdouble hrp.le
    rwa [mul_div_cancel_left₀ _ hrne] at h
  linarith

/-- **Exact Algebraic Transitive-Triangle Deficit Bound (`rem:tt-gap`):**
For every `r`-out-regular digraph `D` (`r ≥ 1`), stationary `α`, and vertices `x, y : V`,
`r * (α x - resArcCap D r α x y) - ∑ u ∈ inN D x \ inN D y, resN2Cap D r α u y`
is bounded above by `∑ u ∈ inN D x ∩ inN D y, ((2r - |O_u ∩ I_y|) / r) * α u`. -/
theorem resBwdTri_tt_deficit_bound {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    {α : V → ℝ} (hst : IsStationary D r α) (x y : V) :
    (r : ℝ) * (α x - resArcCap D r α x y) -
      (∑ u ∈ inN D x \ inN D y, resN2Cap D r α u y) ≤
    ∑ u ∈ inN D x ∩ inN D y,
      (((2 * (r : ℝ) - ((outN D u ∩ inN D y).card : ℝ)) / (r : ℝ)) * α u) := by
  have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hid := stationary_bwd_cap_identity hr hst x y
  rw [← sum_sdiff_add_inter (inN D x) (inN D y)] at hid
  have harc : (r : ℝ) * resArcCap D r α x y =
      (r : ℝ) * α y - ∑ u ∈ inN D x ∩ inN D y, α u := by
    unfold resArcCap
    rw [mul_div_cancel₀ _ hrne]
    have hsd : (∑ u ∈ inN D y \ inN D x, α u) + (∑ u ∈ inN D x ∩ inN D y, α u) =
        ∑ u ∈ inN D y, α u := by
      rw [inter_comm, sum_sdiff_add_inter]
    rw [hst.2.2 y] at hsd
    linarith
  have hcombine :
      (∑ u ∈ inN D x ∩ inN D y, resN2Cap D r α u y) + (∑ u ∈ inN D x ∩ inN D y, α u) =
      ∑ u ∈ inN D x ∩ inN D y,
        (((2 * (r : ℝ) - ((outN D u ∩ inN D y).card : ℝ)) / (r : ℝ)) * α u) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    unfold resN2Cap
    field_simp [hrne]
    ring
  linarith

/-- **Explicit All-Non-Regular Transitive-Triangle-Free Closure (`thm:res-ttf-all`):**
Every finite `r`-out-regular (`r ≥ 1`) oriented transitive-triangle-free digraph `D`
(arbitrary non-regular in-degrees, no strong connectivity required!) satisfies
`ResBwdTriFeasible D r α` via an explicit closed-form flow using ONLY self-arcs and
backward `N₂` edges. -/
theorem resBwdTri_of_noTransitiveTriangle {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} (hr : 0 < r) {α : V → ℝ} (hf2 : IsQFree D 2) (hreg : IsOutRegular D r)
    (hst : IsStationary D r α) (hnoTT : ∀ a b c, D a b → D b c → ¬ D a c) :
    ResBwdTriFeasible D r α := by
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  have hrne : (r : ℝ) ≠ 0 := hrp.ne'
  have hresN2_nn : ∀ a c, 0 ≤ resN2Cap D r α a c := by
    intro a c
    unfold resN2Cap
    have hle : ((outN D a ∩ inN D c).card : ℝ) ≤ (r : ℝ) := by
      have : (outN D a ∩ inN D c).card ≤ r := by
        rw [← hreg a]; exact card_le_card inter_subset_left
      exact_mod_cast this
    exact mul_nonneg (div_nonneg (by linarith) hrp.le) (hst.1 a)
  let C : V → V → ℝ := fun x y => ∑ w ∈ inN D x, resN2Cap D r α w y
  have hCge : ∀ x y, (r : ℝ) * (α x - α y) ≤ C x y :=
    fun x y => stationary_bwd_cap_identity hr hst x y
  let fA : V → V → V → V → ℝ := fun u v a c =>
    if D u v ∧ a = u ∧ c = v then min (α u) (α v) else 0
  let fN2 : V → V → V → V → ℝ := fun u v a c =>
    if D u v ∧ D a u ∧ c = v ∧ α v < α u then
      ((α u - α v) / C u v) * resN2Cap D r α a v
    else 0
  refine ⟨fA, fN2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Nonnegativity of `fA`.
    intro u v a c
    dsimp only [fA]
    split_ifs
    · exact le_min (hst.1 u) (hst.1 v)
    · exact le_refl 0
  · -- Nonnegativity of `fN2`.
    intro u v a c
    dsimp only [fN2]
    split_ifs with h
    · have hCpos : 0 < C u v := by
        have := hCge u v
        nlinarith [h.2.2.2]
      exact mul_nonneg (div_nonneg (by linarith [h.2.2.2]) hCpos.le) (hresN2_nn a v)
    · exact le_refl 0
  · -- Support of `fA`.
    intro u v a c hne
    dsimp only [fA] at hne
    split_ifs at hne with h
    · rcases h with ⟨huv, rfl, rfl⟩
      exact ⟨huv, huv, Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
  · -- Support of `fN2`.
    intro u v a c hne
    dsimp only [fN2] at hne
    split_ifs at hne with h
    · rcases h with ⟨huv, hau, rfl, _⟩
      refine ⟨huv, ?_, Or.inr ⟨hau, rfl⟩⟩
      refine mem_secondOutN.mpr ⟨?_, hnoTT a u c hau huv, u, hau, huv⟩
      rintro rfl
      exact isQFree_asymm (le_refl 2) hf2 hau huv
    · exact absurd rfl hne
  · -- Supply balance on every arc `D u v`.
    intro u v huv
    have hsumA : (∑ a, ∑ c, fA u v a c) = min (α u) (α v) := by
      dsimp only [fA]
      trans (∑ a, if a = u then min (α u) (α v) else 0)
      · refine sum_congr rfl fun a _ => ?_
        by_cases hau : a = u
        · subst hau
          simp only [↓reduceIte]
          trans (∑ c, if c = v then min (α a) (α v) else 0)
          · refine sum_congr rfl fun c _ => by simp [huv]
          · rw [sum_ite_eq']
            simp only [mem_univ, ↓reduceIte]
        · simp only [hau, ↓reduceIte]
          exact sum_eq_zero fun c _ => by simp only [false_and, and_false, ↓reduceIte]
      · rw [sum_ite_eq']
        simp only [mem_univ, ↓reduceIte]
    rw [hsumA]
    by_cases hlt : α v < α u
    · have hCpos : 0 < C u v := by
        have := hCge u v
        nlinarith
      have hsumN2 : (∑ a, ∑ c, fN2 u v a c) = α u - α v := by
        dsimp only [fN2]
        have hinner : ∀ a, (∑ c, if D u v ∧ D a u ∧ c = v ∧ α v < α u then
            ((α u - α v) / C u v) * resN2Cap D r α a v else 0) =
            if D a u then ((α u - α v) / C u v) * resN2Cap D r α a v else 0 := by
          intro a
          by_cases hau : D a u
          · trans (∑ c, if c = v then ((α u - α v) / C u v) * resN2Cap D r α a v else 0)
            · refine sum_congr rfl fun c _ => by simp [huv, hau, hlt]
            · rw [sum_ite_eq']
              simp only [mem_univ, ↓reduceIte, hau]
          · simp only [hau, ↓reduceIte]
            exact sum_eq_zero fun c _ => by
              split_ifs with h
              · exact False.elim h.2.1
              · rfl
        simp_rw [hinner]
        rw [← sum_filter]
        change ∑ a ∈ inN D u, ((α u - α v) / C u v) * resN2Cap D r α a v = _
        rw [← mul_sum]
        change ((α u - α v) / C u v) * C u v = α u - α v
        exact div_mul_cancel₀ _ hCpos.ne'
      rw [hsumN2, min_eq_right hlt.le]
      ring
    · have hsumN2 : (∑ a, ∑ c, fN2 u v a c) = 0 := by
        refine sum_eq_zero fun a _ => sum_eq_zero fun c _ => ?_
        dsimp only [fN2]
        simp [hlt]
      rw [hsumN2, add_zero, min_eq_left (not_lt.mp hlt)]
  · -- Arc capacity on every arc `D a c`.
    intro a c hac
    have hsumA : (∑ u, ∑ v, fA u v a c) = min (α a) (α c) := by
      dsimp only [fA]
      trans (∑ u, if a = u then min (α u) (α c) else 0)
      · refine sum_congr rfl fun u _ => ?_
        by_cases hau : a = u
        · subst hau
          simp only [↓reduceIte]
          trans (∑ v, if c = v then min (α a) (α c) else 0)
          · refine sum_congr rfl fun v _ => by
              by_cases hcv : c = v
              · subst hcv; simp [hac]
              · simp [hcv]
          · rw [sum_ite_eq]
            simp only [mem_univ, ↓reduceIte]
        · simp only [hau, ↓reduceIte]
          exact sum_eq_zero fun v _ => by simp only [false_and, and_false, ↓reduceIte]
      · rw [sum_ite_eq]
        simp only [mem_univ, ↓reduceIte]
    rw [hsumA]
    have harc : resArcCap D r α a c = α c := by
      unfold resArcCap
      have hdisj : inN D c \ inN D a = inN D c := by
        rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
        intro x hxc hxa
        exact hnoTT x a c (mem_inN.mp hxa) hac (mem_inN.mp hxc)
      rw [hdisj, hst.2.2 c, mul_div_cancel_left₀ _ hrne]
    rw [harc]
    exact min_le_right _ _
  · -- `N₂` capacity on every pair `c ∈ secondOutN D a`.
    intro a c _
    have hsumN2 : (∑ u, ∑ v, fN2 u v a c) =
        ∑ u ∈ outN D a ∩ inN D c,
          if α c < α u then ((α u - α c) / C u c) * resN2Cap D r α a c else 0 := by
      dsimp only [fN2]
      have hinner : ∀ u, (∑ v, if D u v ∧ D a u ∧ c = v ∧ α v < α u then
          ((α u - α v) / C u v) * resN2Cap D r α a v else 0) =
          if D a u ∧ D u c then
            if α c < α u then ((α u - α c) / C u c) * resN2Cap D r α a c else 0
          else 0 := by
        intro u
        by_cases huc : D a u ∧ D u c
        · rcases huc with ⟨hau, huc'⟩
          simp only [hau, huc', and_self, ↓reduceIte]
          trans (∑ v, if c = v then
              (if α c < α u then ((α u - α c) / C u c) * resN2Cap D r α a c else 0) else 0)
          · refine sum_congr rfl fun v _ => ?_
            by_cases hcv : c = v
            · subst hcv
              simp only [huc', true_and, ↓reduceIte]
            · simp only [hcv, false_and, and_false, ↓reduceIte]
          · rw [sum_ite_eq]
            simp only [mem_univ, ↓reduceIte]
        · simp only [huc, ↓reduceIte]
          refine sum_eq_zero fun v _ => ?_
          split_ifs with h
          · exact absurd ⟨h.2.1, h.2.2.1 ▸ h.1⟩ huc
          · rfl
      simp_rw [hinner]
      rw [← sum_filter]
      congr 1
      ext u
      simp [mem_inter, mem_outN, mem_inN]
    rw [hsumN2]
    have hterm : ∀ u ∈ outN D a ∩ inN D c,
        (if α c < α u then ((α u - α c) / C u c) * resN2Cap D r α a c else 0) ≤
        ((1 : ℝ) / (r : ℝ)) * resN2Cap D r α a c := by
      intro u _
      split_ifs with hlt
      · have hCge' := hCge u c
        have hCpos : 0 < C u c := by nlinarith
        have hfrac : (α u - α c) / C u c ≤ (1 : ℝ) / (r : ℝ) := by
          rw [div_le_div_iff₀ hCpos hrp]
          linarith
        exact mul_le_mul_of_nonneg_right hfrac (hresN2_nn a c)
      · exact mul_nonneg (div_nonneg zero_le_one hrp.le) (hresN2_nn a c)
    calc
      ∑ u ∈ outN D a ∩ inN D c,
          (if α c < α u then ((α u - α c) / C u c) * resN2Cap D r α a c else 0)
          ≤ ∑ _u ∈ outN D a ∩ inN D c, ((1 : ℝ) / (r : ℝ)) * resN2Cap D r α a c :=
            sum_le_sum hterm
      _ = (((outN D a ∩ inN D c).card : ℝ) / (r : ℝ)) * resN2Cap D r α a c := by
            rw [sum_const, nsmul_eq_mul]
            ring
      _ ≤ 1 * resN2Cap D r α a c := by
            have hle : ((outN D a ∩ inN D c).card : ℝ) / (r : ℝ) ≤ 1 := by
              rw [div_le_one hrp]
              have : (outN D a ∩ inN D c).card ≤ r := by
                rw [← hreg a]; exact card_le_card inter_subset_left
              exact_mod_cast this
            exact mul_le_mul_of_nonneg_right hle (hresN2_nn a c)
      _ = resN2Cap D r α a c := one_mul _

end ResidualFlowReduction

/-! ## Section 5: Eulerian Step-1 Core (`EulerianQ` → Conjecture 6.15 → Conjecture 6.16)
    and Ai–Gerke–Gutin Transitive-Triangle Identity -/

section EulerianCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **3-Line Jensen Chain (`EulerianQ` → `EulerianGeomA` → Sullivan Conjecture 6.15):**
On every Eulerian digraph `D`, `EulerianQ D` (`∃ y > 0, A y ≤ diag(|N₂⁺|) y`) implies
`∑ v, d⁺(v) * log(|N₂⁺(v)| / d⁺(v)) ≥ 0` and hence `∑ v, |N₂⁺(v)| ≥ ∑ v, |N⁺(v)|`. -/
theorem eulerian_targetA_of_eulerianQ {D : V → V → Prop} [DecidableRel D]
    (heul : IsEulerian D) (hQ : EulerianQ D) :
    EulerianTargetA D := by
  obtain ⟨y, hypos, hQy⟩ := hQ
  -- For every vertex `u` with `d⁺(u) > 0`, `|N₂⁺(u)| > 0` and by `log t ≤ t - 1`:
  -- `∑_{v ∈ outN D u} (log y_v - log y_u) ≤ d⁺(u) * (|N₂⁺(u)| / d⁺(u) - 1) = |N₂⁺(u)| - d⁺(u)`.
  have hpt : ∀ u : V,
      (∑ v ∈ outN D u, (Real.log (y v) - Real.log (y u))) ≤
      ((secondOutN D u).card : ℝ) - ((outN D u).card : ℝ) := by
    intro u
    by_cases h0 : (outN D u).card = 0
    · rw [Finset.card_eq_zero.mp h0]
      simp [Nat.cast_nonneg]
    · have hdp : (0 : ℝ) < ((outN D u).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hlog_step : ∀ v ∈ outN D u,
          Real.log (y v) - Real.log (y u) ≤ y v / y u - 1 := by
        intro v _
        have h := Real.log_le_sub_one_of_pos (div_pos (hypos v) (hypos u))
        rwa [Real.log_div (hypos v).ne' (hypos u).ne'] at h
      calc
        ∑ v ∈ outN D u, (Real.log (y v) - Real.log (y u))
            ≤ ∑ v ∈ outN D u, (y v / y u - 1) := sum_le_sum hlog_step
        _ = (∑ v ∈ outN D u, y v) / y u - ((outN D u).card : ℝ) := by
              rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (((secondOutN D u).card : ℝ) * y u) / y u - ((outN D u).card : ℝ) := by
              have hdiv := div_le_div_of_nonneg_right (hQy u) (hypos u).le
              linarith
        _ = ((secondOutN D u).card : ℝ) - ((outN D u).card : ℝ) := by
              rw [mul_div_cancel_right₀ _ (hypos u).ne']
  have hsum := sum_le_sum fun u (_ : u ∈ univ) => hpt u
  -- On any Eulerian digraph, `∑ u, ∑ v ∈ outN D u, (log y_v - log y_u) = 0`!
  have htel : (∑ u, ∑ v ∈ outN D u, (Real.log (y v) - Real.log (y u))) = 0 := by
    simp only [sum_sub_distrib]
    have h1 : (∑ u, ∑ v ∈ outN D u, Real.log (y v)) =
        ∑ v, ((inN D v).card : ℝ) * Real.log (y v) := by
      simp only [outN, inN, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h2 : (∑ u, ∑ _v ∈ outN D u, Real.log (y u)) =
        ∑ u, ((outN D u).card : ℝ) * Real.log (y u) := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_const, nsmul_eq_mul]
    rw [h1, h2]
    have heul' : ∀ v, (inN D v).card = (outN D v).card := fun v => (heul v).symm
    simp_rw [heul']
    exact sub_self _
  rw [htel, sum_sub_distrib] at hsum
  unfold EulerianTargetA
  have hreal : (∑ v, ((outN D v).card : ℝ)) ≤ ∑ v, ((secondOutN D v).card : ℝ) := by linarith
  exact_mod_cast hreal

/-- **2-Line Bridge from Sullivan Conjecture 6.15 to Thomassé–Král' Conjecture 6.16:**
On any nonempty 3-free Eulerian digraph `D`, `EulerianTargetA D` implies `3 * |A(D)| + n ≤ n²`. -/
theorem thomasse_kral_of_eulerianTargetA [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (heul : IsEulerian D) (hTA : EulerianTargetA D) :
    3 * (∑ v, (outN D v).card) + Fintype.card V ≤ Fintype.card V * Fintype.card V := by
  have h4 : ∀ v, 1 + 2 * (outN D v).card + (secondOutN D v).card ≤ Fintype.card V := by
    intro v
    have hv := card_four_layers_le_of_isQFree3 hf v
    rw [← heul v] at hv
    omega
  have hsum : ∑ v, (1 + 2 * (outN D v).card + (secondOutN D v).card) ≤
      ∑ _v : V, Fintype.card V := sum_le_sum fun v _ => h4 v
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, ← mul_sum] at hsum
  unfold EulerianTargetA at hTA
  omega

/-- Number of transitive triangles `(u → v → w, u → w)` in `D`. -/
def transitiveTriangleCount (D : V → V → Prop) [DecidableRel D] : ℕ :=
  ∑ u, ∑ v ∈ outN D u, (outN D v ∩ outN D u).card

/-- **Ai–Gerke–Gutin–Wang–Yeo–Zhou Theorem 6 (`arXiv:2306.03493v2`):**
For every oriented (`2`-free) digraph `D`,
`∑ u, d⁺(u) * d⁻(u) ≤ tt(D) + ∑ u, d⁺(u) * |N₂⁺(u)|`.
In particular, whenever `tt(D) < |A(D)|`, some vertex has `|N₂⁺(u)| ≥ d⁻(u)` (Sullivan vertex). -/
theorem transitiveTriangle_degree_bound {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2) :
    ∑ u, (outN D u).card * (inN D u).card ≤
      transitiveTriangleCount D + ∑ u, (outN D u).card * (secondOutN D u).card := by
  -- For each `u` and `v ∈ outN D u`, every `w ∈ outN D v` lies in `(outN v ∩ outN u) ⊔ (outN v ∩ secondOutN u)`.
  have hrow : ∀ u : V,
      ∑ v ∈ outN D u, (outN D v).card ≤
        (∑ v ∈ outN D u, (outN D v ∩ outN D u).card) +
        (outN D u).card * (secondOutN D u).card := by
    intro u
    have hsplit : ∀ v ∈ outN D u,
        (outN D v).card = (outN D v ∩ outN D u).card + (outN D v ∩ secondOutN D u).card := by
      intro v hv
      have hdisj : Disjoint (outN D v ∩ outN D u) (outN D v ∩ secondOutN D u) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact (mem_secondOutN.mp (mem_inter.mp h2).2).2.1 (mem_outN.mp (mem_inter.mp h1).2)
      rw [← card_union_of_disjoint hdisj]
      congr 1
      ext w
      simp only [mem_union, mem_inter, mem_outN, mem_secondOutN]
      constructor
      · intro hvw
        by_cases huw : D u w
        · exact Or.inl ⟨hvw, huw⟩
        · refine Or.inr ⟨hvw, ?_, huw, v, mem_outN.mp hv, hvw⟩
          rintro rfl
          exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hv) hvw
      · rintro (⟨hvw, _⟩ | ⟨hvw, _⟩) <;> exact hvw
    rw [sum_congr rfl hsplit, sum_add_distrib]
    refine Nat.add_le_add_left ?_ _
    calc
      ∑ v ∈ outN D u, (outN D v ∩ secondOutN D u).card
          ≤ ∑ _v ∈ outN D u, (secondOutN D u).card :=
            sum_le_sum fun v _ => card_le_card inter_subset_right
      _ = (outN D u).card * (secondOutN D u).card := by rw [sum_const, smul_eq_mul]
  have hsum := sum_le_sum fun u (_ : u ∈ univ) => hrow u
  rw [sum_add_distrib] at hsum
  have hlhs : (∑ u, ∑ v ∈ outN D u, (outN D v).card) =
      ∑ v, (outN D v).card * (inN D v).card := by
    simp only [outN, inN, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  rw [hlhs] at hsum
  exact hsum

/-- **Theorem 4.4 (`TTF-Q`, 10-line closure for ALL transitive-triangle-free oriented digraphs):**
If `D` is oriented (`2`-free), transitive-triangle-free, and sinkless (`∀ u, 0 < d⁺(u)`),
then `y v := (outN D v).card` witnesses `EulerianQ D` (`ρ(diag(|N₂⁺|⁻¹) A) ≤ 1`),
even without Eulerianity or regularity! -/
theorem eulerianQ_of_noTransitiveTriangle {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (hpos : ∀ u, 0 < (outN D u).card)
    (hnoTT : ∀ a b c, D a b → D b c → ¬ D a c) :
    EulerianQ D := by
  refine ⟨fun v => ((outN D v).card : ℝ), fun v => by dsimp only; exact_mod_cast hpos v, fun u => ?_⟩
  have hnat : ∑ v ∈ outN D u, (outN D v).card ≤ (secondOutN D u).card * (outN D u).card := by
    have hstep : ∀ v ∈ outN D u, (outN D v).card ≤ (secondOutN D u).card := by
      intro v hv
      refine card_le_card fun w hw => ?_
      have huv : D u v := mem_outN.mp hv
      have hvw : D v w := mem_outN.mp hw
      refine mem_secondOutN.mpr ⟨?_, hnoTT u v w huv hvw, v, huv, hvw⟩
      rintro rfl
      exact isQFree_asymm (le_refl 2) hf2 huv hvw
    calc
      ∑ v ∈ outN D u, (outN D v).card
          ≤ ∑ _v ∈ outN D u, (secondOutN D u).card := sum_le_sum hstep
      _ = (outN D u).card * (secondOutN D u).card := by rw [sum_const, smul_eq_mul]
      _ = (secondOutN D u).card * (outN D u).card := mul_comm _ _
  dsimp only
  exact_mod_cast hnat

/-- **Unconditional Sullivan Conjecture 6.15 for ALL Transitive-Triangle-Free Eulerian Digraphs**
(arbitrary irregular degrees, zero regularity required!). -/
theorem eulerianTargetA_of_noTransitiveTriangle {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (heul : IsEulerian D)
    (hnoTT : ∀ a b c, D a b → D b c → ¬ D a c) :
    EulerianTargetA D := by
  -- Isolated vertices (`d⁺(u) = 0`) contribute `0` to both sides; on positive-degree vertices
  -- apply `y v = max 1 d⁺(v)` directly so `y v > 0` everywhere!
  refine eulerian_targetA_of_eulerianQ heul ?_
  refine ⟨fun v => ((max 1 (outN D v).card : ℕ) : ℝ),
    fun v => by dsimp only; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _), fun u => ?_⟩
  by_cases h0 : (outN D u).card = 0
  · rw [Finset.card_eq_zero.mp h0, sum_empty]
    positivity
  · have hupos : 0 < (outN D u).card := Nat.pos_of_ne_zero h0
    have hnat : ∑ v ∈ outN D u, max 1 (outN D v).card ≤
        (secondOutN D u).card * max 1 (outN D u).card := by
      have hstep : ∀ v ∈ outN D u, max 1 (outN D v).card ≤ (secondOutN D u).card := by
        intro v hv
        have huv : D u v := mem_outN.mp hv
        have hvpos : 0 < (outN D v).card := by
          rw [heul v]
          exact Finset.card_pos.mpr ⟨u, mem_inN.mpr huv⟩
        rw [max_eq_right hvpos]
        refine card_le_card fun w hw => ?_
        have hvw : D v w := mem_outN.mp hw
        refine mem_secondOutN.mpr ⟨?_, hnoTT u v w huv hvw, v, huv, hvw⟩
        rintro rfl
        exact isQFree_asymm (le_refl 2) hf2 huv hvw
      rw [max_eq_right hupos]
      calc
        ∑ v ∈ outN D u, max 1 (outN D v).card
            ≤ ∑ _v ∈ outN D u, (secondOutN D u).card := sum_le_sum hstep
        _ = (outN D u).card * (secondOutN D u).card := by rw [sum_const, smul_eq_mul]
        _ = (secondOutN D u).card * (outN D u).card := mul_comm _ _
    dsimp only
    exact_mod_cast hnat

/-- Support of `M + MA + AM` for an arc set `S : Finset (V × V)`. -/
def suppThin (D : V → V → Prop) [DecidableRel D] (S : Finset (V × V)) : Finset (V × V) :=
  univ.filter fun p =>
    p ∈ S ∨ (∃ v, (p.1, v) ∈ S ∧ D v p.2) ∨ (∃ u, D p.1 u ∧ (u, p.2) ∈ S)

/-- Support of `M + M²` for an arc set `S : Finset (V × V)`. -/
def suppSq (S : Finset (V × V)) : Finset (V × V) :=
  univ.filter fun p => p ∈ S ∨ (∃ b, (p.1, b) ∈ S ∧ (b, p.2) ∈ S)

/-- **Theorem 5.4(iii) (All-Biclique Closure of `sym_2path` Boolean Dual in ALL Eulerian Digraphs):**
For every finite Eulerian oriented digraph `D` and every biclique `S = X ×ˢ Y ⊆ A(D)`,
`|supp(M + M²)| + |supp(M + MA + AM)| ≥ 4 |S|` (and `|supp(M + MA + AM)| ≥ 3 |S| ≥ 2 |S|`). -/
theorem sym2path_bool_biclique_of_eulerian {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (heul : IsEulerian D)
    (X Y : Finset V) (hXY : ∀ x ∈ X, ∀ y ∈ Y, D x y) :
    4 * (X ×ˢ Y).card ≤ (suppSq (X ×ˢ Y)).card + (suppThin D (X ×ˢ Y)).card := by
  have hdisjXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    exact isQFree_irrefl (by omega) hf2 v (hXY v hvX v hvY)
  have hSq : (X ×ˢ Y).card ≤ (suppSq (X ×ˢ Y)).card :=
    card_le_card fun p hp => mem_filter.mpr ⟨mem_univ p, Or.inl hp⟩
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · simp
  -- External boundary `b⁺(Y) = |outN(Y) \ Y| ≥ |X|` by Eulerian cut-balance on `Y`!
  let bOutY : Finset V := Y.biUnion (outN D) \ Y
  let bInX : Finset V := X.biUnion (inN D) \ X
  have hbY : X.card ≤ bOutY.card := by
    have hcut : ∑ y ∈ Y, (outN D y \ Y).card = ∑ y ∈ Y, (inN D y \ Y).card := by
      have htot : ∑ y ∈ Y, (outN D y).card = ∑ y ∈ Y, (inN D y).card :=
        sum_congr rfl fun y _ => heul y
      have hint : ∑ y ∈ Y, (outN D y ∩ Y).card = ∑ y ∈ Y, (inN D y ∩ Y).card := by
        have hL : ∑ y ∈ Y, (outN D y ∩ Y).card = ∑ y ∈ Y, ∑ z ∈ Y, if D y z then 1 else 0 := by
          refine sum_congr rfl fun y _ => ?_
          rw [← sum_filter]
          have : Y.filter (fun z => D y z) = outN D y ∩ Y := by
            ext z; simp [mem_inter, mem_outN, and_comm]
          rw [this, sum_const, smul_eq_mul, mul_one]
        have hR : ∑ y ∈ Y, (inN D y ∩ Y).card = ∑ y ∈ Y, ∑ z ∈ Y, if D z y then 1 else 0 := by
          refine sum_congr rfl fun y _ => ?_
          rw [← sum_filter]
          have : Y.filter (fun z => D z y) = inN D y ∩ Y := by
            ext z; simp [mem_inter, mem_inN, and_comm]
          rw [this, sum_const, smul_eq_mul, mul_one]
        rw [hL, hR, sum_comm]
      have h1 : (∑ y ∈ Y, (outN D y \ Y).card) + (∑ y ∈ Y, (outN D y ∩ Y).card) =
          ∑ y ∈ Y, (outN D y).card := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun y _ => card_sdiff_add_card_inter (outN D y) Y
      have h2 : (∑ y ∈ Y, (inN D y \ Y).card) + (∑ y ∈ Y, (inN D y ∩ Y).card) =
          ∑ y ∈ Y, (inN D y).card := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun y _ => card_sdiff_add_card_inter (inN D y) Y
      omega
    have hlo : Y.card * X.card ≤ ∑ y ∈ Y, (inN D y \ Y).card := by
      calc
        Y.card * X.card = ∑ _y ∈ Y, X.card := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ Y, (inN D y \ Y).card := sum_le_sum fun y hy => card_le_card fun x hx =>
              mem_sdiff.mpr ⟨mem_inN.mpr (hXY x hx y hy),
                Finset.disjoint_left.mp hdisjXY hx⟩
    have hhi : ∑ y ∈ Y, (outN D y \ Y).card ≤ Y.card * bOutY.card := by
      calc
        ∑ y ∈ Y, (outN D y \ Y).card ≤ ∑ _y ∈ Y, bOutY.card :=
            sum_le_sum fun y hy => card_le_card fun z hz =>
              mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨y, hy, (mem_sdiff.mp hz).1⟩, (mem_sdiff.mp hz).2⟩
        _ = Y.card * bOutY.card := by rw [sum_const, smul_eq_mul]
    exact Nat.le_of_mul_le_mul_left (by omega : Y.card * X.card ≤ Y.card * bOutY.card)
      (Finset.card_pos.mpr hYne)
  -- Symmetrically, `b⁻(X) = |inN(X) \ X| ≥ |Y|`!
  have hbX : Y.card ≤ bInX.card := by
    have hcut : ∑ x ∈ X, (inN D x \ X).card = ∑ x ∈ X, (outN D x \ X).card := by
      have htot : ∑ x ∈ X, (inN D x).card = ∑ x ∈ X, (outN D x).card :=
        sum_congr rfl fun x _ => (heul x).symm
      have hint : ∑ x ∈ X, (inN D x ∩ X).card = ∑ x ∈ X, (outN D x ∩ X).card := by
        have hL : ∑ x ∈ X, (inN D x ∩ X).card = ∑ x ∈ X, ∑ z ∈ X, if D z x then 1 else 0 := by
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_filter]
          have : X.filter (fun z => D z x) = inN D x ∩ X := by
            ext z; simp [mem_inter, mem_inN, and_comm]
          rw [this, sum_const, smul_eq_mul, mul_one]
        have hR : ∑ x ∈ X, (outN D x ∩ X).card = ∑ x ∈ X, ∑ z ∈ X, if D x z then 1 else 0 := by
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_filter]
          have : X.filter (fun z => D x z) = outN D x ∩ X := by
            ext z; simp [mem_inter, mem_outN, and_comm]
          rw [this, sum_const, smul_eq_mul, mul_one]
        rw [hL, hR, sum_comm]
      have h1 : (∑ x ∈ X, (inN D x \ X).card) + (∑ x ∈ X, (inN D x ∩ X).card) =
          ∑ x ∈ X, (inN D x).card := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => card_sdiff_add_card_inter (inN D x) X
      have h2 : (∑ x ∈ X, (outN D x \ X).card) + (∑ x ∈ X, (outN D x ∩ X).card) =
          ∑ x ∈ X, (outN D x).card := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => card_sdiff_add_card_inter (outN D x) X
      omega
    have hlo : X.card * Y.card ≤ ∑ x ∈ X, (outN D x \ X).card := by
      calc
        X.card * Y.card = ∑ _x ∈ X, Y.card := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ X, (outN D x \ X).card := sum_le_sum fun x hx => card_le_card fun y hy =>
              mem_sdiff.mpr ⟨mem_outN.mpr (hXY x hx y hy),
                Finset.disjoint_right.mp hdisjXY hy⟩
    have hhi : ∑ x ∈ X, (inN D x \ X).card ≤ X.card * bInX.card := by
      calc
        ∑ x ∈ X, (inN D x \ X).card ≤ ∑ _x ∈ X, bInX.card :=
            sum_le_sum fun x hx => card_le_card fun z hz =>
              mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x, hx, (mem_sdiff.mp hz).1⟩, (mem_sdiff.mp hz).2⟩
        _ = X.card * bInX.card := by rw [sum_const, smul_eq_mul]
    exact Nat.le_of_mul_le_mul_left (by omega : X.card * Y.card ≤ X.card * bInX.card)
      (Finset.card_pos.mpr hXne)
  -- The three product blocks `X ×ˢ Y`, `X ×ˢ bOutY`, and `bInX ×ˢ Y` are pairwise disjoint
  -- and contained in `suppThin D (X ×ˢ Y)`!
  have hd1 : Disjoint (X ×ˢ Y) (X ×ˢ bOutY) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (mem_sdiff.mp (mem_product.mp h2).2).2 (mem_product.mp h1).2
  have hd2 : Disjoint ((X ×ˢ Y) ∪ (X ×ˢ bOutY)) (bInX ×ˢ Y) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hnotX : p.1 ∉ X := (mem_sdiff.mp (mem_product.mp h2).1).2
    rcases mem_union.mp h1 with ha | hb
    · exact hnotX (mem_product.mp ha).1
    · exact hnotX (mem_product.mp hb).1
  have hsub : ((X ×ˢ Y) ∪ (X ×ˢ bOutY)) ∪ (bInX ×ˢ Y) ⊆ suppThin D (X ×ˢ Y) := by
    intro p hp
    refine mem_filter.mpr ⟨mem_univ p, ?_⟩
    rcases mem_union.mp hp with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · exact Or.inl h1
      · obtain ⟨hpX, hpB⟩ := mem_product.mp h2
        obtain ⟨y, hyY, hyOut⟩ := mem_biUnion.mp (mem_sdiff.mp hpB).1
        exact Or.inr (Or.inl ⟨y, mem_product.mpr ⟨hpX, hyY⟩, mem_outN.mp hyOut⟩)
    · obtain ⟨hpB, hpY⟩ := mem_product.mp h3
      obtain ⟨x, hxX, hxIn⟩ := mem_biUnion.mp (mem_sdiff.mp hpB).1
      exact Or.inr (Or.inr ⟨x, mem_inN.mp hxIn, mem_product.mpr ⟨hxX, hpY⟩⟩)
  have hThin := card_le_card hsub
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1,
    card_product, card_product, card_product] at hThin
  rw [card_product] at hSq ⊢
  -- AM–GM on integers: `2 * (|X| * |Y|) ≤ |X| * |X| + |Y| * |Y|`!
  have hamgm : 2 * (X.card * Y.card) ≤ X.card * X.card + Y.card * Y.card := by
    have hsq : 0 ≤ ((X.card : ℤ) - (Y.card : ℤ)) ^ 2 := sq_nonneg _
    have hint : (2 : ℤ) * ((X.card : ℤ) * (Y.card : ℤ)) ≤
        (X.card : ℤ) * (X.card : ℤ) + (Y.card : ℤ) * (Y.card : ℤ) := by nlinarith
    exact_mod_cast hint
  have hmul1 : X.card * X.card ≤ X.card * bOutY.card := Nat.mul_le_mul_left _ hbY
  have hmul2 : Y.card * Y.card ≤ bInX.card * Y.card := Nat.mul_le_mul_right _ hbX
  omega

/-- Asymmetric degree balance `δ(v) = d⁺(v) - d⁻(v)`. -/
def degBalance (D : V → V → Prop) [DecidableRel D] (v : V) : ℤ :=
  ((outN D v).card : ℤ) - ((inN D v).card : ℤ)

/-- Symmetric convex V-potential `ψ(δ) = |δ - 1/2| - 1/2 = if δ ≥ 1 then δ - 1 else -δ`. -/
def thomasseVPot (δ : ℤ) : ℤ :=
  if 1 ≤ δ then δ - 1 else -δ

/-- Thomassé's functional `Φ_Th(D) = ∑_v |δ(v)| + |N₂(D)| - |A(D)| - |{v : δ(v) > 0}|`. -/
def thomassePhi (D : V → V → Prop) [DecidableRel D] : ℤ :=
  (∑ v, |degBalance D v|) + (∑ v, ((secondOutN D v).card : ℤ)) -
    (∑ v, ((outN D v).card : ℤ)) - ((univ.filter fun v => 0 < degBalance D v).card : ℤ)

/-- **Theorem 5.5(0) (Exact Convex V-Potential Identity for Thomassé Conjecture 6.35):**
`Φ_Th(D) = ∑_v ψ(δ(v)) + |N₂(D)| - |A(D)|`. -/
theorem thomassePhi_eq_vpot (D : V → V → Prop) [DecidableRel D] :
    thomassePhi D = (∑ v, thomasseVPot (degBalance D v)) +
      (∑ v, ((secondOutN D v).card : ℤ)) - (∑ v, ((outN D v).card : ℤ)) := by
  unfold thomassePhi
  have hcard : ((univ.filter fun v => 0 < degBalance D v).card : ℤ) =
      ∑ v, if 1 ≤ degBalance D v then (1 : ℤ) else 0 := by
    have hfilt : (univ.filter fun v => 0 < degBalance D v) =
        (univ.filter fun v => 1 ≤ degBalance D v) := by
      ext v; simp; omega
    rw [hfilt, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]
  have hsum : (∑ v, |degBalance D v|) - (∑ v, if 1 ≤ degBalance D v then (1 : ℤ) else 0) =
      ∑ v, thomasseVPot (degBalance D v) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    unfold thomasseVPot
    by_cases h1 : 1 ≤ degBalance D v
    · simp only [h1, ↓reduceIte, abs_of_nonneg (by omega : 0 ≤ degBalance D v)]
    · simp only [h1, ↓reduceIte, abs_of_nonpos (by omega : degBalance D v ≤ 0), sub_zero]
  linarith

/-- Deleting a single arc `(u₀ → v₀)` from `D` creates at most one new pair in `N₂`
(namely `(u₀, v₀)` itself, and ONLY if `outN D u₀ ∩ inN D v₀` is nonempty!). -/
lemma secondOutN_delArc_card_le {D : V → V → Prop} [DecidableRel D] {u₀ v₀ : V} :
    let D' : V → V → Prop := fun x y => D x y ∧ ¬ (x = u₀ ∧ y = v₀)
    (∑ v, ((secondOutN D' v).card : ℤ)) ≤ (∑ v, ((secondOutN D v).card : ℤ)) +
      if (outN D u₀ ∩ inN D v₀).Nonempty then 1 else 0 := by
  intro D'
  have hsub : ∀ v, v ≠ u₀ → secondOutN D' v ⊆ secondOutN D v := by
    intro v hne w hw
    obtain ⟨hwne, hno, b, hvb, hbw⟩ := mem_secondOutN.mp hw
    refine mem_secondOutN.mpr ⟨hwne, ?_, b, hvb.1, hbw.1⟩
    intro hvw
    exact hno ⟨hvw, fun h => hne h.1⟩
  have hu₀ : secondOutN D' u₀ ⊆
      secondOutN D u₀ ∪ (if (outN D u₀ ∩ inN D v₀).Nonempty then {v₀} else ∅) := by
    intro w hw
    obtain ⟨hwne, hno, b, hub, hbw⟩ := mem_secondOutN.mp hw
    by_cases hwu : w = v₀
    · subst hwu
      refine mem_union_right _ ?_
      have hne : (outN D u₀ ∩ inN D w).Nonempty :=
        ⟨b, mem_inter.mpr ⟨mem_outN.mpr hub.1, mem_inN.mpr hbw.1⟩⟩
      simp [hne]
    · refine mem_union_left _ (mem_secondOutN.mpr ⟨hwne, ?_, b, hub.1, hbw.1⟩)
      intro huw
      exact hno ⟨huw, fun h => hwu h.2⟩
  have hle_u₀ : ((secondOutN D' u₀).card : ℤ) ≤ ((secondOutN D u₀).card : ℤ) +
      if (outN D u₀ ∩ inN D v₀).Nonempty then 1 else 0 := by
    have hc := card_le_card hu₀
    have hc2 := hc.trans (card_union_le _ _)
    have hc3 : (if (outN D u₀ ∩ inN D v₀).Nonempty then ({v₀} : Finset V) else ∅).card =
        if (outN D u₀ ∩ inN D v₀).Nonempty then 1 else 0 := by
      split_ifs <;> simp
    rw [hc3] at hc2
    exact_mod_cast hc2
  have hsum_split : (∑ v, ((secondOutN D' v).card : ℤ)) =
      ((secondOutN D' u₀).card : ℤ) + ∑ v ∈ univ.erase u₀, ((secondOutN D' v).card : ℤ) :=
    (add_sum_erase _ _ (mem_univ u₀)).symm
  have hsum_splitD : (∑ v, ((secondOutN D v).card : ℤ)) =
      ((secondOutN D u₀).card : ℤ) + ∑ v ∈ univ.erase u₀, ((secondOutN D v).card : ℤ) :=
    (add_sum_erase _ _ (mem_univ u₀)).symm
  have herase : ∑ v ∈ univ.erase u₀, ((secondOutN D' v).card : ℤ) ≤
      ∑ v ∈ univ.erase u₀, ((secondOutN D v).card : ℤ) :=
    sum_le_sum fun v hv => by exact_mod_cast card_le_card (hsub v (mem_erase.mp hv).1)
  linarith

/-- **Theorem 5.5(i) (No `V_{\ge 2} \to V_{\le -1}` Arcs in an Arc-Minimal Counterexample to
Thomassé Conjecture 6.35):** If `D` is oriented (`2`-free) with `Φ_Th(D) < 0` and deleting
any single arc `(u₀ → v₀)` gives `0 ≤ Φ_Th(D')`, then no arc goes from `δ(u₀) ≥ 2` to `δ(v₀) ≤ -1`. -/
theorem thomasse_arcMinimal_no_high_to_low {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (hneg : thomassePhi D < 0)
    (hmin : ∀ u₀ v₀, D u₀ v₀ →
      0 ≤ thomassePhi (fun x y => D x y ∧ ¬ (x = u₀ ∧ y = v₀)))
    {u₀ v₀ : V} (huv : D u₀ v₀) (hu : 2 ≤ degBalance D u₀) (hv : degBalance D v₀ ≤ -1) :
    False := by
  let D' : V → V → Prop := fun x y => D x y ∧ ¬ (x = u₀ ∧ y = v₀)
  have hne : u₀ ≠ v₀ := fun h => isQFree_irrefl (by omega) hf2 u₀ (h ▸ huv)
  have hout : ∀ x, (outN D' x).card = (outN D x).card - if x = u₀ then 1 else 0 := by
    intro x
    by_cases hx : x = u₀
    · subst hx
      have heq : outN D' x = (outN D x).erase v₀ := by
        ext y; simp [outN, D', and_comm]
      rw [heq, card_erase_of_mem (mem_outN.mpr huv)]
      simp only [↓reduceIte]
    · have heq : outN D' x = outN D x := by
        ext y; simp [outN, D', hx]
      rw [heq]
      simp only [hx, ↓reduceIte, Nat.sub_zero]
  have hin : ∀ x, (inN D' x).card = (inN D x).card - if x = v₀ then 1 else 0 := by
    intro x
    by_cases hx : x = v₀
    · subst hx
      have heq : inN D' x = (inN D x).erase u₀ := by
        ext y; simp [inN, D', and_comm]
      rw [heq, card_erase_of_mem (mem_inN.mpr huv)]
      simp only [↓reduceIte]
    · have heq : inN D' x = inN D x := by
        ext y; simp [inN, D', hx]
      rw [heq]
      simp only [hx, ↓reduceIte, Nat.sub_zero]
  have hbal : ∀ x, degBalance D' x =
      degBalance D x - (if x = u₀ then 1 else 0) + (if x = v₀ then 1 else 0) := by
    intro x
    unfold degBalance
    rw [hout x, hin x]
    have h1 : (if x = u₀ then 1 else 0) ≤ (outN D x).card := by
      split_ifs with hx
      · subst hx; exact Finset.card_pos.mpr ⟨v₀, mem_outN.mpr huv⟩
      · exact Nat.zero_le _
    have h2 : (if x = v₀ then 1 else 0) ≤ (inN D x).card := by
      split_ifs with hx
      · subst hx; exact Finset.card_pos.mpr ⟨u₀, mem_inN.mpr huv⟩
      · exact Nat.zero_le _
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    split_ifs <;> simp <;> omega
  have harcs : (∑ x, ((outN D' x).card : ℤ)) = (∑ x, ((outN D x).card : ℤ)) - 1 := by
    have hpt : ∀ x, ((outN D' x).card : ℤ) =
        ((outN D x).card : ℤ) - if x = u₀ then 1 else 0 := by
      intro x
      rw [hout x]
      have h1 : (if x = u₀ then 1 else 0) ≤ (outN D x).card := by
        split_ifs with hx
        · subst hx; exact Finset.card_pos.mpr ⟨v₀, mem_outN.mpr huv⟩
        · exact Nat.zero_le _
      rw [Nat.cast_sub h1]
      split_ifs <;> simp
    simp_rw [hpt]
    simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  have hvpot_diff : (∑ x, thomasseVPot (degBalance D' x)) =
      (∑ x, thomasseVPot (degBalance D x)) - 2 := by
    have hpt : ∀ x, thomasseVPot (degBalance D' x) =
        thomasseVPot (degBalance D x) - (if x = u₀ then 1 else 0) - (if x = v₀ then 1 else 0) := by
      intro x
      rw [hbal x]
      unfold thomasseVPot
      by_cases hxu : x = u₀
      · subst hxu
        simp only [hne, ↓reduceIte, sub_zero, add_zero]
        split_ifs <;> omega
      · by_cases hxv : x = v₀
        · subst hxv
          simp only [hxu, ↓reduceIte, sub_zero]
          split_ifs <;> omega
        · simp only [hxu, hxv, ↓reduceIte, sub_zero, add_zero]
    simp_rw [hpt]
    simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  have hN2 := secondOutN_delArc_card_le (D := D) (u₀ := u₀) (v₀ := v₀)
  have hN2_le : (∑ v, ((secondOutN D' v).card : ℤ)) ≤ (∑ v, ((secondOutN D v).card : ℤ)) + 1 := by
    have : (if (outN D u₀ ∩ inN D v₀).Nonempty then (1 : ℤ) else 0) ≤ 1 := by
      split_ifs <;> omega
    linarith
  have hge := hmin u₀ v₀ huv
  rw [thomassePhi_eq_vpot] at hneg hge
  linarith

end EulerianCore

/-! ## Section 5.5: Gale Charge-Relay Bridges (`MF-1`, `MF-2`, `MF-TC(2)`) &
    Minimal-Violating-Subset Peeling -/

section GaleChargeRelay

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `MF-1` implies `MF-2` unconditionally on every finite digraph. -/
theorem mf2_of_mf1 {D : V → V → Prop} [DecidableRel D] (h1 : MF1 D) : MF2 D := by
  intro U
  have hU := h1 U
  have hdeg : ∑ u ∈ U, (outN D u ∩ U).card ≤ ∑ u ∈ U, (outN D u).card :=
    sum_le_sum fun u _ => card_le_card inter_subset_left
  rw [sum_add_distrib]
  omega

/-- `MF-2` implies Sullivan Conjecture 6.15 (`EulerianTargetA`) in 3 lines (at `U = univ`). -/
theorem eulerianTargetA_of_mf2 {D : V → V → Prop} [DecidableRel D] (h2 : MF2 D) :
    EulerianTargetA D := by
  have huniv := h2 univ
  simp only [inter_univ, sum_add_distrib] at huniv
  unfold EulerianTargetA
  omega

/-- `MF-1` implies Sullivan Conjecture 6.15 (`EulerianTargetA`). -/
theorem eulerianTargetA_of_mf1 {D : V → V → Prop} [DecidableRel D] (h1 : MF1 D) :
    EulerianTargetA D :=
  eulerianTargetA_of_mf2 (mf2_of_mf1 h1)

/-- `MF-TC(2)` implies `TargetC` in 4 lines (at `U = univ`). -/
theorem targetC_of_mfTC2 {D : V → V → Prop} [DecidableRel D] {r : ℕ} {α : V → ℝ}
    (hreg : IsOutRegular D r) (hst : IsStationary D r α) (hTC2 : MFTC2 D α) :
    TargetC D r α := by
  have huniv := hTC2 univ
  simp only [inter_univ] at huniv
  have hreg' : ∀ u, (outN D u).card = r := hreg
  simp_rw [hreg'] at huniv
  rw [← sum_mul, hst.2.1, one_mul] at huniv
  exact huniv

/-- **FULL LITERAL `CH(3)` CAPSTONE FROM `MF-TC(2)`:**
Proving the pure vertex-subset inequality `MFTC2 D α` on every finite `r`-out-regular
3-free digraph `D` and stationary `α` closes the Caccetta–Häggkvist Conjecture at `q = 3`. -/
theorem literal_CH3_of_mfTC2
    (hMF : ∀ (n r : ℕ) [NeZero n] (D : Fin n → Fin n → Prop) [DecidableRel D]
      (α : Fin n → ℝ), 0 < r → IsQFree D 3 → IsOutRegular D r → IsStationary D r α →
      MFTC2 D α)
    {G : CH.Digraph} {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (hsize : n ≤ 3 * r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_targetC
    (fun n r _ D _ α hr' hf' hreg' hst' =>
      targetC_of_mfTC2 hreg' hst' (hMF n r D α hr' hf' hreg' hst'))
    hn hr hloop hdeg hsize

/-- Deleting a vertex `v ∈ U` from an irreflexive digraph removes exactly
`d⁺_U(v) + d⁻_U(v)` internal arcs from `e_D(U)`. -/
lemma internal_edges_erase {D : V → V → Prop} [DecidableRel D]
    (hirr : ∀ x, ¬ D x x) {U : Finset V} {v : V} (hv : v ∈ U) :
    (∑ u ∈ U, (outN D u ∩ U).card) =
      (∑ u ∈ U.erase v, (outN D u ∩ U.erase v).card) +
      (outN D v ∩ U).card + (inN D v ∩ U).card := by
  rw [← add_sum_erase _ _ hv]
  have hsplit : ∀ u ∈ U.erase v,
      (outN D u ∩ U).card =
        (outN D u ∩ U.erase v).card + if D u v then 1 else 0 := by
    intro u _
    have heq : outN D u ∩ U.erase v = (outN D u ∩ U).erase v := by
      ext w; simp [mem_erase, mem_inter, and_left_comm]
    rw [heq]
    by_cases huv : D u v
    · have hmem : v ∈ outN D u ∩ U := mem_inter.mpr ⟨mem_outN.mpr huv, hv⟩
      have hcard := card_erase_add_one hmem
      simp only [huv, ↓reduceIte]
      omega
    · have hnot : v ∉ outN D u ∩ U := fun h => huv (mem_outN.mp (mem_inter.mp h).1)
      rw [erase_eq_of_notMem hnot]
      simp only [huv, ↓reduceIte, add_zero]
  rw [sum_congr rfl hsplit, sum_add_distrib]
  have hin : (∑ u ∈ U.erase v, if D u v then 1 else 0) = (inN D v ∩ U).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1
    ext u
    simp only [mem_filter, mem_erase, mem_inter, mem_inN]
    constructor
    · rintro ⟨⟨_, huU⟩, huv⟩; exact ⟨huv, huU⟩
    · rintro ⟨huv, huU⟩
      exact ⟨⟨fun h => hirr v (h ▸ huv), huU⟩, huv⟩
  rw [hin]
  omega

/-- Deleting a vertex `v ∈ U` from an irreflexive digraph drops weighted internal arcs
`w(E_D(U))` by exactly `α v * d⁺_U(v) + ∑ u ∈ inN D v ∩ U, α u`. -/
lemma weighted_internal_edges_erase {D : V → V → Prop} [DecidableRel D]
    (hirr : ∀ x, ¬ D x x) (α : V → ℝ) {U : Finset V} {v : V} (hv : v ∈ U) :
    (∑ u ∈ U, α u * ((outN D u ∩ U).card : ℝ)) =
      (∑ u ∈ U.erase v, α u * ((outN D u ∩ U.erase v).card : ℝ)) +
      α v * ((outN D v ∩ U).card : ℝ) + ∑ u ∈ inN D v ∩ U, α u := by
  rw [← add_sum_erase _ _ hv]
  have hsplit : ∀ u ∈ U.erase v,
      α u * ((outN D u ∩ U).card : ℝ) =
        α u * ((outN D u ∩ U.erase v).card : ℝ) + if D u v then α u else 0 := by
    intro u _
    have heq : outN D u ∩ U.erase v = (outN D u ∩ U).erase v := by
      ext w; simp [mem_erase, mem_inter, and_left_comm]
    rw [heq]
    by_cases huv : D u v
    · have hmem : v ∈ outN D u ∩ U := mem_inter.mpr ⟨mem_outN.mpr huv, hv⟩
      have hcard : (((outN D u ∩ U).erase v).card : ℝ) + 1 = ((outN D u ∩ U).card : ℝ) := by
        exact_mod_cast card_erase_add_one hmem
      simp only [huv, ↓reduceIte]
      rw [← hcard]
      ring
    · have hnot : v ∉ outN D u ∩ U := fun h => huv (mem_outN.mp (mem_inter.mp h).1)
      rw [erase_eq_of_notMem hnot]
      simp only [huv, ↓reduceIte, add_zero]
  rw [sum_congr rfl hsplit, sum_add_distrib]
  have hin : (∑ u ∈ U.erase v, if D u v then α u else 0) = ∑ u ∈ inN D v ∩ U, α u := by
    rw [← sum_filter]
    congr 1
    ext u
    simp only [mem_filter, mem_erase, mem_inter, mem_inN]
    constructor
    · rintro ⟨⟨_, huU⟩, huv⟩; exact ⟨huv, huU⟩
    · rintro ⟨huv, huU⟩
      exact ⟨⟨fun h => hirr v (h ▸ huv), huU⟩, huv⟩
  rw [hin]
  ring

/-- **Minimal-Subset Peeling for `MF-1`:** In any minimal subset `U ⊆ V` violating `MF-1`
on an irreflexive digraph `D`, every vertex `v ∈ U` has `|N₂⁺(v)| < d⁺_U(v) + d⁻_U(v)`. -/
theorem mf1_minimal_vertex_peeling {D : V → V → Prop} [DecidableRel D]
    (hirr : ∀ x, ¬ D x x) {U : Finset V}
    (hviol : ∑ u ∈ U, (secondOutN D u).card < ∑ u ∈ U, (outN D u ∩ U).card)
    (hmin : ∀ v ∈ U,
      ∑ u ∈ U.erase v, (outN D u ∩ U.erase v).card ≤ ∑ u ∈ U.erase v, (secondOutN D u).card)
    {v : V} (hv : v ∈ U) :
    (secondOutN D v).card < (outN D v ∩ U).card + (inN D v ∩ U).card := by
  have h1 := hmin v hv
  have h2 := internal_edges_erase hirr hv
  have h3 := add_sum_erase U (fun u => (secondOutN D u).card) hv
  omega

/-- **Minimal-Subset Peeling for `MF-2`:** In any minimal subset `U ⊆ V` violating `MF-2`
on an irreflexive digraph `D`, every vertex `v ∈ U` has
`d⁺(v) + |N₂⁺(v)| < 2 * (d⁺_U(v) + d⁻_U(v))`. -/
theorem mf2_minimal_vertex_peeling {D : V → V → Prop} [DecidableRel D]
    (hirr : ∀ x, ¬ D x x) {U : Finset V}
    (hviol : ∑ u ∈ U, ((outN D u).card + (secondOutN D u).card) <
      2 * ∑ u ∈ U, (outN D u ∩ U).card)
    (hmin : ∀ v ∈ U,
      2 * ∑ u ∈ U.erase v, (outN D u ∩ U.erase v).card ≤
        ∑ u ∈ U.erase v, ((outN D u).card + (secondOutN D u).card))
    {v : V} (hv : v ∈ U) :
    (outN D v).card + (secondOutN D v).card < 2 * ((outN D v ∩ U).card + (inN D v ∩ U).card) := by
  have h1 := hmin v hv
  have h2 := internal_edges_erase hirr hv
  have h3 := add_sum_erase U (fun u => (outN D u).card + (secondOutN D u).card) hv
  omega

/-- **Minimal-Subset Peeling for `MF-TC(2)`:** In any minimal subset `U ⊆ V` violating `MFTC2 D α`
on an irreflexive digraph `D`, every vertex `v ∈ U` has
`α v * (d⁻(v) + |N₂⁺(v)|) < 2 * (α v * d⁺_U(v) + ∑ u ∈ inN D v ∩ U, α u)`. -/
theorem mfTC2_minimal_vertex_peeling {D : V → V → Prop} [DecidableRel D]
    (hirr : ∀ x, ¬ D x x) {α : V → ℝ} {U : Finset V}
    (hviol : ∑ u ∈ U, α u * (((inN D u).card : ℝ) + ((secondOutN D u).card : ℝ)) <
      2 * ∑ u ∈ U, α u * ((outN D u ∩ U).card : ℝ))
    (hmin : ∀ v ∈ U,
      2 * ∑ u ∈ U.erase v, α u * ((outN D u ∩ U.erase v).card : ℝ) ≤
        ∑ u ∈ U.erase v, α u * (((inN D u).card : ℝ) + ((secondOutN D u).card : ℝ)))
    {v : V} (hv : v ∈ U) :
    α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ)) <
      2 * (α v * ((outN D v ∩ U).card : ℝ) + ∑ u ∈ inN D v ∩ U, α u) := by
  have h1 := hmin v hv
  have h2 := weighted_internal_edges_erase hirr α hv
  have h3 := add_sum_erase U
    (fun u => α u * (((inN D u).card : ℝ) + ((secondOutN D u).card : ℝ))) hv
  linarith

end GaleChargeRelay

end

/-! ## Section 6: Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.exists_stationary_of_outReg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_stationary_of_outReg

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.theoremJ_stationary_inDeg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms theoremJ_stationary_inDeg

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.literal_CH3_of_targetC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_CH3_of_targetC

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.resBwdTri_surplus_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resBwdTri_surplus_identity

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.literal_CH3_of_resBwdTri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_CH3_of_resBwdTri

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.theoremBWD_column_hall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theoremBWD_column_hall

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.resBwdTri_of_regular_noTransitiveTriangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resBwdTri_of_regular_noTransitiveTriangle

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.eulerian_targetA_of_eulerianQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerian_targetA_of_eulerianQ

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.thomasse_kral_of_eulerianTargetA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thomasse_kral_of_eulerianTargetA

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.transitiveTriangle_degree_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transitiveTriangle_degree_bound

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.eulerianQ_of_noTransitiveTriangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerianQ_of_noTransitiveTriangle

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.eulerianTargetA_of_noTransitiveTriangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerianTargetA_of_noTransitiveTriangle

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.sym2path_bool_biclique_of_eulerian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sym2path_bool_biclique_of_eulerian

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.thomassePhi_eq_vpot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thomassePhi_eq_vpot

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.thomasse_arcMinimal_no_high_to_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thomasse_arcMinimal_no_high_to_low

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.stationary_bwd_cap_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stationary_bwd_cap_identity

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.resBwdTri_tt_deficit_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resBwdTri_tt_deficit_bound

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.resBwdTri_of_noTransitiveTriangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resBwdTri_of_noTransitiveTriangle

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.literal_CH3_of_mfTC2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_CH3_of_mfTC2

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.eulerianTargetA_of_mf1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eulerianTargetA_of_mf1

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.mf1_minimal_vertex_peeling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mf1_minimal_vertex_peeling

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.mf2_minimal_vertex_peeling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mf2_minimal_vertex_peeling

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.mfTC2_minimal_vertex_peeling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mfTC2_minimal_vertex_peeling

end LeanCH.DirectCapstone.ResidualFlow
