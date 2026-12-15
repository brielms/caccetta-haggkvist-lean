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
2. **Step 2 (Full Literal `CH(3)`):** `BwdTriOnlyFeasible D r α` (un-subtracted full
   `bwd_tri_only` network, or `MFTC D r 3 α`, or `ResBwdTriFeasible` on `r`-regular
   digraphs) → `TargetC D r α` for all finite strongly connected `r`-out-regular 3-free
   digraphs `D`.
   *(Note: rigid non-regular `ResBwdTriFeasible` is refuted by a 61v 10-out-regular 3-free
   digraph `D_61^res`, whereas un-subtracted `BwdTriOnlyFeasible` clears `D_61^res` with
   `0.000000` shortfall and still implies `TargetC` → full literal `CH(3)` in 1 line.)*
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

/-- Feasibility of the full un-subtracted `bwd_tri_only` network (`BwdTriOnlyFeasible`):
every arc `(u → v)` routes full supply `2 * α u` using:
* `fA (u, v) (a, c)` to self (`a = u ∧ c = v`) or backward transitive-triangle companion
  (`D a u ∧ D a c ∧ c = v`), respecting full arc capacity `α c`;
* `fN2 (u, v) (a, c)` to forward `N₂` (`a = u ∧ D v c`) or backward `N₂` (`D a u ∧ c = v`),
  respecting full `N₂` capacity `α a`.
Avoids the rigid `f_BWD` subtraction (which fails non-regularly on `D_61^res`) while
implying `TargetC` → full literal `CH(3)` in 1 line. -/
def BwdTriOnlyFeasible (D : V → V → Prop) [DecidableRel D] (α : V → ℝ) : Prop :=
  ∃ (fA fN2 : V → V → V → V → ℝ),
    (∀ u v a c, 0 ≤ fA u v a c) ∧
    (∀ u v a c, 0 ≤ fN2 u v a c) ∧
    (∀ u v a c, fA u v a c ≠ 0 →
      D u v ∧ D a c ∧ ((a = u ∧ c = v) ∨ (D a u ∧ c = v))) ∧
    (∀ u v a c, fN2 u v a c ≠ 0 →
      D u v ∧ c ∈ secondOutN D a ∧ ((a = u ∧ D v c) ∨ (D a u ∧ c = v))) ∧
    (∀ u v, D u v →
      (∑ a, ∑ c, fA u v a c) + (∑ a, ∑ c, fN2 u v a c) = 2 * α u) ∧
    (∀ a c, D a c → (∑ u, ∑ v, fA u v a c) ≤ α c) ∧
    (∀ a c, c ∈ secondOutN D a → (∑ u, ∑ v, fN2 u v a c) ≤ α a)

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

/-- Weighted-Eulerian Gale capacity-`c` charge-relay condition (`MF-TC(c)`) for `TargetC`:
for every vertex subset `U ⊆ V`,
`∑ u ∈ U, α u * ((c - 2) * r + d⁻(u) + |N₂⁺(u)|) ≥ c * w(E_D(U))`.
Note: `c = 2` is refuted by an explicit 68v 10-out-regular 3-free SC digraph (`D_68`);
`c = 3` clears all tested non-regular 3-free witnesses and equals `TargetC` at `U = univ`. -/
def MFTC (D : V → V → Prop) [DecidableRel D] (r : ℕ) (c : ℝ) (α : V → ℝ) : Prop :=
  ∀ U : Finset V,
    c * (∑ u ∈ U, α u * ((outN D u ∩ U).card : ℝ)) ≤
      ∑ u ∈ U, α u * ((c - 2) * (r : ℝ) + ((inN D u).card : ℝ) + ((secondOutN D u).card : ℝ))

/-- Weighted-Eulerian Gale capacity-2 specialization (`MF-TC(2)`): kept for comparison with
its minimal-subset peeling obstruction (refuted at `c = 2` on `D_68`; use `MFTC D r 3 α`). -/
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

/-- **Sharpened Universal Stationary Backward-Capacity Identity (`thm:res-ttf-all`(i) sharp):**
For every `r`-out-regular digraph `D` (`r ≥ 1`), stationary `α`, and vertices `x, y : V`,
using `U_x ∩ I(z) ⊆ I(z) \ I(y)` yields the strict transitive-triangle bonus
`+ (1 / r) * ∑ z ∈ inN D y, ∑ a ∈ inN D z ∩ inN D y, α a`. -/
theorem stationary_bwd_cap_identity_sharp {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    {α : V → ℝ} (hst : IsStationary D r α) (x y : V) :
    (r : ℝ) * (α x - α y) - (∑ u ∈ inN D x ∩ inN D y, α u) +
      (∑ z ∈ inN D y, ∑ a ∈ inN D z ∩ inN D y, α a) / (r : ℝ) ≤
    ∑ u ∈ inN D x \ inN D y, resN2Cap D r α u y := by
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  have hrne : (r : ℝ) ≠ 0 := hrp.ne'
  let Ux : Finset V := inN D x \ inN D y
  have hpt : ∀ u : V, resN2Cap D r α u y =
      α u - (α u * ((outN D u ∩ inN D y).card : ℝ)) / (r : ℝ) := by
    intro u
    unfold resN2Cap
    rw [sub_div, div_self hrne, sub_mul, one_mul, mul_comm _ (α u), mul_div_assoc]
  simp_rw [hpt, sum_sub_distrib, ← sum_div]
  have hUx : (∑ u ∈ Ux, α u) = (r : ℝ) * α x - ∑ u ∈ inN D x ∩ inN D y, α u := by
    have hsd := sum_sdiff_add_inter (inN D x) (inN D y) α
    rw [hst.2.2 x] at hsd
    linarith
  have hdouble :
      (∑ u ∈ Ux, α u * ((outN D u ∩ inN D y).card : ℝ)) ≤
      (r : ℝ) * ((r : ℝ) * α y) - ∑ z ∈ inN D y, ∑ a ∈ inN D z ∩ inN D y, α a := by
    have hexpand :
        (∑ u ∈ Ux, α u * ((outN D u ∩ inN D y).card : ℝ)) =
        ∑ z ∈ inN D y, ∑ u ∈ Ux ∩ inN D z, α u := by
      have hL : (∑ u ∈ Ux, α u * ((outN D u ∩ inN D y).card : ℝ)) =
          ∑ u ∈ Ux, ∑ z ∈ inN D y, if D u z then α u else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        have hset : (inN D y).filter (fun z => D u z) = outN D u ∩ inN D y := by
          ext z; simp [mem_inter, mem_outN, mem_inN, and_comm]
        rw [hset]
      have hR : (∑ z ∈ inN D y, ∑ u ∈ Ux ∩ inN D z, α u) =
          ∑ z ∈ inN D y, ∑ u ∈ Ux, if D u z then α u else 0 := by
        refine sum_congr rfl fun z _ => ?_
        rw [← sum_filter]
        congr 1
        ext u; simp [mem_inter, mem_inN]
      rw [hL, hR, sum_comm]
    rw [hexpand]
    have hstep : ∀ z ∈ inN D y,
        ∑ u ∈ Ux ∩ inN D z, α u ≤ (r : ℝ) * α z - ∑ a ∈ inN D z ∩ inN D y, α a := by
      intro z _
      have hsub : Ux ∩ inN D z ⊆ inN D z \ inN D y := by
        intro u hu
        obtain ⟨huU, huz⟩ := mem_inter.mp hu
        exact mem_sdiff.mpr ⟨huz, (mem_sdiff.mp huU).2⟩
      have hle := sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hst.1 u
      have hsd := sum_sdiff_add_inter (inN D z) (inN D y) α
      rw [hst.2.2 z] at hsd
      linarith
    calc
      ∑ z ∈ inN D y, ∑ u ∈ Ux ∩ inN D z, α u
          ≤ ∑ z ∈ inN D y, ((r : ℝ) * α z - ∑ a ∈ inN D z ∩ inN D y, α a) := sum_le_sum hstep
      _ = (r : ℝ) * (∑ z ∈ inN D y, α z) - ∑ z ∈ inN D y, ∑ a ∈ inN D z ∩ inN D y, α a := by
            rw [sum_sub_distrib, ← mul_sum]
      _ = (r : ℝ) * ((r : ℝ) * α y) - ∑ z ∈ inN D y, ∑ a ∈ inN D z ∩ inN D y, α a := by
            rw [hst.2.2 y]
  have hdiv :
      (∑ u ∈ Ux, α u * ((outN D u ∩ inN D y).card : ℝ)) / (r : ℝ) ≤
      (r : ℝ) * α y - (∑ z ∈ inN D y, ∑ a ∈ inN D z ∩ inN D y, α a) / (r : ℝ) := by
    have h := div_le_div_of_nonneg_right hdouble hrp.le
    rw [sub_div, mul_div_cancel_left₀ _ hrne] at h
    exact h
  linarith

/-- **General Finite Capacitated Bipartite Hall's Theorem** (proved directly from
`Sion.exists_isSaddlePointOn` + minimum-positive peeling, zero extra imports):
if every `X ⊆ L` satisfies `∑ x ∈ X, s x ≤ ∑ w ∈ N_R(X), c w`, then there exists a
nonnegative bipartite flow `f` supported on `L × R ∩ E` routing exact supply `s x` from
every `x ∈ L` and respecting capacity `c w` at every `w ∈ R`. -/
theorem bipartite_flow_of_hall {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (L : Finset α) (R : Finset β) (E : α → β → Prop) [DecidableRel E]
    (s : α → ℝ) (c : β → ℝ) (hs : ∀ x ∈ L, 0 ≤ s x) (hc : ∀ w ∈ R, 0 ≤ c w)
    (hHall : ∀ X : Finset α, X ⊆ L →
      ∑ x ∈ X, s x ≤ ∑ w ∈ R.filter (fun w => ∃ x ∈ X, E x w), c w) :
    ∃ f : α → β → ℝ,
      (∀ x w, 0 ≤ f x w) ∧
      (∀ x w, f x w ≠ 0 → x ∈ L ∧ w ∈ R ∧ E x w) ∧
      (∀ x ∈ L, ∑ w ∈ R, f x w = s x) ∧
      (∀ w ∈ R, ∑ x ∈ L, f x w ≤ c w) := by
  let M : ℝ := (∑ w ∈ R, c w) + 1
  have hMnn : 0 ≤ M := by
    have : 0 ≤ ∑ w ∈ R, c w := sum_nonneg hc
    linarith
  have hc_le_M : ∀ w ∈ R, c w ≤ M := by
    intro w hw
    have : c w ≤ ∑ w' ∈ R, c w' := single_le_sum hc hw
    linarith
  -- Step 1: Peel-minimum-positive layer-cake lemma proving the fractional Hall dual.
  let maxY : (α → ℝ) → β → ℝ := fun y w =>
    if h : (L.filter fun x => E x w).Nonempty then (L.filter fun x => E x w).sup' h y else 0
  have hlayer : ∀ (k : ℕ) (y : α → ℝ), (∀ x ∈ L, 0 ≤ y x) →
      (L.filter fun x => 0 < y x).card ≤ k →
      ∑ x ∈ L, y x * s x ≤ ∑ w ∈ R, c w * maxY y w := by
    intro k
    induction k with
    | zero =>
      intro y hynn hcard
      have hemp : L.filter (fun x => 0 < y x) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hL0 : ∑ x ∈ L, y x * s x = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have hnot : ¬ (0 < y x) := by
          intro hpos
          have : x ∈ L.filter (fun x => 0 < y x) := mem_filter.mpr ⟨hx, hpos⟩
          rw [hemp] at this
          exact Finset.notMem_empty x this
        have hy0 : y x = 0 := le_antisymm (not_lt.mp hnot) (hynn x hx)
        rw [hy0, zero_mul]
      rw [hL0]
      refine sum_nonneg fun w hw => mul_nonneg (hc w hw) ?_
      dsimp only [maxY]
      split_ifs with hne
      · obtain ⟨x₀, hx₀⟩ := hne
        exact (hynn x₀ (mem_filter.mp hx₀).1).trans (Finset.le_sup' y hx₀)
      · exact le_refl 0
    | succ k ih =>
      intro y hynn hcard
      let X : Finset α := L.filter fun x => 0 < y x
      rcases X.eq_empty_or_nonempty with hXe | hXne
      · exact ih y hynn (by rw [show L.filter (fun x => 0 < y x) = X from rfl, hXe, card_empty]; omega)
      · obtain ⟨xₘ, hxₘ, hmin⟩ := Finset.exists_min_image X y hXne
        have hmpos : 0 < y xₘ := (mem_filter.mp hxₘ).2
        let m : ℝ := y xₘ
        let y' : α → ℝ := fun x => if x ∈ X then y x - m else 0
        have hy'nn : ∀ x ∈ L, 0 ≤ y' x := by
          intro x _
          dsimp only [y']
          split_ifs with hx
          · linarith [hmin x hx]
          · exact le_refl 0
        have hsub_lt : L.filter (fun x => 0 < y' x) ⊂ X := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun heq => ?_⟩
          · obtain ⟨_, hpos⟩ := mem_filter.mp hx
            by_contra hnotX
            dsimp only [y'] at hpos
            simp only [hnotX, ↓reduceIte] at hpos
            linarith
          · have : xₘ ∈ L.filter (fun x => 0 < y' x) := heq.symm ▸ hxₘ
            have hpos := (mem_filter.mp this).2
            dsimp only [y', m] at hpos
            simp only [hxₘ, ↓reduceIte, sub_self, lt_self_iff_false] at hpos
        have hcard' : (L.filter fun x => 0 < y' x).card ≤ k := by
          have hlt := Finset.card_lt_card hsub_lt
          change (L.filter fun x => 0 < y' x).card < (L.filter fun x => 0 < y x).card at hlt
          omega
        have hIH := ih y' hy'nn hcard'
        have hsplitL : ∑ x ∈ L, y x * s x = (∑ x ∈ L, y' x * s x) + m * ∑ x ∈ X, s x := by
          have hpt : ∀ x ∈ L, y x * s x = y' x * s x + if x ∈ X then m * s x else 0 := by
            intro x hx
            dsimp only [y']
            by_cases hxX : x ∈ X
            · simp only [hxX, ↓reduceIte]; ring
            · have hnot : ¬ (0 < y x) := fun hp => hxX (mem_filter.mpr ⟨hx, hp⟩)
              have hy0 : y x = 0 := le_antisymm (not_lt.mp hnot) (hynn x hx)
              simp only [hxX, ↓reduceIte, hy0, zero_mul, add_zero]
          rw [sum_congr rfl hpt, sum_add_distrib, ← sum_filter]
          have hfilt : L.filter (fun x => x ∈ X) = X := by
            ext x; simp [X]
          rw [hfilt, ← mul_sum]
        have hsplitR : (∑ w ∈ R, c w * maxY y' w) +
            m * (∑ w ∈ R.filter (fun w => ∃ x ∈ X, E x w), c w) ≤
            ∑ w ∈ R, c w * maxY y w := by
          rw [mul_sum, sum_filter, ← sum_add_distrib]
          refine sum_le_sum fun w hw => ?_
          by_cases hhit : ∃ x ∈ X, E x w
          · simp only [hhit, ↓reduceIte]
            obtain ⟨x₁, hx₁X, hx₁E⟩ := hhit
            have hx₁N : x₁ ∈ L.filter (fun x => E x w) :=
              mem_filter.mpr ⟨(mem_filter.mp hx₁X).1, hx₁E⟩
            have hNne : (L.filter fun x => E x w).Nonempty := ⟨x₁, hx₁N⟩
            have hsup : maxY y' w + m ≤ maxY y w := by
              dsimp only [maxY]
              simp only [hNne, ↓reduceDIte]
              have hle_each : ∀ x ∈ L.filter (fun x => E x w),
                  y' x + m ≤ (L.filter fun x => E x w).sup' hNne y := by
                intro x hxN
                dsimp only [y']
                split_ifs with hxX
                · have hxy : y x - m + m = y x := by ring
                  rw [hxy]
                  exact Finset.le_sup' y hxN
                · have hm1 : m ≤ y x₁ := hmin x₁ hx₁X
                  have h1 : y x₁ ≤ (L.filter fun x => E x w).sup' hNne y := Finset.le_sup' y hx₁N
                  linarith
              have hsup_le : (L.filter fun x => E x w).sup' hNne y' ≤
                  (L.filter fun x => E x w).sup' hNne y - m := by
                rw [Finset.sup'_le_iff]
                intro x hxN
                linarith [hle_each x hxN]
              linarith
            have hmul := mul_le_mul_of_nonneg_left hsup (hc w hw)
            linarith
          · simp only [hhit, ↓reduceIte, add_zero]
            have hle : maxY y' w ≤ maxY y w := by
              dsimp only [maxY]
              split_ifs with hNne
              · rw [Finset.sup'_le_iff]
                intro x hxN
                have hy'le : y' x ≤ y x := by
                  dsimp only [y']
                  split_ifs
                  · linarith
                  · exact hynn x (mem_filter.mp hxN).1
                exact hy'le.trans (Finset.le_sup' y hxN)
              · exact le_refl 0
            exact mul_le_mul_of_nonneg_left hle (hc w hw)
        have hHallX := hHall X (Finset.filter_subset _ L)
        have hmHall := mul_le_mul_of_nonneg_left hHallX hmpos.le
        linarith
  -- Step 2: Apply Sion's minimax theorem on the compact convex flow polytope `Fset`
  -- and the unit cube `Yset = [0, 1]^α`.
  let Fset : Set (α → β → ℝ) :=
    {f | (∀ x w, 0 ≤ f x w) ∧ (∀ x w, f x w ≤ M) ∧
      (∀ x w, ¬ (x ∈ L ∧ w ∈ R ∧ E x w) → f x w = 0) ∧
      (∀ w ∈ R, ∑ x ∈ L, f x w ≤ c w)}
  let Yset : Set (α → ℝ) := Set.Icc (fun _ : α => (0 : ℝ)) (fun _ => 1)
  have hFne : Fset.Nonempty :=
    ⟨fun _ _ => 0, fun _ _ => le_refl 0, fun _ _ => hMnn, fun _ _ _ => rfl,
      fun w hw => by simp [hc w hw]⟩
  have hFconv : Convex ℝ Fset := by
    intro f₁ hf₁ f₂ hf₂ a b ha hb hab
    refine ⟨fun x w => add_nonneg (mul_nonneg ha (hf₁.1 x w)) (mul_nonneg hb (hf₂.1 x w)),
      fun x w => ?_, fun x w hnot => ?_, fun w hw => ?_⟩
    · calc
        a * f₁ x w + b * f₂ x w ≤ a * M + b * M :=
          add_le_add (mul_le_mul_of_nonneg_left (hf₁.2.1 x w) ha)
            (mul_le_mul_of_nonneg_left (hf₂.2.1 x w) hb)
        _ = (a + b) * M := by ring
        _ = M := by rw [hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hf₁.2.2.1 x w hnot, hf₂.2.2.1 x w hnot, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      calc
        a * (∑ x ∈ L, f₁ x w) + b * (∑ x ∈ L, f₂ x w)
            ≤ a * c w + b * c w :=
              add_le_add (mul_le_mul_of_nonneg_left (hf₁.2.2.2 w hw) ha)
                (mul_le_mul_of_nonneg_left (hf₂.2.2.2 w hw) hb)
        _ = (a + b) * c w := by ring
        _ = c w := by rw [hab, one_mul]
  have hFcomp : IsCompact Fset := by
    have h1 : IsClosed {f : α → β → ℝ | ∀ x w, 0 ≤ f x w} := by
      have : {f : α → β → ℝ | ∀ x w, 0 ≤ f x w} = ⋂ x, ⋂ w, {f | 0 ≤ f x w} := by
        ext f; simp
      rw [this]
      exact isClosed_iInter fun x => isClosed_iInter fun w =>
        isClosed_le continuous_const ((continuous_apply w).comp (continuous_apply x))
    have h2 : IsClosed {f : α → β → ℝ | ∀ x w, f x w ≤ M} := by
      have : {f : α → β → ℝ | ∀ x w, f x w ≤ M} = ⋂ x, ⋂ w, {f | f x w ≤ M} := by
        ext f; simp
      rw [this]
      exact isClosed_iInter fun x => isClosed_iInter fun w =>
        isClosed_le ((continuous_apply w).comp (continuous_apply x)) continuous_const
    have h3 : IsClosed {f : α → β → ℝ | ∀ x w, ¬ (x ∈ L ∧ w ∈ R ∧ E x w) → f x w = 0} := by
      have : {f : α → β → ℝ | ∀ x w, ¬ (x ∈ L ∧ w ∈ R ∧ E x w) → f x w = 0} =
          ⋂ x, ⋂ w, ⋂ (_ : ¬ (x ∈ L ∧ w ∈ R ∧ E x w)), {f | f x w = 0} := by
        ext f; simp
      rw [this]
      exact isClosed_iInter fun x => isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply w).comp (continuous_apply x)) continuous_const
    have h4 : IsClosed {f : α → β → ℝ | ∀ w ∈ R, ∑ x ∈ L, f x w ≤ c w} := by
      have : {f : α → β → ℝ | ∀ w ∈ R, ∑ x ∈ L, f x w ≤ c w} =
          ⋂ w, ⋂ (_ : w ∈ R), {f | ∑ x ∈ L, f x w ≤ c w} := by
        ext f; simp
      rw [this]
      exact isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_le (continuous_finsetSum L fun x _ =>
          (continuous_apply w).comp (continuous_apply x)) continuous_const
    have hFeq : Fset =
        {f : α → β → ℝ | ∀ x w, 0 ≤ f x w} ∩
        {f : α → β → ℝ | ∀ x w, f x w ≤ M} ∩
        {f : α → β → ℝ | ∀ x w, ¬ (x ∈ L ∧ w ∈ R ∧ E x w) → f x w = 0} ∩
        {f : α → β → ℝ | ∀ w ∈ R, ∑ x ∈ L, f x w ≤ c w} := by
      ext f; simp [Fset, and_assoc]
    have hFcl : IsClosed Fset := by
      rw [hFeq]
      exact ((h1.inter h2).inter h3).inter h4
    exact IsCompact.of_isClosed_subset
      (isCompact_Icc : IsCompact (Set.Icc (fun _ _ => (0 : ℝ)) (fun _ _ => M))) hFcl
      fun f hf => ⟨hf.1, hf.2.1⟩
  have hYne : Yset.Nonempty := ⟨fun _ => 0, fun _ => le_refl 0, fun _ => zero_le_one⟩
  have hYconv : Convex ℝ Yset := convex_Icc _ _
  have hYcomp : IsCompact Yset := isCompact_Icc
  let Φ : (α → β → ℝ) → (α → ℝ) → ℝ := fun f y =>
    ∑ x ∈ L, y x * (s x - ∑ w ∈ R, f x w)
  have hcontF : ∀ y, Continuous (fun f => Φ f y) := fun y => by
    dsimp only [Φ]
    refine continuous_finsetSum L fun x _ => continuous_const.mul (continuous_const.sub ?_)
    exact continuous_finsetSum R fun w _ => (continuous_apply w).comp (continuous_apply x)
  have hcontY : ∀ f, Continuous (fun y => Φ f y) := fun f => by
    dsimp only [Φ]
    exact continuous_finsetSum L fun x _ => (continuous_apply x).mul continuous_const
  have hconvF : ∀ y ∈ Yset, ConvexOn ℝ Fset (fun f => Φ f y) := fun y _ => by
    refine ⟨hFconv, fun f₁ _ f₂ _ a b _ _ hab => ?_⟩
    dsimp only [Φ]
    have hlin : ∑ x ∈ L, y x * (s x - ∑ w ∈ R, (a * f₁ x w + b * f₂ x w)) =
        a * (∑ x ∈ L, y x * (s x - ∑ w ∈ R, f₁ x w)) +
        b * (∑ x ∈ L, y x * (s x - ∑ w ∈ R, f₂ x w)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [sum_add_distrib, ← mul_sum]
      calc
        y x * (s x - (a * ∑ w ∈ R, f₁ x w + b * ∑ w ∈ R, f₂ x w))
            = y x * ((a + b) * s x - (a * ∑ w ∈ R, f₁ x w + b * ∑ w ∈ R, f₂ x w)) := by
                rw [hab, one_mul]
        _ = a * (y x * (s x - ∑ w ∈ R, f₁ x w)) + b * (y x * (s x - ∑ w ∈ R, f₂ x w)) := by ring
    exact le_of_eq hlin
  have hconcY : ∀ f ∈ Fset, ConcaveOn ℝ Yset (fun y => Φ f y) := fun f _ => by
    refine ⟨hYconv, fun y₁ _ y₂ _ a b _ _ _ => ?_⟩
    dsimp only [Φ]
    have hlin : ∑ x ∈ L, (a * y₁ x + b * y₂ x) * (s x - ∑ w ∈ R, f x w) =
        a * (∑ x ∈ L, y₁ x * (s x - ∑ w ∈ R, f x w)) +
        b * (∑ x ∈ L, y₂ x * (s x - ∑ w ∈ R, f x w)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => by ring
    exact le_of_eq hlin.symm
  obtain ⟨fStar, hfStar, yStar, hyStar, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn hFne hFconv hFcomp
      (fun y _ => (hcontF y).lowerSemicontinuous.lowerSemicontinuousOn Fset)
      (fun y hy => (hconvF y hy).quasiconvexOn)
      hYconv hYne hYcomp
      (fun f _ => (hcontY f).upperSemicontinuous.upperSemicontinuousOn Yset)
      (fun f hf => (hconcY f hf).quasiconcaveOn)
  -- Step 3: Greedy flow `f₀ ∈ Fset` matching `maxY yStar` shows `Φ f₀ yStar ≤ 0`.
  have hpick : ∀ w : β, ∃ g : α → ℝ,
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ M) ∧
      (∀ x, ¬ (x ∈ L ∧ w ∈ R ∧ E x w) → g x = 0) ∧
      (w ∈ R → ∑ x ∈ L, g x ≤ c w) ∧
      (w ∈ R → ∑ x ∈ L, yStar x * g x = c w * maxY yStar w) := by
    intro w
    by_cases hwR : w ∈ R
    · by_cases hne : (L.filter fun x => E x w).Nonempty
      · obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image (L.filter fun x => E x w) yStar hne
        have hx₀L : x₀ ∈ L := (mem_filter.mp hx₀).1
        have hx₀E : E x₀ w := (mem_filter.mp hx₀).2
        refine ⟨fun x => if x = x₀ then c w else 0, ?_, ?_, ?_, ?_, ?_⟩
        · intro x; dsimp only; split_ifs; exact hc w hwR; exact le_refl 0
        · intro x; dsimp only; split_ifs; exact hc_le_M w hwR; exact hMnn
        · intro x hnot; dsimp only; split_ifs with hx
          · subst hx; exact absurd ⟨hx₀L, hwR, hx₀E⟩ hnot
          · rfl
        · intro _; simp [hx₀L]
        · intro _
          have hsum : ∑ x ∈ L, yStar x * (if x = x₀ then c w else 0) = yStar x₀ * c w := by
            trans (∑ x ∈ L, if x = x₀ then yStar x * c w else 0)
            · refine sum_congr rfl fun x _ => by split_ifs <;> ring
            · rw [sum_ite_eq']
              simp only [hx₀L, ↓reduceIte]
          rw [hsum, mul_comm]
          congr 1
          dsimp only [maxY]
          simp only [hne, ↓reduceDIte]
          exact le_antisymm (Finset.le_sup' yStar hx₀)
            (Finset.sup'_le hne yStar fun x hx => hmax x hx)
      · refine ⟨fun _ => 0, fun _ => le_refl 0, fun _ => hMnn, fun _ _ => rfl,
          fun _ => by simp [hc w hwR], fun _ => ?_⟩
        dsimp only [maxY]
        simp [hne]
    · exact ⟨fun _ => 0, fun _ => le_refl 0, fun _ => hMnn, fun _ _ => rfl,
        fun h => absurd h hwR, fun h => absurd h hwR⟩
  choose g hg1 hg2 hg3 hg4 hg5 using hpick
  let f0 : α → β → ℝ := fun x w => g w x
  have hf0 : f0 ∈ Fset :=
    ⟨fun x w => hg1 w x, fun x w => hg2 w x, fun x w h => hg3 w x h, fun w hw => hg4 w hw⟩
  have hΦ0 : Φ f0 yStar ≤ 0 := by
    dsimp only [Φ]
    have hswap : (∑ x ∈ L, yStar x * (s x - ∑ w ∈ R, f0 x w)) =
        (∑ x ∈ L, yStar x * s x) - ∑ w ∈ R, ∑ x ∈ L, yStar x * f0 x w := by
      simp only [mul_sub, sum_sub_distrib, mul_sum]
      rw [sum_comm]
    rw [hswap]
    have hR : ∑ w ∈ R, ∑ x ∈ L, yStar x * f0 x w = ∑ w ∈ R, c w * maxY yStar w :=
      sum_congr rfl fun w hw => hg5 w hw
    rw [hR]
    have hle := hlayer (L.filter fun x => 0 < yStar x).card yStar (fun x _ => hyStar.1 x) (le_refl _)
    linarith
  -- Step 4: Saddle-point inequality at `y = 1_{x₀}` gives `s x₀ ≤ ∑ w ∈ R, fStar x₀ w`.
  have hge : ∀ x₀ ∈ L, s x₀ ≤ ∑ w ∈ R, fStar x₀ w := by
    intro x₀ hx₀
    let e : α → ℝ := fun x => if x = x₀ then 1 else 0
    have he : e ∈ Yset := ⟨fun x => by dsimp only [e]; split_ifs <;> norm_num,
      fun x => by dsimp only [e]; split_ifs <;> norm_num⟩
    have hsd := hsaddle f0 hf0 e he
    have hΦe : Φ fStar e = s x₀ - ∑ w ∈ R, fStar x₀ w := by
      dsimp only [Φ, e]
      trans (∑ x ∈ L, if x = x₀ then s x - ∑ w ∈ R, fStar x w else 0)
      · refine sum_congr rfl fun x _ => by split_ifs <;> ring
      · rw [sum_ite_eq']
        simp only [hx₀, ↓reduceIte]
    linarith
  -- Step 5: Scale each row `x ∈ L` down to exact supply `s x`.
  let f : α → β → ℝ := fun x w =>
    if hx : x ∈ L then
      if hs0 : 0 < s x then (s x / ∑ w' ∈ R, fStar x w') * fStar x w else 0
    else 0
  have hscale_le : ∀ x w, f x w ≤ fStar x w := by
    intro x w
    dsimp only [f]
    split_ifs with hx hs0
    · have hsum_ge := hge x hx
      have hsum_pos : 0 < ∑ w' ∈ R, fStar x w' := lt_of_lt_of_le hs0 hsum_ge
      have hfrac : s x / ∑ w' ∈ R, fStar x w' ≤ 1 := (div_le_one hsum_pos).mpr hsum_ge
      calc
        (s x / ∑ w' ∈ R, fStar x w') * fStar x w ≤ 1 * fStar x w :=
          mul_le_mul_of_nonneg_right hfrac (hfStar.1 x w)
        _ = fStar x w := one_mul _
    · exact hfStar.1 x w
    · exact hfStar.1 x w
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x w
    dsimp only [f]
    split_ifs with hx hs0
    · have hsum_pos : 0 < ∑ w' ∈ R, fStar x w' := lt_of_lt_of_le hs0 (hge x hx)
      exact mul_nonneg (div_nonneg hs0.le hsum_pos.le) (hfStar.1 x w)
    · exact le_refl 0
    · exact le_refl 0
  · intro x w hne
    dsimp only [f] at hne
    split_ifs at hne with hx hs0
    · have hfn : fStar x w ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      by_contra hnot
      exact hfn (hfStar.2.2.1 x w hnot)
    · exact absurd rfl hne
    · exact absurd rfl hne
  · intro x hx
    dsimp only [f]
    simp only [hx, ↓reduceDIte]
    by_cases hs0 : 0 < s x
    · simp only [hs0, ↓reduceDIte, ← mul_sum]
      have hsum_pos : 0 < ∑ w' ∈ R, fStar x w' := lt_of_lt_of_le hs0 (hge x hx)
      exact div_mul_cancel₀ _ hsum_pos.ne'
    · simp only [hs0, ↓reduceDIte, sum_const_zero]
      exact (le_antisymm (not_lt.mp hs0) (hs x hx)).symm
  · intro w hw
    calc
      ∑ x ∈ L, f x w ≤ ∑ x ∈ L, fStar x w := sum_le_sum fun x _ => hscale_le x w
      _ ≤ c w := hfStar.2.2.2 w hw

/-- **Universal Weighted Column Capacity Bound (`thm:res-acyclic-in`(i)):**
For EVERY `r`-out-regular digraph `D` (`r ≥ 1`), stationary `α`, vertex `y : V`, and subset
`X ⊆ inN D y`, letting `Z := (X ∪ X.biUnion (inN D)) ∩ inN D y` and
`U := X.biUnion (inN D) \ inN D y`, we have
`|Z| * α y + ∑ u ∈ U, α u - r * α y ≤ ∑ z ∈ Z, resArcCap D r α z y + ∑ u ∈ U, resN2Cap D r α u y`. -/
theorem resBwdTri_column_weighted_bound {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    {α : V → ℝ} (hst : IsStationary D r α) (y : V) (X : Finset V) :
    let Z : Finset V := (X ∪ X.biUnion (inN D)) ∩ inN D y
    let U : Finset V := X.biUnion (inN D) \ inN D y
    (Z.card : ℝ) * α y + (∑ u ∈ U, α u) - (r : ℝ) * α y ≤
      (∑ z ∈ Z, resArcCap D r α z y) + (∑ u ∈ U, resN2Cap D r α u y) := by
  intro Z U
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  have hrne : (r : ℝ) ≠ 0 := hrp.ne'
  have harc : ∀ z, resArcCap D r α z y = α y - (∑ a ∈ inN D z ∩ inN D y, α a) / (r : ℝ) := by
    intro z
    unfold resArcCap
    have hsd := sum_sdiff_add_inter (inN D y) (inN D z) α
    rw [hst.2.2 y, inter_comm] at hsd
    have hnum : (∑ x ∈ inN D y \ inN D z, α x) = (r : ℝ) * α y - ∑ a ∈ inN D z ∩ inN D y, α a := by
      linarith
    rw [hnum, sub_div, mul_div_cancel_left₀ _ hrne]
  have hn2 : ∀ u, resN2Cap D r α u y =
      α u - (α u * ((outN D u ∩ inN D y).card : ℝ)) / (r : ℝ) := by
    intro u
    unfold resN2Cap
    rw [sub_div, div_self hrne, sub_mul, one_mul, mul_comm _ (α u), mul_div_assoc]
  simp_rw [harc, hn2, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div]
  -- Bound the combined negative numerators by `r * (r * α y)` using `inN D y ∩ U = ∅`!
  have hUswap :
      (∑ u ∈ U, α u * ((outN D u ∩ inN D y).card : ℝ)) =
      ∑ w ∈ inN D y, ∑ u ∈ inN D w ∩ U, α u := by
    have hL : (∑ u ∈ U, α u * ((outN D u ∩ inN D y).card : ℝ)) =
        ∑ u ∈ U, ∑ w ∈ inN D y, if D u w then α u else 0 := by
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      have hset : (inN D y).filter (fun w => D u w) = outN D u ∩ inN D y := by
        ext w; simp [mem_inter, mem_outN, mem_inN, and_comm]
      rw [hset]
    have hR : (∑ w ∈ inN D y, ∑ u ∈ inN D w ∩ U, α u) =
        ∑ w ∈ inN D y, ∑ u ∈ U, if D u w then α u else 0 := by
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_filter]
      congr 1
      ext u; simp [mem_inter, mem_inN, and_comm]
    rw [hL, hR, sum_comm]
  have hZle : (∑ z ∈ Z, ∑ a ∈ inN D z ∩ inN D y, α a) ≤
      ∑ w ∈ inN D y, ∑ a ∈ inN D w ∩ inN D y, α a :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun w _ _ =>
      sum_nonneg fun a _ => hst.1 a
  have hcomb :
      (∑ z ∈ Z, ∑ a ∈ inN D z ∩ inN D y, α a) +
      (∑ u ∈ U, α u * ((outN D u ∩ inN D y).card : ℝ)) ≤ (r : ℝ) * ((r : ℝ) * α y) := by
    rw [hUswap]
    have h1 : (∑ z ∈ Z, ∑ a ∈ inN D z ∩ inN D y, α a) +
        (∑ w ∈ inN D y, ∑ u ∈ inN D w ∩ U, α u) ≤
        ∑ w ∈ inN D y, ((∑ a ∈ inN D w ∩ inN D y, α a) + (∑ u ∈ inN D w ∩ U, α u)) := by
      rw [sum_add_distrib]
      linarith
    have h2 : ∀ w ∈ inN D y,
        (∑ a ∈ inN D w ∩ inN D y, α a) + (∑ u ∈ inN D w ∩ U, α u) ≤ (r : ℝ) * α w := by
      intro w _
      have hdisj : Disjoint (inN D w ∩ inN D y) (inN D w ∩ U) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        exact (mem_sdiff.mp (mem_inter.mp ha2).2).2 (mem_inter.mp ha1).2
      rw [← sum_union hdisj, ← hst.2.2 w]
      exact sum_le_sum_of_subset_of_nonneg
        (union_subset inter_subset_left inter_subset_left) (fun a _ _ => hst.1 a)
    calc
      (∑ z ∈ Z, ∑ a ∈ inN D z ∩ inN D y, α a) + (∑ w ∈ inN D y, ∑ u ∈ inN D w ∩ U, α u)
          ≤ ∑ w ∈ inN D y, ((∑ a ∈ inN D w ∩ inN D y, α a) + (∑ u ∈ inN D w ∩ U, α u)) := h1
      _ ≤ ∑ w ∈ inN D y, (r : ℝ) * α w := sum_le_sum h2
      _ = (r : ℝ) * ∑ w ∈ inN D y, α w := (mul_sum ..).symm
      _ = (r : ℝ) * ((r : ℝ) * α y) := by rw [hst.2.2 y]
  have hdiv :
      (∑ z ∈ Z, ∑ a ∈ inN D z ∩ inN D y, α a) / (r : ℝ) +
      (∑ u ∈ U, α u * ((outN D u ∩ inN D y).card : ℝ)) / (r : ℝ) ≤ (r : ℝ) * α y := by
    rw [← add_div]
    have h := div_le_div_of_nonneg_right hcomb hrp.le
    rwa [mul_div_cancel_left₀ _ hrne] at h
  linarith

/-- **Universal `r`-Regular Column Deficit Bound (`thm:res-acyclic-in`(ii)):**
On any `r`-regular digraph `D` (`r ≥ 1`), for every `y : V`, every `X ⊆ inN D y`, and every
`x₀ ∈ X`, the column-`y` capacity satisfies `(|X| - |inN D x₀ ∩ X|) / n ≤ Cap_y(X)`. -/
theorem resBwdTri_column_reg_deficit [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} (hr : 0 < r) (hin : ∀ v, (inN D v).card = r) (y : V) {X : Finset V}
    (hX : X ⊆ inN D y) {x₀ : V} (hx₀ : x₀ ∈ X) :
    let α : V → ℝ := fun _ => (1 : ℝ) / (Fintype.card V : ℝ)
    let Z : Finset V := (X ∪ X.biUnion (inN D)) ∩ inN D y
    let U : Finset V := X.biUnion (inN D) \ inN D y
    (((X.card : ℝ) - ((inN D x₀ ∩ X).card : ℝ)) / (Fintype.card V : ℝ)) ≤
      (∑ z ∈ Z, resArcCap D r α z y) + (∑ u ∈ U, resN2Cap D r α u y) := by
  intro α Z U
  have hnp : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hst : IsStationary D r α := by
    refine ⟨fun _ => by positivity, ?_, fun v => ?_⟩
    · rw [sum_const, card_univ, nsmul_eq_mul]
      field_simp [hnp.ne']
    · rw [sum_const, hin v, nsmul_eq_mul]
  have hcol := resBwdTri_column_weighted_bound hr hst y X
  change (Z.card : ℝ) * α y + (∑ u ∈ U, α u) - (r : ℝ) * α y ≤ _ at hcol
  rw [sum_const, nsmul_eq_mul] at hcol
  -- `Z ⊔ U = X ⊔ (X.biUnion (inN D) \ X)`, and `inN D x₀ \ X ⊆ X.biUnion (inN D) \ X`!
  have hdisjZU : Disjoint Z U := by
    rw [Finset.disjoint_left]
    intro a haZ haU
    exact (mem_sdiff.mp haU).2 (mem_inter.mp haZ).2
  have hunion : Z ∪ U = X ∪ (X.biUnion (inN D) \ X) := by
    ext a
    simp only [Z, U, mem_union, mem_inter, mem_sdiff]
    constructor
    · rintro (⟨ha1 | ha2, _⟩ | ⟨ha2, _⟩)
      · exact Or.inl ha1
      · by_cases haX : a ∈ X
        · exact Or.inl haX
        · exact Or.inr ⟨ha2, haX⟩
      · by_cases haX : a ∈ X
        · exact Or.inl haX
        · exact Or.inr ⟨ha2, haX⟩
    · rintro (haX | ⟨ha2, _⟩)
      · exact Or.inl ⟨Or.inl haX, hX haX⟩
      · by_cases hay : a ∈ inN D y
        · exact Or.inl ⟨Or.inr ha2, hay⟩
        · exact Or.inr ⟨ha2, hay⟩
  have hdisjX : Disjoint X (X.biUnion (inN D) \ X) := disjoint_sdiff
  have hcard_eq : Z.card + U.card = X.card + (X.biUnion (inN D) \ X).card := by
    rw [← card_union_of_disjoint hdisjZU, hunion, card_union_of_disjoint hdisjX]
  have hsub : inN D x₀ \ X ⊆ X.biUnion (inN D) \ X := fun a ha =>
    mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x₀, hx₀, (mem_sdiff.mp ha).1⟩, (mem_sdiff.mp ha).2⟩
  have hcard_sub : (inN D x₀ \ X).card ≤ (X.biUnion (inN D) \ X).card := card_le_card hsub
  have hsd := card_sdiff_add_card_inter (inN D x₀) X
  rw [hin x₀] at hsd
  have hnat : X.card + r ≤ Z.card + U.card + (inN D x₀ ∩ X).card := by omega
  have hreal : ((X.card : ℝ) - ((inN D x₀ ∩ X).card : ℝ)) ≤
      (Z.card : ℝ) + (U.card : ℝ) - (r : ℝ) := by
    have : (X.card : ℝ) + (r : ℝ) ≤ (Z.card : ℝ) + (U.card : ℝ) + ((inN D x₀ ∩ X).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hmul := mul_le_mul_of_nonneg_right hreal (show 0 ≤ (1 : ℝ) / (Fintype.card V : ℝ) by positivity)
  have hsimp1 : (((X.card : ℝ) - ((inN D x₀ ∩ X).card : ℝ)) / (Fintype.card V : ℝ)) =
      ((X.card : ℝ) - ((inN D x₀ ∩ X).card : ℝ)) * ((1 : ℝ) / (Fintype.card V : ℝ)) := by ring
  have hsimp2 : ((Z.card : ℝ) + (U.card : ℝ) - (r : ℝ)) * ((1 : ℝ) / (Fintype.card V : ℝ)) =
      (Z.card : ℝ) * α y + (U.card : ℝ) * α y - (r : ℝ) * α y := by
    dsimp only [α]; ring
  linarith

/-- **All-`r` Acyclic-In-Neighborhood Closure of `ResBwdTriFeasible` (`thm:res-acyclic-in`(iii)):**
Every finite `r`-regular (`r ≥ 1`) oriented digraph `D` whose induced in-neighborhoods
`D[inN D y]` are all acyclic (allowing ARBITRARILY DENSE transitive triangles up to full `TT_r`,
including ALL `r ≤ 3` 3-free regular digraphs!) satisfies `ResBwdTriFeasible D r (1/n)` via
column-by-column routing alone (`f_fwd_N2 ≡ 0`). -/
theorem resBwdTri_of_regular_acyclic_inN [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} (hr : 0 < r) (hf2 : IsQFree D 2) (hreg : IsOutRegular D r)
    (hin : ∀ v, (inN D v).card = r)
    (hacyc : ∀ y : V, ∀ X : Finset V, X ⊆ inN D y → X.Nonempty →
      ∃ x₀ ∈ X, inN D x₀ ∩ X = ∅) :
    ResBwdTriFeasible D r (fun _ => (1 : ℝ) / (Fintype.card V : ℝ)) := by
  let α : V → ℝ := fun _ => (1 : ℝ) / (Fintype.card V : ℝ)
  have hnp : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  have hαnn : ∀ v, 0 ≤ α v := fun _ => by positivity
  -- Column-by-column Hall feasibility for each head `y : V`!
  have hcol_flow : ∀ y : V,
      ∃ g : V → V → ℝ,
        (∀ x w, 0 ≤ g x w) ∧
        (∀ x w, g x w ≠ 0 → x ∈ inN D y ∧ (w ∈ inN D y ∨ y ∈ secondOutN D w) ∧ (w = x ∨ D w x)) ∧
        (∀ x ∈ inN D y, ∑ w ∈ inN D y ∪ univ.filter (fun w => y ∈ secondOutN D w), g x w = α x) ∧
        (∀ w ∈ inN D y, ∑ x ∈ inN D y, g x w ≤ resArcCap D r α w y) ∧
        (∀ w, y ∈ secondOutN D w → ∑ x ∈ inN D y, g x w ≤ resN2Cap D r α w y) := by
    intro y
    let L : Finset V := inN D y
    let N2m : Finset V := univ.filter fun w => y ∈ secondOutN D w
    let R : Finset V := L ∪ N2m
    have hdisjLN2 : Disjoint L N2m := by
      rw [Finset.disjoint_left]
      intro w hwL hwN2
      exact (mem_secondOutN.mp (mem_filter.mp hwN2).2).2.1 (mem_inN.mp hwL)
    let E : V → V → Prop := fun x w => w = x ∨ D w x
    let c : V → ℝ := fun w => if w ∈ L then resArcCap D r α w y else resN2Cap D r α w y
    have hc : ∀ w ∈ R, 0 ≤ c w := by
      intro w _
      dsimp only [c]
      split_ifs
      · unfold resArcCap
        exact div_nonneg (sum_nonneg fun a _ => hαnn a) hrp.le
      · unfold resN2Cap
        have hle : ((outN D w ∩ inN D y).card : ℝ) ≤ (r : ℝ) := by
          have : (outN D w ∩ inN D y).card ≤ r := by
            rw [← hreg w]; exact card_le_card inter_subset_left
          exact_mod_cast this
        exact mul_nonneg (div_nonneg (by linarith) hrp.le) (hαnn w)
    have hHall : ∀ X : Finset V, X ⊆ L →
        ∑ x ∈ X, α x ≤ ∑ w ∈ R.filter (fun w => ∃ x ∈ X, E x w), c w := by
      intro X hX
      rcases X.eq_empty_or_nonempty with rfl | hXne
      · simp only [sum_empty]
        exact sum_nonneg fun w hw => hc w (mem_filter.mp hw).1
      · obtain ⟨x₀, hx₀, hsrc⟩ := hacyc y X hX hXne
        have hdef := resBwdTri_column_reg_deficit hr hin y hX hx₀
        rw [hsrc, card_empty, Nat.cast_zero, sub_zero] at hdef
        let Z : Finset V := (X ∪ X.biUnion (inN D)) ∩ inN D y
        let U : Finset V := X.biUnion (inN D) \ inN D y
        have hdisjZU : Disjoint Z U := by
          rw [Finset.disjoint_left]
          intro a haZ haU
          exact (mem_sdiff.mp haU).2 (mem_inter.mp haZ).2
        have hsubR : Z ∪ U ⊆ R.filter (fun w => ∃ x ∈ X, E x w) := by
          intro w hw
          refine mem_filter.mpr ⟨?_, ?_⟩
          · rcases mem_union.mp hw with hwZ | hwU
            · exact mem_union_left _ (mem_inter.mp hwZ).2
            · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ w, ?_⟩)
              obtain ⟨hwBi, hwnotL⟩ := mem_sdiff.mp hwU
              obtain ⟨x, hxX, hwx⟩ := mem_biUnion.mp hwBi
              have hxy : D x y := mem_inN.mp (hX hxX)
              have hwx' : D w x := mem_inN.mp hwx
              refine mem_secondOutN.mpr ⟨?_, fun hwy => hwnotL (mem_inN.mpr hwy), x, hwx', hxy⟩
              rintro rfl
              exact isQFree_asymm (le_refl 2) hf2 hwx' hxy
          · rcases mem_union.mp hw with hwZ | hwU
            · rcases mem_union.mp (mem_inter.mp hwZ).1 with hwX | hwBi
              · exact ⟨w, hwX, Or.inl rfl⟩
              · obtain ⟨x, hxX, hwx⟩ := mem_biUnion.mp hwBi
                exact ⟨x, hxX, Or.inr (mem_inN.mp hwx)⟩
            · obtain ⟨x, hxX, hwx⟩ := mem_biUnion.mp (mem_sdiff.mp hwU).1
              exact ⟨x, hxX, Or.inr (mem_inN.mp hwx)⟩
        have hsum_ZU :
            (∑ z ∈ Z, resArcCap D r α z y) + (∑ u ∈ U, resN2Cap D r α u y) =
            ∑ w ∈ Z ∪ U, c w := by
          rw [sum_union hdisjZU]
          congr 1
          · refine sum_congr rfl fun z hz => ?_
            have hzL : z ∈ L := (mem_inter.mp hz).2
            simp [c, hzL]
          · refine sum_congr rfl fun u hu => ?_
            have hunotL : u ∉ L := (mem_sdiff.mp hu).2
            simp [c, hunotL]
        have hsum_X : ∑ x ∈ X, α x = (X.card : ℝ) / (Fintype.card V : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
          ring
        have hmono : ∑ w ∈ Z ∪ U, c w ≤ ∑ w ∈ R.filter (fun w => ∃ x ∈ X, E x w), c w :=
          sum_le_sum_of_subset_of_nonneg hsubR fun w hw _ => hc w (mem_filter.mp hw).1
        linarith
    obtain ⟨g, hg_nn, hg_supp, hg_sup, hg_cap⟩ :=
      bipartite_flow_of_hall L R E α c (fun x _ => hαnn x) hc hHall
    refine ⟨g, hg_nn, ?_, hg_sup, ?_, ?_⟩
    · intro x w hne
      obtain ⟨hxL, hwR, hExw⟩ := hg_supp x w hne
      refine ⟨hxL, ?_, hExw⟩
      rcases mem_union.mp hwR with hwL | hwN2
      · exact Or.inl hwL
      · exact Or.inr (mem_filter.mp hwN2).2
    · intro w hwL
      have hwL' : w ∈ L := hwL
      have hle := hg_cap w (mem_union_left _ hwL')
      simpa [c, hwL', L] using hle
    · intro w hwN2
      have hwM : w ∈ N2m := mem_filter.mpr ⟨mem_univ w, hwN2⟩
      have hwnotL : w ∉ L := Finset.disjoint_right.mp hdisjLN2 hwM
      have hle := hg_cap w (mem_union_right _ hwM)
      simpa [c, hwnotL, L] using hle
  choose g hg_nn hg_supp hg_sup hg_capA hg_capN2 using hcol_flow
  -- Stitch column flows `g y` into a global `ResBwdTriFeasible` flow!
  let fA : V → V → V → V → ℝ := fun u v a c =>
    if D u v ∧ c = v ∧ D a c then g v u a else 0
  let fN2 : V → V → V → V → ℝ := fun u v a c =>
    if D u v ∧ c = v ∧ c ∈ secondOutN D a then g v u a else 0
  refine ⟨fA, fN2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v a c; dsimp only [fA]; split_ifs <;> [exact hg_nn v u a; exact le_refl 0]
  · intro u v a c; dsimp only [fN2]; split_ifs <;> [exact hg_nn v u a; exact le_refl 0]
  · intro u v a c hne
    dsimp only [fA] at hne
    split_ifs at hne with h
    · rcases h with ⟨huv, rfl, hac⟩
      obtain ⟨_, _, ha_eq⟩ := hg_supp c u a hne
      rcases ha_eq with rfl | hau
      · exact ⟨huv, hac, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨huv, hac, Or.inr ⟨hau, rfl⟩⟩
    · exact absurd rfl hne
  · intro u v a c hne
    dsimp only [fN2] at hne
    split_ifs at hne with h
    · rcases h with ⟨huv, rfl, hac⟩
      obtain ⟨_, _, ha_eq⟩ := hg_supp c u a hne
      rcases ha_eq with rfl | hau
      · exact absurd huv (mem_secondOutN.mp hac).2.1
      · exact ⟨huv, hac, Or.inr ⟨hau, rfl⟩⟩
    · exact absurd rfl hne
  · intro u v huv
    have hA_col : (∑ a, ∑ c, fA u v a c) = ∑ a ∈ inN D v, g v u a := by
      dsimp only [fA]
      have hinner : ∀ a, (∑ c, if D u v ∧ c = v ∧ D a c then g v u a else 0) =
          if D a v then g v u a else 0 := by
        intro a
        by_cases hav : D a v
        · trans (∑ c, if c = v then g v u a else 0)
          · refine sum_congr rfl fun c _ => ?_
            by_cases hcv : c = v
            · subst hcv; simp [huv, hav]
            · simp [hcv]
          · rw [sum_ite_eq']
            simp only [mem_univ, ↓reduceIte, hav]
        · simp only [hav, ↓reduceIte]
          refine sum_eq_zero fun c _ => ?_
          split_ifs with h
          · exact absurd (h.2.1 ▸ h.2.2) hav
          · rfl
      simp_rw [hinner]
      rw [← sum_filter]
      rfl
    have hN2_col : (∑ a, ∑ c, fN2 u v a c) =
        ∑ a ∈ univ.filter (fun w => v ∈ secondOutN D w), g v u a := by
      dsimp only [fN2]
      have hinner : ∀ a, (∑ c, if D u v ∧ c = v ∧ c ∈ secondOutN D a then g v u a else 0) =
          if v ∈ secondOutN D a then g v u a else 0 := by
        intro a
        by_cases hav : v ∈ secondOutN D a
        · trans (∑ c, if c = v then g v u a else 0)
          · refine sum_congr rfl fun c _ => ?_
            by_cases hcv : c = v
            · subst hcv; simp [huv, hav]
            · simp [hcv]
          · rw [sum_ite_eq']
            simp only [mem_univ, ↓reduceIte, hav]
        · simp only [hav, ↓reduceIte]
          refine sum_eq_zero fun c _ => ?_
          split_ifs with h
          · exact absurd (h.2.1 ▸ h.2.2) hav
          · rfl
      simp_rw [hinner]
      rw [← sum_filter]
    have hdisj : Disjoint (inN D v) (univ.filter fun w => v ∈ secondOutN D w) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact (mem_secondOutN.mp (mem_filter.mp ha2).2).2.1 (mem_inN.mp ha1)
    rw [hA_col, hN2_col, ← sum_union hdisj]
    exact hg_sup v u (mem_inN.mpr huv)
  · intro a c hac
    have hsum : (∑ u, ∑ v, fA u v a c) = ∑ u ∈ inN D c, g c u a := by
      dsimp only [fA]
      have hinner : ∀ u, (∑ v, if D u v ∧ c = v ∧ D a c then g v u a else 0) =
          if D u c then g c u a else 0 := by
        intro u
        by_cases huc : D u c
        · trans (∑ v, if c = v then g c u a else 0)
          · refine sum_congr rfl fun v _ => ?_
            by_cases hcv : c = v
            · subst hcv; simp [huc, hac]
            · simp [hcv]
          · rw [sum_ite_eq]
            simp only [mem_univ, ↓reduceIte, huc]
        · simp only [huc, ↓reduceIte]
          refine sum_eq_zero fun v _ => ?_
          split_ifs with h
          · exact absurd (h.2.1 ▸ h.1) huc
          · rfl
      simp_rw [hinner]
      rw [← sum_filter]
      rfl
    rw [hsum]
    exact hg_capA c a (mem_inN.mpr hac)
  · intro a c hac
    have hsum : (∑ u, ∑ v, fN2 u v a c) = ∑ u ∈ inN D c, g c u a := by
      dsimp only [fN2]
      have hinner : ∀ u, (∑ v, if D u v ∧ c = v ∧ c ∈ secondOutN D a then g v u a else 0) =
          if D u c then g c u a else 0 := by
        intro u
        by_cases huc : D u c
        · trans (∑ v, if c = v then g c u a else 0)
          · refine sum_congr rfl fun v _ => ?_
            by_cases hcv : c = v
            · subst hcv; simp [huc, hac]
            · simp [hcv]
          · rw [sum_ite_eq]
            simp only [mem_univ, ↓reduceIte, huc]
        · simp only [huc, ↓reduceIte]
          refine sum_eq_zero fun v _ => ?_
          split_ifs with h
          · exact absurd (h.2.1 ▸ h.1) huc
          · rfl
      simp_rw [hinner]
      rw [← sum_filter]
      rfl
    rw [hsum]
    exact hg_capN2 c a hac

/-- **1-Line `TargetC` Bridge from Un-Subtracted `BwdTriOnlyFeasible`:**
Total supply is `2r` and total right-hand capacity is `∑ v, α v * (d⁻(v) + |N₂⁺(v)|)`. -/
theorem targetC_of_bwdTriOnlyFeasible {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    {α : V → ℝ} (hreg : IsOutRegular D r) (hst : IsStationary D r α)
    (hfeas : BwdTriOnlyFeasible D α) :
    TargetC D r α := by
  obtain ⟨fA, fN2, _, _, hsuppA, hsuppN2, hsup, hcapA, hcapN2⟩ := hfeas
  have htot_sup :
      (∑ u, ∑ v, ∑ a, ∑ c, fA u v a c) + (∑ u, ∑ v, ∑ a, ∑ c, fN2 u v a c) = 2 * (r : ℝ) := by
    rw [← sum_add_distrib]
    have hinner : ∀ u, (∑ v, ∑ a, ∑ c, fA u v a c) + (∑ v, ∑ a, ∑ c, fN2 u v a c) =
        2 * (r : ℝ) * α u := by
      intro u
      rw [← sum_add_distrib]
      have hterm : ∀ v, (∑ a, ∑ c, fA u v a c) + (∑ a, ∑ c, fN2 u v a c) =
          if D u v then 2 * α u else 0 := by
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
      change ∑ _v ∈ outN D u, 2 * α u = _
      rw [sum_const, nsmul_eq_mul, hreg u]
      ring
    simp_rw [hinner]
    rw [← mul_sum, hst.2.1, mul_one]
  have hflowA :
      (∑ u, ∑ v, ∑ a, ∑ c, fA u v a c) ≤ ∑ c, α c * ((inN D c).card : ℝ) := by
    have hswap : (∑ u, ∑ v, ∑ a, ∑ c, fA u v a c) = ∑ a, ∑ c, ∑ u, ∑ v, fA u v a c := by
      calc
        ∑ u, ∑ v, ∑ a, ∑ c, fA u v a c
            = ∑ u, ∑ a, ∑ v, ∑ c, fA u v a c := sum_congr rfl fun u _ => sum_comm
        _ = ∑ a, ∑ u, ∑ v, ∑ c, fA u v a c := sum_comm
        _ = ∑ a, ∑ u, ∑ c, ∑ v, fA u v a c :=
              sum_congr rfl fun a _ => sum_congr rfl fun u _ => sum_comm
        _ = ∑ a, ∑ c, ∑ u, ∑ v, fA u v a c := sum_congr rfl fun a _ => sum_comm
    rw [hswap]
    have hle : (∑ a, ∑ c, ∑ u, ∑ v, fA u v a c) ≤ ∑ a, ∑ c, if D a c then α c else 0 := by
      refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
      split_ifs with hac
      · exact hcapA a c hac
      · exact le_of_eq (sum_eq_zero fun u _ => sum_eq_zero fun v _ =>
          by_contra fun hne => hac (hsuppA u v a c hne).2.1)
    refine hle.trans_eq ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have hflowN2 :
      (∑ u, ∑ v, ∑ a, ∑ c, fN2 u v a c) ≤ ∑ a, α a * ((secondOutN D a).card : ℝ) := by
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
    have hfilt : univ.filter (fun c => c ∈ secondOutN D a) = secondOutN D a := by ext c; simp
    rw [hfilt]
    calc
      ∑ c ∈ secondOutN D a, ∑ u, ∑ v, fN2 u v a c
          ≤ ∑ _c ∈ secondOutN D a, α a := sum_le_sum fun c hc => hcapN2 a c hc
      _ = α a * ((secondOutN D a).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hmuladd : (∑ v, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ))) =
      (∑ v, α v * ((inN D v).card : ℝ)) + (∑ v, α v * ((secondOutN D v).card : ℝ)) := by
    simp only [mul_add, sum_add_distrib]
  unfold TargetC
  linarith

/-- **FULL LITERAL `CH(3)` CAPSTONE FROM UN-SUBTRACTED `BwdTriOnlyFeasible`:**
Proving `BwdTriOnlyFeasible D α` on every finite `r`-out-regular 3-free digraph `D` and
stationary `α` closes the Caccetta–Häggkvist Conjecture at `q = 3`. -/
theorem literal_CH3_of_bwdTriOnly
    (hFull : ∀ (n r : ℕ) [NeZero n] (D : Fin n → Fin n → Prop) [DecidableRel D]
      (α : Fin n → ℝ), 0 < r → IsQFree D 3 → IsOutRegular D r → IsStationary D r α →
      BwdTriOnlyFeasible D α)
    {G : CH.Digraph} {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (hsize : n ≤ 3 * r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_targetC
    (fun n r _ D _ α hr' hf' hreg' hst' =>
      targetC_of_bwdTriOnlyFeasible hreg' hst' (hFull n r D α hr' hf' hreg' hst'))
    hn hr hloop hdeg hsize

/-- **Exact Lifting Bridge `ResBwdTriFeasible → BwdTriOnlyFeasible`:**
Adding back the canonical half-flow `f_BWD` lifts every residual flow witness (including
our all-non-regular TTF closure and our all-`r` regular acyclic-in-neighborhood closure)
losslessly into `BwdTriOnlyFeasible`. -/
theorem bwdTriOnly_of_resBwdTri {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    {α : V → ℝ} (hf2 : IsQFree D 2) (hst : IsStationary D r α)
    (hres : ResBwdTriFeasible D r α) :
    BwdTriOnlyFeasible D α := by
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  have hrne : (r : ℝ) ≠ 0 := hrp.ne'
  obtain ⟨fA, fN2, hnnA, hnnN, hsuppA, hsuppN, hsup, hcapA, hcapN⟩ := hres
  let fA0 : V → V → V → V → ℝ := fun u v a c =>
    if D u v ∧ a = u ∧ c = v then (∑ x ∈ inN D u ∩ inN D v, α x) / (r : ℝ) else 0
  let fN20 : V → V → V → V → ℝ := fun u v a c =>
    if D u v ∧ D a u ∧ ¬ D a v ∧ c = v then α a / (r : ℝ) else 0
  refine ⟨fun u v a c => fA u v a c + fA0 u v a c,
    fun u v a c => fN2 u v a c + fN20 u v a c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v a c
    refine add_nonneg (hnnA u v a c) ?_
    dsimp only [fA0]; split_ifs
    · exact div_nonneg (sum_nonneg fun x _ => hst.1 x) hrp.le
    · exact le_refl 0
  · intro u v a c
    refine add_nonneg (hnnN u v a c) ?_
    dsimp only [fN20]; split_ifs
    · exact div_nonneg (hst.1 a) hrp.le
    · exact le_refl 0
  · intro u v a c hne
    by_cases h1 : fA u v a c ≠ 0
    · exact hsuppA u v a c h1
    · push Not at h1
      have h2 : fA0 u v a c ≠ 0 := by intro h0; exact hne (by linarith)
      dsimp only [fA0] at h2
      split_ifs at h2 with h
      · rcases h with ⟨huv, rfl, rfl⟩; exact ⟨huv, huv, Or.inl ⟨rfl, rfl⟩⟩
      · exact absurd rfl h2
  · intro u v a c hne
    by_cases h1 : fN2 u v a c ≠ 0
    · exact hsuppN u v a c h1
    · push Not at h1
      have h2 : fN20 u v a c ≠ 0 := by intro h0; exact hne (by linarith)
      dsimp only [fN20] at h2
      split_ifs at h2 with h
      · rcases h with ⟨huv, hau, hnav, rfl⟩
        refine ⟨huv, ?_, Or.inr ⟨hau, rfl⟩⟩
        refine mem_secondOutN.mpr ⟨?_, hnav, u, hau, huv⟩
        rintro rfl
        exact isQFree_asymm (le_refl 2) hf2 hau huv
      · exact absurd rfl h2
  · intro u v huv
    have hA0 : (∑ a, ∑ c, fA0 u v a c) = (∑ x ∈ inN D u ∩ inN D v, α x) / (r : ℝ) := by
      dsimp only [fA0]
      trans (∑ a, if a = u then (∑ x ∈ inN D u ∩ inN D v, α x) / (r : ℝ) else 0)
      · refine sum_congr rfl fun a _ => ?_
        by_cases hau : a = u
        · subst hau
          simp only [↓reduceIte]
          trans (∑ c, if c = v then (∑ x ∈ inN D a ∩ inN D v, α x) / (r : ℝ) else 0)
          · refine sum_congr rfl fun c _ => by simp [huv]
          · rw [sum_ite_eq']; simp only [mem_univ, ↓reduceIte]
        · simp only [hau, ↓reduceIte]
          exact sum_eq_zero fun c _ => by simp only [false_and, and_false, ↓reduceIte]
      · rw [sum_ite_eq']; simp only [mem_univ, ↓reduceIte]
    have hN0 : (∑ a, ∑ c, fN20 u v a c) = (∑ x ∈ inN D u \ inN D v, α x) / (r : ℝ) := by
      dsimp only [fN20]
      have hinner : ∀ a, (∑ c, if D u v ∧ D a u ∧ ¬ D a v ∧ c = v then α a / (r : ℝ) else 0) =
          if D a u ∧ ¬ D a v then α a / (r : ℝ) else 0 := by
        intro a
        by_cases hcond : D a u ∧ ¬ D a v
        · rcases hcond with ⟨hau, hnav⟩
          simp only [hau, hnav, not_false_eq_true, and_self, ↓reduceIte]
          trans (∑ c, if c = v then α a / (r : ℝ) else 0)
          · refine sum_congr rfl fun c _ => by simp only [huv, true_and]
          · rw [sum_ite_eq']; simp only [mem_univ, ↓reduceIte]
        · simp only [hcond, ↓reduceIte]
          refine sum_eq_zero fun c _ => ?_
          split_ifs with h
          · exact absurd ⟨h.2.1, h.2.2.1⟩ hcond
          · rfl
      simp_rw [hinner]
      rw [← sum_filter, ← sum_div]
      congr 2
      ext a; simp [inN, mem_sdiff]
    have hsum0 : (∑ a, ∑ c, fA0 u v a c) + (∑ a, ∑ c, fN20 u v a c) = α u := by
      rw [hA0, hN0, ← add_div, add_comm, sum_sdiff_add_inter, hst.2.2 u,
        mul_div_cancel_left₀ _ hrne]
    simp only [sum_add_distrib]
    linarith [hsup u v huv]
  · intro a c hac
    have hA0 : (∑ u, ∑ v, fA0 u v a c) = (∑ x ∈ inN D a ∩ inN D c, α x) / (r : ℝ) := by
      dsimp only [fA0]
      trans (∑ u, if a = u then (∑ x ∈ inN D u ∩ inN D c, α x) / (r : ℝ) else 0)
      · refine sum_congr rfl fun u _ => ?_
        by_cases hau : a = u
        · subst hau
          simp only [↓reduceIte]
          trans (∑ v, if c = v then (∑ x ∈ inN D a ∩ inN D c, α x) / (r : ℝ) else 0)
          · refine sum_congr rfl fun v _ => ?_
            by_cases hcv : c = v
            · subst hcv; simp [hac]
            · simp [hcv]
          · rw [sum_ite_eq]; simp only [mem_univ, ↓reduceIte]
        · simp only [hau, ↓reduceIte]
          exact sum_eq_zero fun v _ => by simp only [false_and, and_false, ↓reduceIte]
      · rw [sum_ite_eq]; simp only [mem_univ, ↓reduceIte]
    have hcap_sum : resArcCap D r α a c + (∑ x ∈ inN D a ∩ inN D c, α x) / (r : ℝ) = α c := by
      unfold resArcCap
      rw [← add_div, inter_comm, sum_sdiff_add_inter, hst.2.2 c, mul_div_cancel_left₀ _ hrne]
    simp only [sum_add_distrib]
    linarith [hcapA a c hac]
  · intro a c hac
    have hnac : ¬ D a c := (mem_secondOutN.mp hac).2.1
    have hN0 : (∑ u, ∑ v, fN20 u v a c) =
        (((outN D a ∩ inN D c).card : ℝ) / (r : ℝ)) * α a := by
      dsimp only [fN20]
      have hinner : ∀ u, (∑ v, if D u v ∧ D a u ∧ ¬ D a v ∧ c = v then α a / (r : ℝ) else 0) =
          if D a u ∧ D u c then α a / (r : ℝ) else 0 := by
        intro u
        by_cases huc : D a u ∧ D u c
        · rcases huc with ⟨hau, huc'⟩
          simp only [hau, huc', and_self, ↓reduceIte]
          trans (∑ v, if c = v then α a / (r : ℝ) else 0)
          · refine sum_congr rfl fun v _ => ?_
            by_cases hcv : c = v
            · subst hcv; simp only [huc', hnac, not_false_eq_true, and_self, ↓reduceIte]
            · simp only [hcv, and_false, ↓reduceIte]
          · rw [sum_ite_eq]; simp only [mem_univ, ↓reduceIte]
        · simp only [huc, ↓reduceIte]
          refine sum_eq_zero fun v _ => ?_
          split_ifs with h
          · exact absurd ⟨h.2.1, h.2.2.2 ▸ h.1⟩ huc
          · rfl
      simp_rw [hinner]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hset : univ.filter (fun u => D a u ∧ D u c) = outN D a ∩ inN D c := by
        ext u; simp [mem_inter, mem_outN, mem_inN]
      rw [hset]
      ring
    have hcap_sum : resN2Cap D r α a c + (((outN D a ∩ inN D c).card : ℝ) / (r : ℝ)) * α a = α a := by
      unfold resN2Cap
      field_simp [hrne]
      ring
    simp only [sum_add_distrib]
    linarith [hcapN a c hac]

/-- **Exact Hall Duality Bridge for `BwdTriOnlyFeasible` (via `bipartite_flow_of_hall`):**
If every arc subset `S ⊆ A(D)` satisfies `HALL-BWD`
(`2 * ∑ (u, v) ∈ S, α u ≤ ∑ c, |Z_c(S)| * α c + ∑ (a, c) ∈ N₂(S), α a`),
then `BwdTriOnlyFeasible D α` holds. -/
theorem bwdTriOnly_of_hallBwd {D : V → V → Prop} [DecidableRel D] {α : V → ℝ}
    (hαnn : ∀ v, 0 ≤ α v)
    (hHall : ∀ S : Finset (V × V), (∀ p ∈ S, D p.1 p.2) →
      let Z : V → Finset V := fun c =>
        ((S.filter fun p => p.2 = c).image Prod.fst ∪
          ((S.filter fun p => p.2 = c).image Prod.fst).biUnion (inN D)) ∩ inN D c
      let N2S : Finset (V × V) := univ.filter fun q =>
        q.2 ∈ secondOutN D q.1 ∧
        ((∃ v, (q.1, v) ∈ S ∧ D v q.2) ∨ (∃ u, D q.1 u ∧ (u, q.2) ∈ S))
      2 * (∑ p ∈ S, α p.1) ≤ (∑ c, ((Z c).card : ℝ) * α c) + ∑ q ∈ N2S, α q.1) :
    BwdTriOnlyFeasible D α := by
  let L : Finset (V × V) := univ.filter fun p => D p.1 p.2
  let N2all : Finset (V × V) := univ.filter fun q => q.2 ∈ secondOutN D q.1
  let R : Finset (V × V) := L ∪ N2all
  have hdisjLN2 : Disjoint L N2all := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact (mem_secondOutN.mp (mem_filter.mp h2).2).2.1 (mem_filter.mp h1).2
  let E : (V × V) → (V × V) → Prop := fun p q =>
    (q ∈ L ∧ ((q.1 = p.1 ∧ q.2 = p.2) ∨ (D q.1 p.1 ∧ q.2 = p.2))) ∨
    (q ∈ N2all ∧ ((q.1 = p.1 ∧ D p.2 q.2) ∨ (D q.1 p.1 ∧ q.2 = p.2)))
  let s : (V × V) → ℝ := fun p => 2 * α p.1
  let cap : (V × V) → ℝ := fun q => if q ∈ L then α q.2 else α q.1
  have hs : ∀ p ∈ L, 0 ≤ s p := fun p _ => mul_nonneg (by norm_num) (hαnn p.1)
  have hc : ∀ q ∈ R, 0 ≤ cap q := fun q _ => by dsimp only [cap]; split_ifs <;> exact hαnn _
  have hHall_bip : ∀ S : Finset (V × V), S ⊆ L →
      ∑ p ∈ S, s p ≤ ∑ q ∈ R.filter (fun q => ∃ p ∈ S, E p q), cap q := by
    intro S hSL
    have hSarc : ∀ p ∈ S, D p.1 p.2 := fun p hp => (mem_filter.mp (hSL hp)).2
    have hH := hHall S hSarc
    dsimp only at hH
    let Z : V → Finset V := fun c =>
      ((S.filter fun p => p.2 = c).image Prod.fst ∪
        ((S.filter fun p => p.2 = c).image Prod.fst).biUnion (inN D)) ∩ inN D c
    let ZL : Finset (V × V) := L.filter fun q => q.1 ∈ Z q.2
    let N2S : Finset (V × V) := univ.filter fun q =>
      q.2 ∈ secondOutN D q.1 ∧
      ((∃ v, (q.1, v) ∈ S ∧ D v q.2) ∨ (∃ u, D q.1 u ∧ (u, q.2) ∈ S))
    have hdisjZN : Disjoint ZL N2S := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact (mem_secondOutN.mp (mem_filter.mp h2).2.1).2.1 (mem_filter.mp (mem_filter.mp h1).1).2
    have hsub : ZL ∪ N2S ⊆ R.filter (fun q => ∃ p ∈ S, E p q) := by
      intro q hq
      refine mem_filter.mpr ⟨?_, ?_⟩
      · rcases mem_union.mp hq with hZ | hN
        · exact mem_union_left _ (mem_filter.mp hZ).1
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ q, (mem_filter.mp hN).2.1⟩)
      · rcases mem_union.mp hq with hZ | hN
        · obtain ⟨hqL, hqZ⟩ := mem_filter.mp hZ
          rcases mem_union.mp (mem_inter.mp hqZ).1 with h1 | h2
          · obtain ⟨p, hp, hp1⟩ := mem_image.mp h1
            obtain ⟨hpS, hp2⟩ := mem_filter.mp hp
            exact ⟨p, hpS, Or.inl ⟨hqL, Or.inl ⟨hp1.symm, hp2.symm⟩⟩⟩
          · obtain ⟨u, huImg, hqu⟩ := mem_biUnion.mp h2
            obtain ⟨p, hp, hp1⟩ := mem_image.mp huImg
            obtain ⟨hpS, hp2⟩ := mem_filter.mp hp
            exact ⟨p, hpS, Or.inl ⟨hqL, Or.inr ⟨hp1 ▸ mem_inN.mp hqu, hp2.symm⟩⟩⟩
        · obtain ⟨hqN2, hqReach⟩ := (mem_filter.mp hN).2
          have hqM : q ∈ N2all := mem_filter.mpr ⟨mem_univ q, hqN2⟩
          rcases hqReach with ⟨v, hvS, hvq⟩ | ⟨u, hqu, huS⟩
          · exact ⟨(q.1, v), hvS, Or.inr ⟨hqM, Or.inl ⟨rfl, hvq⟩⟩⟩
          · exact ⟨(u, q.2), huS, Or.inr ⟨hqM, Or.inr ⟨hqu, rfl⟩⟩⟩
    have hsumZ : (∑ c, ((Z c).card : ℝ) * α c) = ∑ q ∈ ZL, cap q := by
      have h1 : (∑ q ∈ ZL, cap q) = ∑ q ∈ ZL, α q.2 :=
        sum_congr rfl fun q hq => by simp [cap, (mem_filter.mp hq).1]
      rw [h1]
      have h2 : (∑ q ∈ ZL, α q.2) = ∑ c : V, ∑ a : V, if a ∈ Z c then α c else 0 := by
        have h3 : (∑ q ∈ ZL, α q.2) = ∑ p : V × V, if p.1 ∈ Z p.2 then α p.2 else 0 := by
          rw [← sum_filter]
          congr 1; ext q
          simp only [ZL, L, mem_filter, mem_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro hqZ; exact ⟨mem_inN.mp (mem_inter.mp hqZ).2, hqZ⟩
        rw [h3, Fintype.sum_prod_type_right]
      rw [h2]
      refine sum_congr rfl fun c _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hset : univ.filter (fun a => a ∈ Z c) = Z c := by ext a; simp
      rw [hset]
    have hsumN : (∑ q ∈ N2S, α q.1) = ∑ q ∈ N2S, cap q := by
      refine sum_congr rfl fun q hq => ?_
      have hqN : q ∈ N2all := mem_filter.mpr ⟨mem_univ q, (mem_filter.mp hq).2.1⟩
      have hnotL : q ∉ L := Finset.disjoint_right.mp hdisjLN2 hqN
      simp [cap, hnotL]
    have hmono : ∑ q ∈ ZL ∪ N2S, cap q ≤ ∑ q ∈ R.filter (fun q => ∃ p ∈ S, E p q), cap q :=
      sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => hc q (mem_filter.mp hq).1
    have hSup : ∑ p ∈ S, s p = 2 * ∑ p ∈ S, α p.1 := by
      dsimp only [s]; rw [← mul_sum]
    rw [sum_union hdisjZN] at hmono
    linarith
  obtain ⟨g, hg_nn, hg_supp, hg_sup, hg_cap⟩ := bipartite_flow_of_hall L R E s cap hs hc hHall_bip
  let fA : V → V → V → V → ℝ := fun u v a c => if (a, c) ∈ L then g (u, v) (a, c) else 0
  let fN2 : V → V → V → V → ℝ := fun u v a c => if (a, c) ∈ N2all then g (u, v) (a, c) else 0
  refine ⟨fA, fN2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v a c; dsimp only [fA]; split_ifs <;> [exact hg_nn _ _; exact le_refl 0]
  · intro u v a c; dsimp only [fN2]; split_ifs <;> [exact hg_nn _ _; exact le_refl 0]
  · intro u v a c hne
    dsimp only [fA] at hne
    split_ifs at hne with hL
    · obtain ⟨hpL, _, hE⟩ := hg_supp (u, v) (a, c) hne
      rcases hE with ⟨_, hcond⟩ | ⟨hN, _⟩
      · exact ⟨(mem_filter.mp hpL).2, (mem_filter.mp hL).2, hcond⟩
      · exact absurd hN (Finset.disjoint_left.mp hdisjLN2 hL)
    · exact absurd rfl hne
  · intro u v a c hne
    dsimp only [fN2] at hne
    split_ifs at hne with hN
    · obtain ⟨hpL, _, hE⟩ := hg_supp (u, v) (a, c) hne
      rcases hE with ⟨hL, _⟩ | ⟨_, hcond⟩
      · exact absurd hL (Finset.disjoint_right.mp hdisjLN2 hN)
      · exact ⟨(mem_filter.mp hpL).2, (mem_filter.mp hN).2, hcond⟩
    · exact absurd rfl hne
  · intro u v huv
    have hA : (∑ a, ∑ c, fA u v a c) = ∑ q ∈ L, g (u, v) q := by
      rw [← Fintype.sum_prod_type']
      dsimp only [fA]
      rw [← sum_filter]
      congr 1; ext q; simp
    have hN : (∑ a, ∑ c, fN2 u v a c) = ∑ q ∈ N2all, g (u, v) q := by
      rw [← Fintype.sum_prod_type']
      dsimp only [fN2]
      rw [← sum_filter]
      congr 1; ext q; simp
    rw [hA, hN, ← sum_union hdisjLN2]
    exact hg_sup (u, v) (mem_filter.mpr ⟨mem_univ _, huv⟩)
  · intro a c hac
    have hL : (a, c) ∈ L := mem_filter.mpr ⟨mem_univ _, hac⟩
    have hsum : (∑ u, ∑ v, fA u v a c) = ∑ p ∈ L, g p (a, c) := by
      dsimp only [fA]
      simp only [hL, ↓reduceIte]
      rw [← Fintype.sum_prod_type']
      symm
      refine sum_subset (subset_univ L) fun p _ hpnot => ?_
      by_contra hne
      exact hpnot (hg_supp p (a, c) hne).1
    rw [hsum]
    have hcap := hg_cap (a, c) (mem_union_left _ hL)
    simpa [cap, hL] using hcap
  · intro a c hac
    have hN : (a, c) ∈ N2all := mem_filter.mpr ⟨mem_univ _, hac⟩
    have hnotL : (a, c) ∉ L := Finset.disjoint_right.mp hdisjLN2 hN
    have hsum : (∑ u, ∑ v, fN2 u v a c) = ∑ p ∈ L, g p (a, c) := by
      dsimp only [fN2]
      simp only [hN, ↓reduceIte]
      rw [← Fintype.sum_prod_type']
      symm
      refine sum_subset (subset_univ L) fun p _ hpnot => ?_
      by_contra hne
      exact hpnot (hg_supp p (a, c) hne).1
    rw [hsum]
    have hcap := hg_cap (a, c) (mem_union_right _ hN)
    simpa [cap, hnotL] using hcap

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

/-- `MF-TC(c)` for ANY `c` implies `TargetC` in 4 lines (at `U = univ`). -/
theorem targetC_of_mfTC {D : V → V → Prop} [DecidableRel D] {r : ℕ} {c : ℝ} {α : V → ℝ}
    (hreg : IsOutRegular D r) (hst : IsStationary D r α) (hTCc : MFTC D r c α) :
    TargetC D r α := by
  have huniv := hTCc univ
  simp only [inter_univ] at huniv
  have hreg' : ∀ u, (outN D u).card = r := hreg
  simp_rw [hreg'] at huniv
  have hL : c * (∑ u, α u * (r : ℝ)) = c * (r : ℝ) := by
    rw [← sum_mul, hst.2.1, one_mul]
  have hR : (∑ u, α u * ((c - 2) * (r : ℝ) + ((inN D u).card : ℝ) + ((secondOutN D u).card : ℝ))) =
      (c - 2) * (r : ℝ) + ∑ u, α u * (((inN D u).card : ℝ) + ((secondOutN D u).card : ℝ)) := by
    have hpt : ∀ u,
        α u * ((c - 2) * (r : ℝ) + ((inN D u).card : ℝ) + ((secondOutN D u).card : ℝ)) =
        α u * ((c - 2) * (r : ℝ)) +
          α u * (((inN D u).card : ℝ) + ((secondOutN D u).card : ℝ)) := fun u => by ring
    simp_rw [hpt, sum_add_distrib]
    rw [← sum_mul, hst.2.1, one_mul]
  unfold TargetC
  linarith

/-- **FULL LITERAL `CH(3)` CAPSTONE FROM `MF-TC(c)` (e.g. `c = 3`):**
Proving `MFTC D r c α` for any fixed `c` (such as `c = 3`) on every finite `r`-out-regular
3-free digraph `D` and stationary `α` closes the Caccetta–Häggkvist Conjecture at `q = 3`. -/
theorem literal_CH3_of_mfTC (c : ℝ)
    (hMF : ∀ (n r : ℕ) [NeZero n] (D : Fin n → Fin n → Prop) [DecidableRel D]
      (α : Fin n → ℝ), 0 < r → IsQFree D 3 → IsOutRegular D r → IsStationary D r α →
      MFTC D r c α)
    {G : CH.Digraph} {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (hsize : n ≤ 3 * r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_targetC
    (fun n r _ D _ α hr' hf' hreg' hst' =>
      targetC_of_mfTC hreg' hst' (hMF n r D α hr' hf' hreg' hst'))
    hn hr hloop hdeg hsize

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

/-- **8-Line Cauchy–Schwarz + AM–GM Proof of Full One-Sided `MF-1` for ALL
Transitive-Triangle-Free Eulerian Digraphs (`thm:charge-relay`(iv)):**
Every finite transitive-triangle-free Eulerian oriented digraph `D` (arbitrary non-regular
degrees `d_v`!) satisfies `∑ u ∈ U, |N₂⁺(u)| ≥ e_D(U)` for EVERY vertex subset `U ⊆ V`. -/
theorem mf1_of_eulerian_noTransitiveTriangle {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (heul : IsEulerian D)
    (hnoTT : ∀ a b c, D a b → D b c → ¬ D a c) :
    MF1 D := by
  intro U
  -- Step 1: Pointwise AM–GM bound for each `u ∈ U`:
  -- `|N₂⁺(u)| + ∑ v ∈ outN D u ∩ U, |N₂⁺(v)| / |inN D v ∩ U| ≥ 2 * |outN D u ∩ U|`.
  have hpt : ∀ u ∈ U,
      2 * ((outN D u ∩ U).card : ℝ) ≤
        ((secondOutN D u).card : ℝ) +
        ∑ v ∈ outN D u ∩ U, ((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ) := by
    intro u huU
    let Xu : Finset V := outN D u ∩ U
    let Cu : Finset V := Xu.biUnion (outN D)
    have hCu_sub : Cu ⊆ secondOutN D u := by
      intro c hc
      obtain ⟨v, hvX, hvc⟩ := mem_biUnion.mp hc
      have huv : D u v := mem_outN.mp (mem_inter.mp hvX).1
      have hvc' : D v c := mem_outN.mp hvc
      refine mem_secondOutN.mpr ⟨?_, hnoTT u v c huv hvc', v, huv, hvc'⟩
      rintro rfl
      exact isQFree_asymm (le_refl 2) hf2 huv hvc'
    have hCu_le : (Cu.card : ℝ) ≤ ((secondOutN D u).card : ℝ) := by
      exact_mod_cast card_le_card hCu_sub
    have hbv_pos : ∀ v ∈ Xu, (0 : ℝ) < ((inN D v ∩ U).card : ℝ) := fun v hv => by
      have : 0 < (inN D v ∩ U).card :=
        Finset.card_pos.mpr ⟨u, mem_inter.mpr ⟨mem_inN.mpr (mem_outN.mp (mem_inter.mp hv).1), huU⟩⟩
      exact_mod_cast this
    have hdv_ge_bv : ∀ v ∈ Xu, ((inN D v ∩ U).card : ℝ) ≤ ((outN D v).card : ℝ) := fun v _ => by
      rw [heul v]
      exact_mod_cast card_le_card inter_subset_left
    have hdv_pos : ∀ v ∈ Xu, (0 : ℝ) < ((outN D v).card : ℝ) := fun v hv =>
      lt_of_lt_of_le (hbv_pos v hv) (hdv_ge_bv v hv)
    -- `TTF-Q` pointwise lower bound `|N₂⁺(v)| ≥ (∑ c ∈ outN D v, d⁺(c)) / d⁺(v)`.
    have httfq : ∀ v ∈ Xu,
        (∑ c ∈ outN D v, ((outN D c).card : ℝ)) / ((outN D v).card : ℝ) ≤
        ((secondOutN D v).card : ℝ) := by
      intro v hv
      rw [div_le_iff₀ (hdv_pos v hv)]
      have hnat : ∑ c ∈ outN D v, (outN D c).card ≤ (secondOutN D v).card * (outN D v).card := by
        have hstep : ∀ c ∈ outN D v, (outN D c).card ≤ (secondOutN D v).card := by
          intro c hc
          refine card_le_card fun w hw => ?_
          have hvc : D v c := mem_outN.mp hc
          have hcw : D c w := mem_outN.mp hw
          refine mem_secondOutN.mpr ⟨?_, hnoTT v c w hvc hcw, c, hvc, hcw⟩
          rintro rfl
          exact isQFree_asymm (le_refl 2) hf2 hvc hcw
        calc
          ∑ c ∈ outN D v, (outN D c).card ≤ ∑ _c ∈ outN D v, (secondOutN D v).card :=
            sum_le_sum hstep
          _ = (outN D v).card * (secondOutN D v).card := by rw [sum_const, smul_eq_mul]
          _ = (secondOutN D v).card * (outN D v).card := mul_comm _ _
      exact_mod_cast hnat
    -- Chain the two Cauchy–Schwarz inequalities!
    have hS : (Xu.card : ℝ) ^ 2 ≤
        (Cu.card : ℝ) *
          ∑ v ∈ Xu, ((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ) := by
      -- Step A: `∑ v ∈ Xu, |N₂⁺(v)| / b_v ≥ ∑ c ∈ Cu, (inN D c ∩ Xu).card * ∑ v ∈ inN D c ∩ Xu, 1/(b_v * d_v)`
      have hstep1 :
          ∑ c ∈ Cu, ((inN D c ∩ Xu).card : ℝ) *
            ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) ≤
          ∑ v ∈ Xu, ((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ) := by
        have h1 :
            ∑ v ∈ Xu, (∑ c ∈ outN D v, ((outN D c).card : ℝ)) /
              (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) ≤
            ∑ v ∈ Xu, ((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ) := by
          refine sum_le_sum fun v hv => ?_
          have hq := httfq v hv
          rw [div_mul_eq_div_div_swap]
          exact div_le_div_of_nonneg_right hq (hbv_pos v hv).le
        have h2 :
            (∑ v ∈ Xu, (∑ c ∈ outN D v, ((outN D c).card : ℝ)) /
              (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
            ∑ c ∈ Cu, ((outN D c).card : ℝ) *
              ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
          have hL :
              (∑ v ∈ Xu, (∑ c ∈ outN D v, ((outN D c).card : ℝ)) /
                (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
              ∑ v ∈ Xu, ∑ c ∈ Cu, if D v c then
                ((outN D c).card : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))
              else 0 := by
            refine sum_congr rfl fun v hv => ?_
            rw [sum_div, ← sum_filter]
            congr 1
            ext c
            simp only [Cu, mem_filter, mem_biUnion, mem_outN]
            constructor
            · intro hvc; exact ⟨⟨v, hv, hvc⟩, hvc⟩
            · exact fun h => h.2
          have hR :
              (∑ c ∈ Cu, ((outN D c).card : ℝ) *
                ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
              ∑ c ∈ Cu, ∑ v ∈ Xu, if D v c then
                ((outN D c).card : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))
              else 0 := by
            refine sum_congr rfl fun c _ => ?_
            rw [mul_sum, ← sum_filter]
            have hset : Xu.filter (fun v => D v c) = inN D c ∩ Xu := by
              ext v; simp [mem_inter, mem_inN, and_comm]
            rw [hset]
            refine sum_congr rfl fun v _ => by ring
          rw [hL, hR, sum_comm]
        have h3 :
            ∑ c ∈ Cu, ((inN D c ∩ Xu).card : ℝ) *
              ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) ≤
            ∑ c ∈ Cu, ((outN D c).card : ℝ) *
              ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
          refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ ?_
          · rw [heul c]
            exact_mod_cast card_le_card inter_subset_left
          · exact sum_nonneg fun v hv => by
              have hvX := (mem_inter.mp hv).2
              exact div_nonneg zero_le_one (mul_pos (hbv_pos v hvX) (hdv_pos v hvX)).le
        linarith
      -- Elementary 6-line Cauchy–Schwarz: `(∑ x ∈ s, f x)² ≤ |s| * ∑ x ∈ s, (f x)²`!
      have hcs_gen : ∀ (s : Finset V) (f : V → ℝ),
          (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
        intro s f
        have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
          sum_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg _
        have hexp : (∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2) =
            2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2) - 2 * (∑ x ∈ s, f x) ^ 2 := by
          have h1 : ∀ x, (∑ y ∈ s, (f x - f y) ^ 2) =
              (s.card : ℝ) * (f x) ^ 2 - (2 * ∑ y ∈ s, f y) * f x + ∑ y ∈ s, (f y) ^ 2 := by
            intro x
            have hpt : ∀ y, (f x - f y) ^ 2 = (f x) ^ 2 - (2 * f x) * f y + (f y) ^ 2 := fun y => by ring
            simp_rw [hpt, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
            ring
          simp_rw [h1, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
          ring
        linarith
      -- Step B: Cauchy–Schwarz #1 on each `inN D c ∩ Xu`!
      have hcs1 : ∀ c ∈ Cu,
          (∑ v ∈ inN D c ∩ Xu,
            (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) ^ 2 ≤
          ((inN D c ∩ Xu).card : ℝ) *
            ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
        intro c _
        have hsq := hcs_gen (inN D c ∩ Xu)
          (fun v => (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)))
        have hsimp :
            (∑ v ∈ inN D c ∩ Xu,
              ((1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) ^ 2) =
            ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
          refine sum_congr rfl fun v hv => ?_
          have hpos : 0 ≤ ((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ) :=
            (mul_pos (hbv_pos v (mem_inter.mp hv).2) (hdv_pos v (mem_inter.mp hv).2)).le
          rw [div_pow, one_pow, Real.sq_sqrt hpos]
        rwa [hsimp] at hsq
      -- Step C: Cauchy–Schwarz #2 on `Cu`!
      have hcs2 :
          (∑ c ∈ Cu, ∑ v ∈ inN D c ∩ Xu,
            (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) ^ 2 ≤
          (Cu.card : ℝ) *
            ∑ c ∈ Cu, (∑ v ∈ inN D c ∩ Xu,
              (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) ^ 2 :=
        hcs_gen Cu _
      -- Step D: Swap sum inside the square to get `≥ |Xu|`!
      have hswap_inner :
          (Xu.card : ℝ) ≤
          ∑ c ∈ Cu, ∑ v ∈ inN D c ∩ Xu,
            (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
        have hswap :
            (∑ c ∈ Cu, ∑ v ∈ inN D c ∩ Xu,
              (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
            ∑ v ∈ Xu, ((outN D v).card : ℝ) /
              Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
          have hL :
              (∑ c ∈ Cu, ∑ v ∈ inN D c ∩ Xu,
                (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
              ∑ c ∈ Cu, ∑ v ∈ Xu, if D v c then
                (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) else 0 := by
            refine sum_congr rfl fun c _ => ?_
            rw [← sum_filter]
            congr 1
            ext v; simp [mem_inter, mem_inN, and_comm]
          have hR :
              (∑ v ∈ Xu, ((outN D v).card : ℝ) /
                Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
              ∑ v ∈ Xu, ∑ c ∈ Cu, if D v c then
                (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) else 0 := by
            refine sum_congr rfl fun v hv => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            have hset : Cu.filter (fun c => D v c) = outN D v := by
              ext c
              simp only [Cu, mem_filter, mem_biUnion, mem_outN]
              constructor
              · exact fun h => h.2
              · intro hvc; exact ⟨⟨v, hv, hvc⟩, hvc⟩
            rw [hset]
            ring
          rw [hL, hR, sum_comm]
        rw [hswap]
        calc
          (Xu.card : ℝ) = ∑ _v ∈ Xu, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ v ∈ Xu, ((outN D v).card : ℝ) /
                Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
              refine sum_le_sum fun v hv => ?_
              have hdp := hdv_pos v hv
              have hbp := hbv_pos v hv
              have hsq_pos : 0 < Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) :=
                Real.sqrt_pos.mpr (mul_pos hbp hdp)
              rw [le_div_iff₀ hsq_pos, one_mul]
              have hle : ((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ) ≤
                  ((outN D v).card : ℝ) ^ 2 := by
                rw [sq]
                exact mul_le_mul_of_nonneg_right (hdv_ge_bv v hv) hdp.le
              calc
                Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))
                    ≤ Real.sqrt (((outN D v).card : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
                _ = ((outN D v).card : ℝ) := Real.sqrt_sq hdp.le
      have hsq_mono : (Xu.card : ℝ) ^ 2 ≤
          (∑ c ∈ Cu, ∑ v ∈ inN D c ∩ Xu,
            (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hswap_inner 2
      have hcomb1 :
          (Cu.card : ℝ) *
            ∑ c ∈ Cu, (∑ v ∈ inN D c ∩ Xu,
              (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) ^ 2 ≤
          (Cu.card : ℝ) *
            ∑ v ∈ Xu, ((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ) :=
        mul_le_mul_of_nonneg_left ((sum_le_sum hcs1).trans hstep1) (Nat.cast_nonneg _)
      linarith
    -- AM–GM: `a² ≤ x * y → 2 * a ≤ x + y` for `x, y ≥ 0`!
    have hynn : 0 ≤ ∑ v ∈ Xu, ((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ) :=
      sum_nonneg fun v hv => div_nonneg (Nat.cast_nonneg _) (hbv_pos v hv).le
    have hprod : (Xu.card : ℝ) ^ 2 ≤
        ((secondOutN D u).card : ℝ) *
          ∑ v ∈ Xu, ((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ) :=
      hS.trans (mul_le_mul_of_nonneg_right hCu_le hynn)
    have hsq_nonneg : 0 ≤ (((secondOutN D u).card : ℝ) -
        ∑ v ∈ Xu, ((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) ^ 2 := sq_nonneg _
    have hsum_sq : (2 * (Xu.card : ℝ)) ^ 2 ≤
        (((secondOutN D u).card : ℝ) +
          ∑ v ∈ Xu, ((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) ^ 2 := by
      nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) Xu.card, Nat.cast_nonneg (α := ℝ) (secondOutN D u).card]
  -- Step 2: Sum `hpt` over `u ∈ U` and re-index the double sum!
  have hsum := sum_le_sum hpt
  rw [← mul_sum, sum_add_distrib] at hsum
  have hsecond :
      (∑ u ∈ U, ∑ v ∈ outN D u ∩ U,
        ((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) ≤
      ∑ v ∈ U, ((secondOutN D v).card : ℝ) := by
    have hswap :
        (∑ u ∈ U, ∑ v ∈ outN D u ∩ U,
          ((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) =
        ∑ v ∈ U, ((inN D v ∩ U).card : ℝ) *
          (((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) := by
      have hL :
          (∑ u ∈ U, ∑ v ∈ outN D u ∩ U,
            ((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) =
          ∑ u ∈ U, ∑ v ∈ U, if D u v then
            ((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ) else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter]
        congr 1
        ext v; simp [mem_inter, mem_outN, and_comm]
      have hR :
          (∑ v ∈ U, ((inN D v ∩ U).card : ℝ) *
            (((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ))) =
          ∑ v ∈ U, ∑ u ∈ U, if D u v then
            ((secondOutN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ) else 0 := by
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hset : U.filter (fun u => D u v) = inN D v ∩ U := by
          ext u; simp [mem_inter, mem_inN, and_comm]
        rw [hset]
      rw [hL, hR, sum_comm]
    rw [hswap]
    refine sum_le_sum fun v _ => ?_
    by_cases h0 : (inN D v ∩ U).card = 0
    · simp [h0, Nat.cast_nonneg]
    · have hne : ((inN D v ∩ U).card : ℝ) ≠ 0 := by exact_mod_cast h0
      rw [mul_div_cancel₀ _ hne]
  have hreal : (∑ u ∈ U, ((outN D u ∩ U).card : ℝ)) ≤ ∑ u ∈ U, ((secondOutN D u).card : ℝ) := by
    linarith
  exact_mod_cast hreal

/-- **Universal Pointwise Subset Second-Neighborhood Bound (`thm:peeling-acyclic`(i)):**
On any `r`-out-regular oriented digraph `D`, for every `U : Finset V`, every `u ∈ U`, and
every `y₀ ∈ outN D u ∩ U`, we have `|outN D u ∩ U| - |outN D y₀ ∩ (outN D u ∩ U)| ≤ |N₂⁺(u)|`. -/
theorem pointwise_subset_secondOutN {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hf2 : IsQFree D 2) (hreg : IsOutRegular D r) (U : Finset V) (u : V)
    {y₀ : V} (hy₀ : y₀ ∈ outN D u ∩ U) :
    (outN D u ∩ U).card ≤ (secondOutN D u).card + (outN D y₀ ∩ (outN D u ∩ U)).card := by
  have huy : D u y₀ := mem_outN.mp (mem_inter.mp hy₀).1
  have hsub : outN D y₀ \ outN D u ⊆ secondOutN D u := by
    intro w hw
    obtain ⟨hyw, hnuw⟩ := mem_sdiff.mp hw
    have hyw' : D y₀ w := mem_outN.mp hyw
    refine mem_secondOutN.mpr ⟨?_, fun huw => hnuw (mem_outN.mpr huw), y₀, huy, hyw'⟩
    rintro rfl
    exact isQFree_asymm (le_refl 2) hf2 huy hyw'
  have h1 : (outN D y₀ \ outN D u).card ≤ (secondOutN D u).card := card_le_card hsub
  have h2 := card_sdiff_add_card_inter (outN D y₀) (outN D u)
  rw [hreg y₀] at h2
  -- Split `outN D y₀ ∩ outN D u` into `(outN D y₀ ∩ (outN D u ∩ U))` and `(outN D y₀ ∩ (outN D u \ U))`!
  have hsplit : outN D y₀ ∩ outN D u ⊆
      (outN D y₀ ∩ (outN D u ∩ U)) ∪ (outN D u \ U) := by
    intro w hw
    obtain ⟨hyw, huw⟩ := mem_inter.mp hw
    by_cases hwU : w ∈ U
    · exact mem_union_left _ (mem_inter.mpr ⟨hyw, mem_inter.mpr ⟨huw, hwU⟩⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨huw, hwU⟩)
  have h3 : (outN D y₀ ∩ outN D u).card ≤
      (outN D y₀ ∩ (outN D u ∩ U)).card + (outN D u \ U).card :=
    (card_le_card hsplit).trans (card_union_le _ _)
  have h4 := card_sdiff_add_card_inter (outN D u) U
  rw [hreg u] at h4
  omega

/-- **Unconditional Acyclic-Out-Neighborhood Closure of `MF-1` (`thm:peeling-acyclic`(ii)(a)):**
On every `r`-out-regular oriented digraph `D`, every subset `U ⊆ V` whose out-neighborhoods
`D[outN D u ∩ U]` all admit a sink (in particular, EVERY acyclic induced subdigraph `D[U]`,
including arbitrarily large transitive tournaments `TT_k`!) satisfies `MF-1` on `U`. -/
theorem mf1_of_acyclic_outN_subset {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hf2 : IsQFree D 2) (hreg : IsOutRegular D r) (U : Finset V)
    (hsink : ∀ u ∈ U, (outN D u ∩ U).Nonempty →
      ∃ y₀ ∈ outN D u ∩ U, outN D y₀ ∩ (outN D u ∩ U) = ∅) :
    (∑ u ∈ U, (outN D u ∩ U).card) ≤ ∑ u ∈ U, (secondOutN D u).card := by
  refine sum_le_sum fun u hu => ?_
  rcases (outN D u ∩ U).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, card_empty]; exact Nat.zero_le _
  · obtain ⟨y₀, hy₀, h0⟩ := hsink u hu hne
    have hpt := pointwise_subset_secondOutN hf2 hreg U u hy₀
    rw [h0, card_empty, add_zero] at hpt
    exact hpt

/-- **2-Line Acyclic-Out-Neighborhood Closure of `TargetC` (`cor:acyclic-out-ch3`):**
Every finite non-regular `r`-out-regular (`r ≥ 1`) oriented digraph whose out-neighborhoods
`D[outN D u]` each admit a sink (allowing arbitrary transitive triangles up to full `TT_r`!)
satisfies `TargetC D r α` immediately from `pointwise_subset_secondOutN` + `theoremJ_stationary_inDeg`. -/
theorem targetC_of_acyclic_outN {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    {α : V → ℝ} (hf2 : IsQFree D 2) (hreg : IsOutRegular D r) (hst : IsStationary D r α)
    (hsink : ∀ u : V, ∃ y₀ ∈ outN D u, outN D y₀ ∩ outN D u = ∅) :
    TargetC D r α := by
  have hJ := theoremJ_stationary_inDeg hr hreg hst
  have hN2 : (r : ℝ) ≤ ∑ v, α v * ((secondOutN D v).card : ℝ) := by
    have hpt : ∀ v, α v * (r : ℝ) ≤ α v * ((secondOutN D v).card : ℝ) := by
      intro v
      obtain ⟨y₀, hy₀, h0⟩ := hsink v
      have hp := pointwise_subset_secondOutN hf2 hreg univ v
        (by simpa [inter_univ] using hy₀)
      simp only [inter_univ, hreg v, h0, card_empty, add_zero] at hp
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (hst.1 v)
    calc
      (r : ℝ) = (∑ v, α v) * (r : ℝ) := by rw [hst.2.1, one_mul]
      _ = ∑ v, α v * (r : ℝ) := sum_mul ..
      _ ≤ ∑ v, α v * ((secondOutN D v).card : ℝ) := sum_le_sum fun v _ => hpt v
  have hsplit : (∑ v, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ))) =
      (∑ v, α v * ((inN D v).card : ℝ)) + (∑ v, α v * ((secondOutN D v).card : ℝ)) := by
    simp only [mul_add, sum_add_distrib]
  unfold TargetC
  linarith

/-- Every nonempty finite set of at most `3` vertices in a `3`-free digraph admits a sink. -/
lemma exists_sink_of_isQFree3_card_le_three {D : V → V → Prop} [DecidableRel D]
    (hf3 : IsQFree D 3) {S : Finset V} (hne : S.Nonempty) (hcard : S.card ≤ 3) :
    ∃ y₀ ∈ S, outN D y₀ ∩ S = ∅ := by
  by_contra hno
  push Not at hno
  have hnext : ∀ x ∈ S, ∃ y ∈ S, D x y := by
    intro x hx
    obtain ⟨y, hy⟩ := hno x hx
    exact ⟨y, (mem_inter.mp hy).2, mem_outN.mp (mem_inter.mp hy).1⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x₁, hx₁, h01⟩ := hnext x₀ hx₀
  obtain ⟨x₂, hx₂, h12⟩ := hnext x₁ hx₁
  obtain ⟨x₃, hx₃, h23⟩ := hnext x₂ hx₂
  have hne01 : x₀ ≠ x₁ := fun h => isQFree_irrefl (by omega) hf3 x₀ (h ▸ h01)
  have hne12 : x₁ ≠ x₂ := fun h => isQFree_irrefl (by omega) hf3 x₁ (h ▸ h12)
  have hne02 : x₀ ≠ x₂ := fun h => isQFree_asymm (by omega) hf3 h01 (h ▸ h12)
  have hne23 : x₂ ≠ x₃ := fun h => isQFree_irrefl (by omega) hf3 x₂ (h ▸ h23)
  have hne13 : x₁ ≠ x₃ := fun h => isQFree_asymm (by omega) hf3 h12 (h ▸ h23)
  have hne03 : x₀ ≠ x₃ := fun h => isQFree_no_tri hf3 h01 h12 (h ▸ h23)
  have hsub : ({x₀, x₁, x₂, x₃} : Finset V) ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({x₀, x₁, x₂, x₃} : Finset V).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hne23]
    · simp [hne12, hne13]
    · simp [hne01, hne02, hne03]
  have hle := card_le_card hsub
  omega

/-- **5-Line Standalone Proof of Full Literal `CH(3)` for ALL `r ≤ 3` (`cor:acyclic-out-ch3`):**
Every `3`-free digraph of minimum out-degree `r ∈ {1, 2, 3}` on `n ≤ 3r` vertices has a
directed cycle of length at most `⌈n / r⌉`! -/
theorem literal_CH3_of_r_le_three {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hr3 : r ≤ 3)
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
  have hTC : TargetC D' r α :=
    targetC_of_acyclic_outN hr (fun k hk h => hfree' k hk (by omega)) hreg' hst fun u =>
      exists_sink_of_isQFree3_card_le_three hfree'
        (Finset.card_pos.mp (by rw [hreg' u]; exact hr))
        (by rw [hreg' u]; exact hr3)
  have hgt := order_gt_three_mul_of_targetC hfree' hreg' hst.1 hst.2.1 hTC
  rw [Fintype.card_fin] at hgt
  omega

/-- **General All-Eulerian Cauchy–Schwarz Master Inequality (`thm:charge-relay`(iv), arbitrary
non-regular degrees & arbitrary transitive triangles!):**
For EVERY finite Eulerian oriented digraph `D` and EVERY vertex subset `U ⊆ V`, letting
`s_u := |((outN D u ∩ U).biUnion (outN D)) ∩ outN D u|` and
`tt(v) := ∑ c ∈ outN D v, (outN D c ∩ outN D v).card`, we have
`2 * ∑ v ∈ U, √(|inN D v ∩ U| * d⁺(v)) ≤ 2 * ∑ u ∈ U, |N₂⁺(u)| + ∑ u ∈ U, s_u + ∑ v ∈ U, if |inN D v ∩ U| = 0 then 0 else tt(v) / d⁺(v)`. -/
theorem eulerian_cauchySchwarz_master {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (heul : IsEulerian D) (U : Finset V) :
    2 * ∑ v ∈ U, Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) ≤
      2 * (∑ u ∈ U, ((secondOutN D u).card : ℝ)) +
      (∑ u ∈ U, ((((outN D u ∩ U).biUnion (outN D)) ∩ outN D u).card : ℝ)) +
      ∑ v ∈ U,
        if (inN D v ∩ U).card = 0 then 0
        else ((∑ c ∈ outN D v, (outN D c ∩ outN D v).card : ℕ) : ℝ) / ((outN D v).card : ℝ) := by
  let tt : V → ℝ := fun v => ((∑ c ∈ outN D v, (outN D c ∩ outN D v).card : ℕ) : ℝ)
  have hpt : ∀ u ∈ U,
      2 * ∑ v ∈ outN D u ∩ U,
          Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) ≤
        ((secondOutN D u).card : ℝ) +
        ((((outN D u ∩ U).biUnion (outN D)) ∩ outN D u).card : ℝ) +
        ∑ v ∈ outN D u ∩ U,
          (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
            ((inN D v ∩ U).card : ℝ) := by
    intro u huU
    let Xu : Finset V := outN D u ∩ U
    let Cu : Finset V := Xu.biUnion (outN D)
    have hCu_le : (Cu.card : ℝ) ≤
        ((secondOutN D u).card : ℝ) + ((Cu ∩ outN D u).card : ℝ) := by
      have hsub : Cu \ outN D u ⊆ secondOutN D u := by
        intro c hc
        obtain ⟨hcC, hnu⟩ := mem_sdiff.mp hc
        obtain ⟨v, hvX, hvc⟩ := mem_biUnion.mp hcC
        have huv : D u v := mem_outN.mp (mem_inter.mp hvX).1
        have hvc' : D v c := mem_outN.mp hvc
        refine mem_secondOutN.mpr ⟨?_, fun huc => hnu (mem_outN.mpr huc), v, huv, hvc'⟩
        rintro rfl
        exact isQFree_asymm (le_refl 2) hf2 huv hvc'
      have h1 : (Cu \ outN D u).card ≤ (secondOutN D u).card := card_le_card hsub
      have h2 := card_sdiff_add_card_inter Cu (outN D u)
      have hnat : Cu.card ≤ (secondOutN D u).card + (Cu ∩ outN D u).card := by omega
      exact_mod_cast hnat
    have hbv_pos : ∀ v ∈ Xu, (0 : ℝ) < ((inN D v ∩ U).card : ℝ) := fun v hv => by
      have : 0 < (inN D v ∩ U).card :=
        Finset.card_pos.mpr ⟨u, mem_inter.mpr ⟨mem_inN.mpr (mem_outN.mp (mem_inter.mp hv).1), huU⟩⟩
      exact_mod_cast this
    have hdv_ge_bv : ∀ v ∈ Xu, ((inN D v ∩ U).card : ℝ) ≤ ((outN D v).card : ℝ) := fun v _ => by
      rw [heul v]; exact_mod_cast card_le_card inter_subset_left
    have hdv_pos : ∀ v ∈ Xu, (0 : ℝ) < ((outN D v).card : ℝ) := fun v hv =>
      lt_of_lt_of_le (hbv_pos v hv) (hdv_ge_bv v hv)
    -- Vertex form of Ai–Gerke–Gutin: `∑ c ∈ outN D v, d⁺(c) ≤ tt(v) + d⁺(v) * |N₂⁺(v)|`!
    have hagg : ∀ v ∈ Xu,
        (∑ c ∈ outN D v, ((outN D c).card : ℝ)) / ((outN D v).card : ℝ) ≤
        ((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ) := by
      intro v hv
      have hdp := hdv_pos v hv
      have hnat : ∑ c ∈ outN D v, (outN D c).card ≤
          (∑ c ∈ outN D v, (outN D c ∩ outN D v).card) + (outN D v).card * (secondOutN D v).card := by
        have hsplit : ∀ c ∈ outN D v,
            (outN D c).card = (outN D c ∩ outN D v).card + (outN D c ∩ secondOutN D v).card := by
          intro c hc
          have hdisj : Disjoint (outN D c ∩ outN D v) (outN D c ∩ secondOutN D v) := by
            rw [Finset.disjoint_left]
            intro w h1 h2
            exact (mem_secondOutN.mp (mem_inter.mp h2).2).2.1 (mem_outN.mp (mem_inter.mp h1).2)
          rw [← card_union_of_disjoint hdisj]
          congr 1; ext w
          simp only [mem_union, mem_inter, mem_outN, mem_secondOutN]
          constructor
          · intro hcw
            by_cases hvw : D v w
            · exact Or.inl ⟨hcw, hvw⟩
            · refine Or.inr ⟨hcw, ?_, hvw, c, mem_outN.mp hc, hcw⟩
              rintro rfl
              exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hc) hcw
          · rintro (⟨hcw, _⟩ | ⟨hcw, _⟩) <;> exact hcw
        rw [sum_congr rfl hsplit, sum_add_distrib]
        refine Nat.add_le_add_left ?_ _
        calc
          ∑ c ∈ outN D v, (outN D c ∩ secondOutN D v).card
              ≤ ∑ _c ∈ outN D v, (secondOutN D v).card :=
                sum_le_sum fun c _ => card_le_card inter_subset_right
          _ = (outN D v).card * (secondOutN D v).card := by rw [sum_const, smul_eq_mul]
      have hreal : (∑ c ∈ outN D v, ((outN D c).card : ℝ)) ≤
          tt v + ((outN D v).card : ℝ) * ((secondOutN D v).card : ℝ) := by
        dsimp only [tt]; exact_mod_cast hnat
      have hdiv := div_le_div_of_nonneg_right hreal hdp.le
      rw [add_div, mul_div_cancel_left₀ _ hdp.ne'] at hdiv
      linarith
    -- Elementary 6-line Cauchy–Schwarz!
    have hcs_gen : ∀ (s : Finset V) (f : V → ℝ),
        (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
      intro s f
      have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
        sum_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg _
      have hexp : (∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2) =
          2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2) - 2 * (∑ x ∈ s, f x) ^ 2 := by
        have h1 : ∀ x, (∑ y ∈ s, (f x - f y) ^ 2) =
            (s.card : ℝ) * (f x) ^ 2 - (2 * ∑ y ∈ s, f y) * f x + ∑ y ∈ s, (f y) ^ 2 := by
          intro x
          have hpt' : ∀ y, (f x - f y) ^ 2 = (f x) ^ 2 - (2 * f x) * f y + (f y) ^ 2 := fun y => by ring
          simp_rw [hpt', sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
          ring
        simp_rw [h1, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        ring
      linarith
    have hstep1 :
        ∑ c ∈ Cu, ((inN D c ∩ Xu).card : ℝ) *
          ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) ≤
        ∑ v ∈ Xu, (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
          ((inN D v ∩ U).card : ℝ) := by
      have h1 :
          ∑ v ∈ Xu, (∑ c ∈ outN D v, ((outN D c).card : ℝ)) /
            (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) ≤
          ∑ v ∈ Xu, (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
            ((inN D v ∩ U).card : ℝ) := by
        refine sum_le_sum fun v hv => ?_
        rw [div_mul_eq_div_div_swap]
        exact div_le_div_of_nonneg_right (hagg v hv) (hbv_pos v hv).le
      have h2 :
          (∑ v ∈ Xu, (∑ c ∈ outN D v, ((outN D c).card : ℝ)) /
            (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
          ∑ c ∈ Cu, ((outN D c).card : ℝ) *
            ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
        have hL :
            (∑ v ∈ Xu, (∑ c ∈ outN D v, ((outN D c).card : ℝ)) /
              (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
            ∑ v ∈ Xu, ∑ c ∈ Cu, if D v c then
              ((outN D c).card : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))
            else 0 := by
          refine sum_congr rfl fun v hv => ?_
          rw [sum_div, ← sum_filter]
          congr 1; ext c
          simp only [Cu, mem_filter, mem_biUnion, mem_outN]
          constructor
          · intro hvc; exact ⟨⟨v, hv, hvc⟩, hvc⟩
          · exact fun h => h.2
        have hR :
            (∑ c ∈ Cu, ((outN D c).card : ℝ) *
              ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
            ∑ c ∈ Cu, ∑ v ∈ Xu, if D v c then
              ((outN D c).card : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))
            else 0 := by
          refine sum_congr rfl fun c _ => ?_
          rw [mul_sum, ← sum_filter]
          have hset : Xu.filter (fun v => D v c) = inN D c ∩ Xu := by
            ext v; simp [mem_inter, mem_inN, and_comm]
          rw [hset]
          refine sum_congr rfl fun v _ => by ring
        rw [hL, hR, sum_comm]
      have h3 :
          ∑ c ∈ Cu, ((inN D c ∩ Xu).card : ℝ) *
            ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) ≤
          ∑ c ∈ Cu, ((outN D c).card : ℝ) *
            ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
        refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ ?_
        · rw [heul c]; exact_mod_cast card_le_card inter_subset_left
        · exact sum_nonneg fun v hv =>
            div_nonneg zero_le_one (mul_pos (hbv_pos v (mem_inter.mp hv).2) (hdv_pos v (mem_inter.mp hv).2)).le
      linarith
    have hcs1 : ∀ c ∈ Cu,
        (∑ v ∈ inN D c ∩ Xu,
          (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) ^ 2 ≤
        ((inN D c ∩ Xu).card : ℝ) *
          ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
      intro c _
      have hsq := hcs_gen (inN D c ∩ Xu)
        (fun v => (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)))
      have hsimp :
          (∑ v ∈ inN D c ∩ Xu,
            ((1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) ^ 2) =
          ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
        refine sum_congr rfl fun v hv => ?_
        have hpos : 0 ≤ ((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ) :=
          (mul_pos (hbv_pos v (mem_inter.mp hv).2) (hdv_pos v (mem_inter.mp hv).2)).le
        rw [div_pow, one_pow, Real.sq_sqrt hpos]
      rwa [hsimp] at hsq
    have hcs2 := hcs_gen Cu (fun c => ∑ v ∈ inN D c ∩ Xu,
      (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)))
    have hswap :
        (∑ c ∈ Cu, ∑ v ∈ inN D c ∩ Xu,
          (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
        ∑ v ∈ Xu, Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) := by
      have hL :
          (∑ c ∈ Cu, ∑ v ∈ inN D c ∩ Xu,
            (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
          ∑ c ∈ Cu, ∑ v ∈ Xu, if D v c then
            (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) else 0 := by
        refine sum_congr rfl fun c _ => ?_
        rw [← sum_filter]; congr 1; ext v; simp [mem_inter, mem_inN, and_comm]
      have hR :
          (∑ v ∈ Xu, ((outN D v).card : ℝ) /
            Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
          ∑ v ∈ Xu, ∑ c ∈ Cu, if D v c then
            (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) else 0 := by
        refine sum_congr rfl fun v hv => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hset : Cu.filter (fun c => D v c) = outN D v := by
          ext c; simp only [Cu, mem_filter, mem_biUnion, mem_outN]
          constructor
          · exact fun h => h.2
          · intro hvc; exact ⟨⟨v, hv, hvc⟩, hvc⟩
        rw [hset]; ring
      rw [hL, sum_comm, ← hR]
      refine sum_congr rfl fun v hv => ?_
      have hdp := hdv_pos v hv
      have hbp := hbv_pos v hv
      rw [Real.sqrt_mul hbp.le, Real.sqrt_div hdp.le]
      have hsdp : Real.sqrt ((outN D v).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdp).ne'
      have hsbp : Real.sqrt ((inN D v ∩ U).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
      field_simp [hsdp, hsbp]
      exact (Real.sq_sqrt hdp.le).symm
    rw [hswap] at hcs2
    have hynn : 0 ≤ ∑ v ∈ Xu, (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
        ((inN D v ∩ U).card : ℝ) :=
      sum_nonneg fun v hv => div_nonneg
        (add_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (hdv_pos v hv).le))
        (hbv_pos v hv).le
    have hprod : (∑ v ∈ Xu, Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ))) ^ 2 ≤
        (((secondOutN D u).card : ℝ) + ((Cu ∩ outN D u).card : ℝ)) *
          ∑ v ∈ Xu, (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
            ((inN D v ∩ U).card : ℝ) := by
      have h1 : (Cu.card : ℝ) *
            ∑ c ∈ Cu, (∑ v ∈ inN D c ∩ Xu,
              (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) ^ 2 ≤
          (Cu.card : ℝ) *
            ∑ v ∈ Xu, (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
              ((inN D v ∩ U).card : ℝ) :=
        mul_le_mul_of_nonneg_left ((sum_le_sum hcs1).trans hstep1) (Nat.cast_nonneg _)
      have h2 := mul_le_mul_of_nonneg_right hCu_le hynn
      linarith
    have hsq_nn : 0 ≤ ((((secondOutN D u).card : ℝ) + ((Cu ∩ outN D u).card : ℝ)) -
        ∑ v ∈ Xu, (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
          ((inN D v ∩ U).card : ℝ)) ^ 2 := sq_nonneg _
    have hAnn : 0 ≤ ∑ v ∈ Xu, Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) :=
      sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hXnn : 0 ≤ ((secondOutN D u).card : ℝ) + ((Cu ∩ outN D u).card : ℝ) :=
      add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  -- Sum `hpt` over `u ∈ U` and swap both double sums!
  have hsum := sum_le_sum hpt
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at hsum
  have hLswap :
      (∑ u ∈ U, ∑ v ∈ outN D u ∩ U,
        Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ))) =
      ∑ v ∈ U, Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
    have hL :
        (∑ u ∈ U, ∑ v ∈ outN D u ∩ U,
          Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ))) =
        ∑ u ∈ U, ∑ v ∈ U, if D u v then
          Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) else 0 := by
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter]; congr 1; ext v; simp [mem_inter, mem_outN, and_comm]
    have hR :
        (∑ v ∈ U, ((inN D v ∩ U).card : ℝ) *
          Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ))) =
        ∑ v ∈ U, ∑ u ∈ U, if D u v then
          Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hset : U.filter (fun u => D u v) = inN D v ∩ U := by
        ext u; simp [mem_inter, mem_inN, and_comm]
      rw [hset]
    rw [hL, sum_comm, ← hR]
    refine sum_congr rfl fun v _ => ?_
    by_cases h0 : (inN D v ∩ U).card = 0
    · simp [h0]
    · have hbp : (0 : ℝ) < ((inN D v ∩ U).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul hbp.le]
      have hsbp : Real.sqrt ((inN D v ∩ U).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
      field_simp [hsbp]
      rw [Real.sq_sqrt hbp.le]
      ring
  have hRswap :
      (∑ u ∈ U, ∑ v ∈ outN D u ∩ U,
        (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
          ((inN D v ∩ U).card : ℝ)) ≤
      (∑ v ∈ U, ((secondOutN D v).card : ℝ)) +
      ∑ v ∈ U, if (inN D v ∩ U).card = 0 then 0 else tt v / ((outN D v).card : ℝ) := by
    have hL :
        (∑ u ∈ U, ∑ v ∈ outN D u ∩ U,
          (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
            ((inN D v ∩ U).card : ℝ)) =
        ∑ v ∈ U, ((inN D v ∩ U).card : ℝ) *
          ((((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
            ((inN D v ∩ U).card : ℝ)) := by
      have h1 :
          (∑ u ∈ U, ∑ v ∈ outN D u ∩ U,
            (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
              ((inN D v ∩ U).card : ℝ)) =
          ∑ u ∈ U, ∑ v ∈ U, if D u v then
            (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
              ((inN D v ∩ U).card : ℝ) else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter]; congr 1; ext v; simp [mem_inter, mem_outN, and_comm]
      have h2 :
          (∑ v ∈ U, ((inN D v ∩ U).card : ℝ) *
            ((((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
              ((inN D v ∩ U).card : ℝ))) =
          ∑ v ∈ U, ∑ u ∈ U, if D u v then
            (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
              ((inN D v ∩ U).card : ℝ) else 0 := by
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hset : U.filter (fun u => D u v) = inN D v ∩ U := by
          ext u; simp [mem_inter, mem_inN, and_comm]
        rw [hset]
      rw [h1, sum_comm, ← h2]
    rw [hL, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases h0 : (inN D v ∩ U).card = 0
    · simp [h0, Nat.cast_nonneg]
    · have hne : ((inN D v ∩ U).card : ℝ) ≠ 0 := by exact_mod_cast h0
      simp only [h0, ↓reduceIte, mul_div_cancel₀ _ hne, le_refl]
  linarith

/-- **Unconditional Non-Regular All-Eulerian `MF-2` Closure (Arbitrary Transitive Triangles!):**
On EVERY finite Eulerian oriented digraph `D` (arbitrary degrees, arbitrary transitive
triangles!), `MF-2` holds for EVERY subset `U ⊆ V` with `4 * e_D(U) ≤ ∑ u ∈ U, d⁺(u)`. -/
theorem mf2_of_eulerian_quarter_density {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (heul : IsEulerian D) (U : Finset V)
    (hdens : 4 * (∑ u ∈ U, (outN D u ∩ U).card) ≤ ∑ u ∈ U, (outN D u).card) :
    2 * (∑ u ∈ U, (outN D u ∩ U).card) ≤
      ∑ u ∈ U, ((outN D u).card + (secondOutN D u).card) := by
  have hM := eulerian_cauchySchwarz_master hf2 heul U
  -- Bound `s_u ≤ d⁺(u)`.
  have hs_le : ∑ u ∈ U, ((((outN D u ∩ U).biUnion (outN D)) ∩ outN D u).card : ℝ) ≤
      ∑ u ∈ U, ((outN D u).card : ℝ) :=
    sum_le_sum fun u _ => by exact_mod_cast card_le_card inter_subset_right
  -- Bound `tt(v) / d⁺(v) ≤ (1/2) * d⁺(v)` via orientedness (`2 * e_D(outN D v) ≤ d⁺(v)²`)!
  have htt_le : (∑ v ∈ U,
        if (inN D v ∩ U).card = 0 then (0 : ℝ)
        else ((∑ c ∈ outN D v, (outN D c ∩ outN D v).card : ℕ) : ℝ) / ((outN D v).card : ℝ)) ≤
      (1 / 2 : ℝ) * ∑ v ∈ U, ((outN D v).card : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    split_ifs with h0
    · positivity
    · have hdv_pos : (0 : ℝ) < ((outN D v).card : ℝ) := by
        rw [heul v]
        have : 0 < (inN D v).card :=
          lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (card_le_card inter_subset_left)
        exact_mod_cast this
      -- Double-count ordered pairs `(c, w) ∈ outN D v × outN D v` with `D c w`: orientedness
      -- forbids both `D c w` and `D w c`, so `2 * ∑ c ∈ outN D v, |outN c ∩ outN v| ≤ |outN D v|²`!
      have hori : 2 * (∑ c ∈ outN D v, (outN D c ∩ outN D v).card) ≤
          (outN D v).card * (outN D v).card := by
        have h1 : (∑ c ∈ outN D v, (outN D c ∩ outN D v).card) =
            ∑ c ∈ outN D v, ∑ w ∈ outN D v, if D c w then 1 else 0 := by
          refine sum_congr rfl fun c _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          congr 1; ext w; simp [mem_inter, mem_outN, and_comm]
        have h2 : (∑ c ∈ outN D v, ∑ w ∈ outN D v, if D c w then 1 else 0) =
            ∑ c ∈ outN D v, ∑ w ∈ outN D v, if D w c then 1 else 0 := sum_comm
        have hpair : ∑ c ∈ outN D v, ∑ w ∈ outN D v,
            ((if D c w then 1 else 0) + (if D w c then 1 else 0)) ≤
            ∑ _c ∈ outN D v, ∑ _w ∈ outN D v, 1 := by
          refine sum_le_sum fun c _ => sum_le_sum fun w _ => ?_
          split_ifs with hcw hwc
          · exact absurd hwc (isQFree_asymm (le_refl 2) hf2 hcw)
          · omega
          · omega
          · omega
        simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hpair
        omega
      have hreal : ((∑ c ∈ outN D v, (outN D c ∩ outN D v).card : ℕ) : ℝ) ≤
          (1 / 2 : ℝ) * (((outN D v).card : ℝ) * ((outN D v).card : ℝ)) := by
        have : (2 : ℝ) * ((∑ c ∈ outN D v, (outN D c ∩ outN D v).card : ℕ) : ℝ) ≤
            ((outN D v).card : ℝ) * ((outN D v).card : ℝ) := by exact_mod_cast hori
        linarith
      rw [div_le_iff₀ hdv_pos]
      linarith
  -- Bound `∑ v ∈ U, √(b_v * d_v) ≥ ∑ v ∈ U, b_v = e_D(U)`!
  have hsqrt_ge : (∑ u ∈ U, ((outN D u ∩ U).card : ℝ)) ≤
      ∑ v ∈ U, Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
    have hbe : (∑ u ∈ U, (outN D u ∩ U).card) = ∑ v ∈ U, (inN D v ∩ U).card := by
      have hL : (∑ u ∈ U, (outN D u ∩ U).card) = ∑ u ∈ U, ∑ v ∈ U, if D u v then 1 else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext v; simp [mem_inter, mem_outN, and_comm]
      have hR : (∑ v ∈ U, (inN D v ∩ U).card) = ∑ v ∈ U, ∑ u ∈ U, if D u v then 1 else 0 := by
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext u; simp [mem_inter, mem_inN, and_comm]
      rw [hL, hR, sum_comm]
    have hbeR : (∑ u ∈ U, ((outN D u ∩ U).card : ℝ)) = ∑ v ∈ U, ((inN D v ∩ U).card : ℝ) := by
      exact_mod_cast hbe
    rw [hbeR]
    refine sum_le_sum fun v _ => ?_
    have hbv_le_dv : ((inN D v ∩ U).card : ℝ) ≤ ((outN D v).card : ℝ) := by
      rw [heul v]; exact_mod_cast card_le_card inter_subset_left
    calc
      ((inN D v ∩ U).card : ℝ) = Real.sqrt (((inN D v ∩ U).card : ℝ) ^ 2) :=
        (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
        apply Real.sqrt_le_sqrt
        rw [sq]
        exact mul_le_mul_of_nonneg_left hbv_le_dv (Nat.cast_nonneg _)
  have hdensR : 4 * (∑ u ∈ U, ((outN D u ∩ U).card : ℝ)) ≤ ∑ u ∈ U, ((outN D u).card : ℝ) := by
    exact_mod_cast hdens
  have hreal : 2 * (∑ u ∈ U, ((outN D u ∩ U).card : ℝ)) ≤
      (∑ u ∈ U, ((outN D u).card : ℝ)) + (∑ u ∈ U, ((secondOutN D u).card : ℝ)) := by
    linarith
  rw [sum_add_distrib]
  exact_mod_cast hreal

/-- **Weighted-AM–GM General All-Eulerian Cauchy–Schwarz Master Inequality (`thm:charge-relay`(iv),
parameterized by `θ > 0`):**
For EVERY finite Eulerian oriented digraph `D`, EVERY `U ⊆ V`, and EVERY `θ > 0`:
`2 * ∑ v ∈ U, √(b_v * d_v) ≤ (θ + θ⁻¹) * ∑ u ∈ U, |N₂⁺(u)| + θ * ∑ u ∈ U, s_u + θ⁻¹ * ∑ v ∈ U, tt(v)/d_v`. -/
theorem eulerian_cauchySchwarz_master_weighted {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (heul : IsEulerian D) (U : Finset V) {θ : ℝ} (hθ : 0 < θ) :
    2 * ∑ v ∈ U, Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) ≤
      (θ + θ⁻¹) * (∑ u ∈ U, ((secondOutN D u).card : ℝ)) +
      θ * (∑ u ∈ U, ((((outN D u ∩ U).biUnion (outN D)) ∩ outN D u).card : ℝ)) +
      θ⁻¹ * ∑ v ∈ U,
        if (inN D v ∩ U).card = 0 then 0
        else ((∑ c ∈ outN D v, (outN D c ∩ outN D v).card : ℕ) : ℝ) / ((outN D v).card : ℝ) := by
  let tt : V → ℝ := fun v => ((∑ c ∈ outN D v, (outN D c ∩ outN D v).card : ℕ) : ℝ)
  have hpt : ∀ u ∈ U,
      2 * ∑ v ∈ outN D u ∩ U,
          Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) ≤
        θ * (((secondOutN D u).card : ℝ) +
          ((((outN D u ∩ U).biUnion (outN D)) ∩ outN D u).card : ℝ)) +
        θ⁻¹ * ∑ v ∈ outN D u ∩ U,
          (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
            ((inN D v ∩ U).card : ℝ) := by
    intro u huU
    let Xu : Finset V := outN D u ∩ U
    let Cu : Finset V := Xu.biUnion (outN D)
    have hCu_le : (Cu.card : ℝ) ≤
        ((secondOutN D u).card : ℝ) + ((Cu ∩ outN D u).card : ℝ) := by
      have hsub : Cu \ outN D u ⊆ secondOutN D u := by
        intro c hc
        obtain ⟨hcC, hnu⟩ := mem_sdiff.mp hc
        obtain ⟨v, hvX, hvc⟩ := mem_biUnion.mp hcC
        have huv : D u v := mem_outN.mp (mem_inter.mp hvX).1
        have hvc' : D v c := mem_outN.mp hvc
        refine mem_secondOutN.mpr ⟨?_, fun huc => hnu (mem_outN.mpr huc), v, huv, hvc'⟩
        rintro rfl
        exact isQFree_asymm (le_refl 2) hf2 huv hvc'
      have h1 : (Cu \ outN D u).card ≤ (secondOutN D u).card := card_le_card hsub
      have h2 := card_sdiff_add_card_inter Cu (outN D u)
      have hnat : Cu.card ≤ (secondOutN D u).card + (Cu ∩ outN D u).card := by omega
      exact_mod_cast hnat
    have hbv_pos : ∀ v ∈ Xu, (0 : ℝ) < ((inN D v ∩ U).card : ℝ) := fun v hv => by
      have : 0 < (inN D v ∩ U).card :=
        Finset.card_pos.mpr ⟨u, mem_inter.mpr ⟨mem_inN.mpr (mem_outN.mp (mem_inter.mp hv).1), huU⟩⟩
      exact_mod_cast this
    have hdv_ge_bv : ∀ v ∈ Xu, ((inN D v ∩ U).card : ℝ) ≤ ((outN D v).card : ℝ) := fun v _ => by
      rw [heul v]; exact_mod_cast card_le_card inter_subset_left
    have hdv_pos : ∀ v ∈ Xu, (0 : ℝ) < ((outN D v).card : ℝ) := fun v hv =>
      lt_of_lt_of_le (hbv_pos v hv) (hdv_ge_bv v hv)
    have hagg : ∀ v ∈ Xu,
        (∑ c ∈ outN D v, ((outN D c).card : ℝ)) / ((outN D v).card : ℝ) ≤
        ((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ) := by
      intro v hv
      have hdp := hdv_pos v hv
      have hnat : ∑ c ∈ outN D v, (outN D c).card ≤
          (∑ c ∈ outN D v, (outN D c ∩ outN D v).card) + (outN D v).card * (secondOutN D v).card := by
        have hsplit : ∀ c ∈ outN D v,
            (outN D c).card = (outN D c ∩ outN D v).card + (outN D c ∩ secondOutN D v).card := by
          intro c hc
          have hdisj : Disjoint (outN D c ∩ outN D v) (outN D c ∩ secondOutN D v) := by
            rw [Finset.disjoint_left]
            intro w h1 h2
            exact (mem_secondOutN.mp (mem_inter.mp h2).2).2.1 (mem_outN.mp (mem_inter.mp h1).2)
          rw [← card_union_of_disjoint hdisj]
          congr 1; ext w
          simp only [mem_union, mem_inter, mem_outN, mem_secondOutN]
          constructor
          · intro hcw
            by_cases hvw : D v w
            · exact Or.inl ⟨hcw, hvw⟩
            · refine Or.inr ⟨hcw, ?_, hvw, c, mem_outN.mp hc, hcw⟩
              rintro rfl
              exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hc) hcw
          · rintro (⟨hcw, _⟩ | ⟨hcw, _⟩) <;> exact hcw
        rw [sum_congr rfl hsplit, sum_add_distrib]
        refine Nat.add_le_add_left ?_ _
        calc
          ∑ c ∈ outN D v, (outN D c ∩ secondOutN D v).card
              ≤ ∑ _c ∈ outN D v, (secondOutN D v).card :=
                sum_le_sum fun c _ => card_le_card inter_subset_right
          _ = (outN D v).card * (secondOutN D v).card := by rw [sum_const, smul_eq_mul]
      have hreal : (∑ c ∈ outN D v, ((outN D c).card : ℝ)) ≤
          tt v + ((outN D v).card : ℝ) * ((secondOutN D v).card : ℝ) := by
        dsimp only [tt]; exact_mod_cast hnat
      have hdiv := div_le_div_of_nonneg_right hreal hdp.le
      rw [add_div, mul_div_cancel_left₀ _ hdp.ne'] at hdiv
      linarith
    have hcs_gen : ∀ (s : Finset V) (f : V → ℝ),
        (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
      intro s f
      have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
        sum_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg _
      have hexp : (∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2) =
          2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2) - 2 * (∑ x ∈ s, f x) ^ 2 := by
        have h1 : ∀ x, (∑ y ∈ s, (f x - f y) ^ 2) =
            (s.card : ℝ) * (f x) ^ 2 - (2 * ∑ y ∈ s, f y) * f x + ∑ y ∈ s, (f y) ^ 2 := by
          intro x
          have hpt' : ∀ y, (f x - f y) ^ 2 = (f x) ^ 2 - (2 * f x) * f y + (f y) ^ 2 := fun y => by ring
          simp_rw [hpt', sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
          ring
        simp_rw [h1, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        ring
      linarith
    have hstep1 :
        ∑ c ∈ Cu, ((inN D c ∩ Xu).card : ℝ) *
          ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) ≤
        ∑ v ∈ Xu, (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
          ((inN D v ∩ U).card : ℝ) := by
      have h1 :
          ∑ v ∈ Xu, (∑ c ∈ outN D v, ((outN D c).card : ℝ)) /
            (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) ≤
          ∑ v ∈ Xu, (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
            ((inN D v ∩ U).card : ℝ) := by
        refine sum_le_sum fun v hv => ?_
        rw [div_mul_eq_div_div_swap]
        exact div_le_div_of_nonneg_right (hagg v hv) (hbv_pos v hv).le
      have h2 :
          (∑ v ∈ Xu, (∑ c ∈ outN D v, ((outN D c).card : ℝ)) /
            (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
          ∑ c ∈ Cu, ((outN D c).card : ℝ) *
            ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
        have hL :
            (∑ v ∈ Xu, (∑ c ∈ outN D v, ((outN D c).card : ℝ)) /
              (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
            ∑ v ∈ Xu, ∑ c ∈ Cu, if D v c then
              ((outN D c).card : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))
            else 0 := by
          refine sum_congr rfl fun v hv => ?_
          rw [sum_div, ← sum_filter]
          congr 1; ext c
          simp only [Cu, mem_filter, mem_biUnion, mem_outN]
          constructor
          · intro hvc; exact ⟨⟨v, hv, hvc⟩, hvc⟩
          · exact fun h => h.2
        have hR :
            (∑ c ∈ Cu, ((outN D c).card : ℝ) *
              ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
            ∑ c ∈ Cu, ∑ v ∈ Xu, if D v c then
              ((outN D c).card : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))
            else 0 := by
          refine sum_congr rfl fun c _ => ?_
          rw [mul_sum, ← sum_filter]
          have hset : Xu.filter (fun v => D v c) = inN D c ∩ Xu := by
            ext v; simp [mem_inter, mem_inN, and_comm]
          rw [hset]
          refine sum_congr rfl fun v _ => by ring
        rw [hL, hR, sum_comm]
      have h3 :
          ∑ c ∈ Cu, ((inN D c ∩ Xu).card : ℝ) *
            ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) ≤
          ∑ c ∈ Cu, ((outN D c).card : ℝ) *
            ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
        refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ ?_
        · rw [heul c]; exact_mod_cast card_le_card inter_subset_left
        · exact sum_nonneg fun v hv =>
            div_nonneg zero_le_one (mul_pos (hbv_pos v (mem_inter.mp hv).2) (hdv_pos v (mem_inter.mp hv).2)).le
      linarith
    have hcs1 : ∀ c ∈ Cu,
        (∑ v ∈ inN D c ∩ Xu,
          (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) ^ 2 ≤
        ((inN D c ∩ Xu).card : ℝ) *
          ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
      intro c _
      have hsq := hcs_gen (inN D c ∩ Xu)
        (fun v => (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)))
      have hsimp :
          (∑ v ∈ inN D c ∩ Xu,
            ((1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) ^ 2) =
          ∑ v ∈ inN D c ∩ Xu, (1 : ℝ) / (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
        refine sum_congr rfl fun v hv => ?_
        have hpos : 0 ≤ ((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ) :=
          (mul_pos (hbv_pos v (mem_inter.mp hv).2) (hdv_pos v (mem_inter.mp hv).2)).le
        rw [div_pow, one_pow, Real.sq_sqrt hpos]
      rwa [hsimp] at hsq
    have hcs2 := hcs_gen Cu (fun c => ∑ v ∈ inN D c ∩ Xu,
      (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)))
    have hswap :
        (∑ c ∈ Cu, ∑ v ∈ inN D c ∩ Xu,
          (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
        ∑ v ∈ Xu, Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) := by
      have hL :
          (∑ c ∈ Cu, ∑ v ∈ inN D c ∩ Xu,
            (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
          ∑ c ∈ Cu, ∑ v ∈ Xu, if D v c then
            (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) else 0 := by
        refine sum_congr rfl fun c _ => ?_
        rw [← sum_filter]; congr 1; ext v; simp [mem_inter, mem_inN, and_comm]
      have hR :
          (∑ v ∈ Xu, ((outN D v).card : ℝ) /
            Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
          ∑ v ∈ Xu, ∑ c ∈ Cu, if D v c then
            (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) else 0 := by
        refine sum_congr rfl fun v hv => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hset : Cu.filter (fun c => D v c) = outN D v := by
          ext c; simp only [Cu, mem_filter, mem_biUnion, mem_outN]
          constructor
          · exact fun h => h.2
          · intro hvc; exact ⟨⟨v, hv, hvc⟩, hvc⟩
        rw [hset]; ring
      rw [hL, sum_comm, ← hR]
      refine sum_congr rfl fun v hv => ?_
      have hdp := hdv_pos v hv
      have hbp := hbv_pos v hv
      rw [Real.sqrt_mul hbp.le, Real.sqrt_div hdp.le]
      have hsdp : Real.sqrt ((outN D v).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdp).ne'
      have hsbp : Real.sqrt ((inN D v ∩ U).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
      field_simp [hsdp, hsbp]
      exact (Real.sq_sqrt hdp.le).symm
    rw [hswap] at hcs2
    have hynn : 0 ≤ ∑ v ∈ Xu, (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
        ((inN D v ∩ U).card : ℝ) :=
      sum_nonneg fun v hv => div_nonneg
        (add_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (hdv_pos v hv).le))
        (hbv_pos v hv).le
    let Xval : ℝ := ((secondOutN D u).card : ℝ) + ((Cu ∩ outN D u).card : ℝ)
    let Yval : ℝ := ∑ v ∈ Xu, (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
        ((inN D v ∩ U).card : ℝ)
    let Aval : ℝ := ∑ v ∈ Xu, Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ))
    have hprod : Aval ^ 2 ≤ Xval * Yval := by
      have h1 : (Cu.card : ℝ) *
            ∑ c ∈ Cu, (∑ v ∈ inN D c ∩ Xu,
              (1 : ℝ) / Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) ^ 2 ≤
          (Cu.card : ℝ) * Yval :=
        mul_le_mul_of_nonneg_left ((sum_le_sum hcs1).trans hstep1) (Nat.cast_nonneg _)
      have h2 := mul_le_mul_of_nonneg_right hCu_le hynn
      linarith
    have hprod_w : Aval ^ 2 ≤ (θ * Xval) * (θ⁻¹ * Yval) := by
      have heq : (θ * Xval) * (θ⁻¹ * Yval) = Xval * Yval := by field_simp [hθ.ne']
      linarith
    have hsq_nn : 0 ≤ (θ * Xval - θ⁻¹ * Yval) ^ 2 := sq_nonneg _
    have hAnn : 0 ≤ Aval := sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hXnn : 0 ≤ θ * Xval := mul_nonneg hθ.le (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hYnn : 0 ≤ θ⁻¹ * Yval := mul_nonneg (inv_nonneg.mpr hθ.le) hynn
    nlinarith
  have hsum := sum_le_sum hpt
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib] at hsum
  have hLswap :
      (∑ u ∈ U, ∑ v ∈ outN D u ∩ U,
        Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ))) =
      ∑ v ∈ U, Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
    have hL :
        (∑ u ∈ U, ∑ v ∈ outN D u ∩ U,
          Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ))) =
        ∑ u ∈ U, ∑ v ∈ U, if D u v then
          Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) else 0 := by
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter]; congr 1; ext v; simp [mem_inter, mem_outN, and_comm]
    have hR :
        (∑ v ∈ U, ((inN D v ∩ U).card : ℝ) *
          Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ))) =
        ∑ v ∈ U, ∑ u ∈ U, if D u v then
          Real.sqrt (((outN D v).card : ℝ) / ((inN D v ∩ U).card : ℝ)) else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hset : U.filter (fun u => D u v) = inN D v ∩ U := by
        ext u; simp [mem_inter, mem_inN, and_comm]
      rw [hset]
    rw [hL, sum_comm, ← hR]
    refine sum_congr rfl fun v _ => ?_
    by_cases h0 : (inN D v ∩ U).card = 0
    · simp [h0]
    · have hbp : (0 : ℝ) < ((inN D v ∩ U).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul hbp.le]
      have hsbp : Real.sqrt ((inN D v ∩ U).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
      field_simp [hsbp]
      rw [Real.sq_sqrt hbp.le]
      ring
  have hRswap :
      (∑ u ∈ U, ∑ v ∈ outN D u ∩ U,
        (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
          ((inN D v ∩ U).card : ℝ)) ≤
      (∑ v ∈ U, ((secondOutN D v).card : ℝ)) +
      ∑ v ∈ U, if (inN D v ∩ U).card = 0 then 0 else tt v / ((outN D v).card : ℝ) := by
    have hL :
        (∑ u ∈ U, ∑ v ∈ outN D u ∩ U,
          (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
            ((inN D v ∩ U).card : ℝ)) =
        ∑ v ∈ U, ((inN D v ∩ U).card : ℝ) *
          ((((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
            ((inN D v ∩ U).card : ℝ)) := by
      have h1 :
          (∑ u ∈ U, ∑ v ∈ outN D u ∩ U,
            (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
              ((inN D v ∩ U).card : ℝ)) =
          ∑ u ∈ U, ∑ v ∈ U, if D u v then
            (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
              ((inN D v ∩ U).card : ℝ) else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter]; congr 1; ext v; simp [mem_inter, mem_outN, and_comm]
      have h2 :
          (∑ v ∈ U, ((inN D v ∩ U).card : ℝ) *
            ((((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
              ((inN D v ∩ U).card : ℝ))) =
          ∑ v ∈ U, ∑ u ∈ U, if D u v then
            (((secondOutN D v).card : ℝ) + tt v / ((outN D v).card : ℝ)) /
              ((inN D v ∩ U).card : ℝ) else 0 := by
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hset : U.filter (fun u => D u v) = inN D v ∩ U := by
          ext u; simp [mem_inter, mem_inN, and_comm]
        rw [hset]
      rw [h1, sum_comm, ← h2]
    rw [hL, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases h0 : (inN D v ∩ U).card = 0
    · simp [h0, Nat.cast_nonneg]
    · have hne : ((inN D v ∩ U).card : ℝ) ≠ 0 := by exact_mod_cast h0
      simp only [h0, ↓reduceIte, mul_div_cancel₀ _ hne, le_refl]
  have hRmul := mul_le_mul_of_nonneg_left hRswap (inv_nonneg.mpr hθ.le)
  linarith

/-- **Sharp Unconditional Non-Regular All-Eulerian `MF-2` Closure at `1/3` Global Density
(`thm:charge-relay`(iv)(b), `θ = 1/2`):**
On EVERY finite Eulerian oriented digraph `D` (arbitrary degrees, arbitrary transitive
triangles!), `MF-2` holds for EVERY subset `U ⊆ V` with `3 * e_D(U) ≤ ∑ u ∈ U, d⁺(u)`. -/
theorem mf2_of_eulerian_third_density {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (heul : IsEulerian D) (U : Finset V)
    (hdens : 3 * (∑ u ∈ U, (outN D u ∩ U).card) ≤ ∑ u ∈ U, (outN D u).card) :
    2 * (∑ u ∈ U, (outN D u ∩ U).card) ≤
      ∑ u ∈ U, ((outN D u).card + (secondOutN D u).card) := by
  have hM := eulerian_cauchySchwarz_master_weighted hf2 heul U (θ := (1 / 2 : ℝ)) (by norm_num)
  have hs_le : ∑ u ∈ U, ((((outN D u ∩ U).biUnion (outN D)) ∩ outN D u).card : ℝ) ≤
      ∑ u ∈ U, ((outN D u).card : ℝ) :=
    sum_le_sum fun u _ => by exact_mod_cast card_le_card inter_subset_right
  have htt_le : (∑ v ∈ U,
        if (inN D v ∩ U).card = 0 then (0 : ℝ)
        else ((∑ c ∈ outN D v, (outN D c ∩ outN D v).card : ℕ) : ℝ) / ((outN D v).card : ℝ)) ≤
      (1 / 2 : ℝ) * ∑ v ∈ U, ((outN D v).card : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    split_ifs with h0
    · positivity
    · have hdv_pos : (0 : ℝ) < ((outN D v).card : ℝ) := by
        rw [heul v]
        have : 0 < (inN D v).card :=
          lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (card_le_card inter_subset_left)
        exact_mod_cast this
      have hori : 2 * (∑ c ∈ outN D v, (outN D c ∩ outN D v).card) ≤
          (outN D v).card * (outN D v).card := by
        have h1 : (∑ c ∈ outN D v, (outN D c ∩ outN D v).card) =
            ∑ c ∈ outN D v, ∑ w ∈ outN D v, if D c w then 1 else 0 := by
          refine sum_congr rfl fun c _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          congr 1; ext w; simp [mem_inter, mem_outN, and_comm]
        have h2 : (∑ c ∈ outN D v, ∑ w ∈ outN D v, if D c w then 1 else 0) =
            ∑ c ∈ outN D v, ∑ w ∈ outN D v, if D w c then 1 else 0 := sum_comm
        have hpair : ∑ c ∈ outN D v, ∑ w ∈ outN D v,
            ((if D c w then 1 else 0) + (if D w c then 1 else 0)) ≤
            ∑ _c ∈ outN D v, ∑ _w ∈ outN D v, 1 := by
          refine sum_le_sum fun c _ => sum_le_sum fun w _ => ?_
          split_ifs with hcw hwc
          · exact absurd hwc (isQFree_asymm (le_refl 2) hf2 hcw)
          · omega
          · omega
          · omega
        simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hpair
        omega
      have hreal : ((∑ c ∈ outN D v, (outN D c ∩ outN D v).card : ℕ) : ℝ) ≤
          (1 / 2 : ℝ) * (((outN D v).card : ℝ) * ((outN D v).card : ℝ)) := by
        have : (2 : ℝ) * ((∑ c ∈ outN D v, (outN D c ∩ outN D v).card : ℕ) : ℝ) ≤
            ((outN D v).card : ℝ) * ((outN D v).card : ℝ) := by exact_mod_cast hori
        linarith
      rw [div_le_iff₀ hdv_pos]
      linarith
  have hsqrt_ge : (∑ u ∈ U, ((outN D u ∩ U).card : ℝ)) ≤
      ∑ v ∈ U, Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
    have hbe : (∑ u ∈ U, (outN D u ∩ U).card) = ∑ v ∈ U, (inN D v ∩ U).card := by
      have hL : (∑ u ∈ U, (outN D u ∩ U).card) = ∑ u ∈ U, ∑ v ∈ U, if D u v then 1 else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext v; simp [mem_inter, mem_outN, and_comm]
      have hR : (∑ v ∈ U, (inN D v ∩ U).card) = ∑ v ∈ U, ∑ u ∈ U, if D u v then 1 else 0 := by
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext u; simp [mem_inter, mem_inN, and_comm]
      rw [hL, hR, sum_comm]
    have hbeR : (∑ u ∈ U, ((outN D u ∩ U).card : ℝ)) = ∑ v ∈ U, ((inN D v ∩ U).card : ℝ) := by
      exact_mod_cast hbe
    rw [hbeR]
    refine sum_le_sum fun v _ => ?_
    have hbv_le_dv : ((inN D v ∩ U).card : ℝ) ≤ ((outN D v).card : ℝ) := by
      rw [heul v]; exact_mod_cast card_le_card inter_subset_left
    calc
      ((inN D v ∩ U).card : ℝ) = Real.sqrt (((inN D v ∩ U).card : ℝ) ^ 2) :=
        (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
        apply Real.sqrt_le_sqrt
        rw [sq]
        exact mul_le_mul_of_nonneg_left hbv_le_dv (Nat.cast_nonneg _)
  have hdensR : 3 * (∑ u ∈ U, ((outN D u ∩ U).card : ℝ)) ≤ ∑ u ∈ U, ((outN D u).card : ℝ) := by
    exact_mod_cast hdens
  have hθ1 : (1 / 2 : ℝ) + (1 / 2 : ℝ)⁻¹ = 5 / 2 := by norm_num
  have hθ2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  rw [hθ1, hθ2] at hM
  have hreal : 2 * (∑ u ∈ U, ((outN D u ∩ U).card : ℝ)) ≤
      (∑ u ∈ U, ((outN D u).card : ℝ)) + (∑ u ∈ U, ((secondOutN D u).card : ℝ)) := by
    linarith
  rw [sum_add_distrib]
  exact_mod_cast hreal

/-- **Sharp Unconditional Non-Regular All-Eulerian `MF-2` Closure at Pointwise Half-Degree
(`thm:charge-relay`(iv)(b), `θ = 1/√2`):**
On EVERY finite Eulerian oriented digraph `D` (arbitrary degrees, arbitrary transitive
triangles!), `MF-2` holds for EVERY subset `U ⊆ V` with `∀ v ∈ U, 2 * d⁻_U(v) ≤ d⁺(v)`. -/
theorem mf2_of_eulerian_half_indeg {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (heul : IsEulerian D) (U : Finset V)
    (hhalf : ∀ v ∈ U, 2 * (inN D v ∩ U).card ≤ (outN D v).card) :
    2 * (∑ u ∈ U, (outN D u ∩ U).card) ≤
      ∑ u ∈ U, ((outN D u).card + (secondOutN D u).card) := by
  let θ : ℝ := 1 / Real.sqrt 2
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hθ : 0 < θ := div_pos zero_lt_one hs2
  have hM := eulerian_cauchySchwarz_master_weighted hf2 heul U hθ
  have hθinv : θ⁻¹ = Real.sqrt 2 := by dsimp only [θ]; rw [one_div, inv_inv]
  have hθsum : θ + θ⁻¹ = 3 / Real.sqrt 2 := by
    rw [hθinv]; dsimp only [θ]
    field_simp [hs2.ne']
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hs_le : ∑ u ∈ U, ((((outN D u ∩ U).biUnion (outN D)) ∩ outN D u).card : ℝ) ≤
      ∑ u ∈ U, ((outN D u).card : ℝ) :=
    sum_le_sum fun u _ => by exact_mod_cast card_le_card inter_subset_right
  have htt_le : (∑ v ∈ U,
        if (inN D v ∩ U).card = 0 then (0 : ℝ)
        else ((∑ c ∈ outN D v, (outN D c ∩ outN D v).card : ℕ) : ℝ) / ((outN D v).card : ℝ)) ≤
      (1 / 2 : ℝ) * ∑ v ∈ U, ((outN D v).card : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    split_ifs with h0
    · positivity
    · have hdv_pos : (0 : ℝ) < ((outN D v).card : ℝ) := by
        rw [heul v]
        have : 0 < (inN D v).card :=
          lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (card_le_card inter_subset_left)
        exact_mod_cast this
      have hori : 2 * (∑ c ∈ outN D v, (outN D c ∩ outN D v).card) ≤
          (outN D v).card * (outN D v).card := by
        have h1 : (∑ c ∈ outN D v, (outN D c ∩ outN D v).card) =
            ∑ c ∈ outN D v, ∑ w ∈ outN D v, if D c w then 1 else 0 := by
          refine sum_congr rfl fun c _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          congr 1; ext w; simp [mem_inter, mem_outN, and_comm]
        have h2 : (∑ c ∈ outN D v, ∑ w ∈ outN D v, if D c w then 1 else 0) =
            ∑ c ∈ outN D v, ∑ w ∈ outN D v, if D w c then 1 else 0 := sum_comm
        have hpair : ∑ c ∈ outN D v, ∑ w ∈ outN D v,
            ((if D c w then 1 else 0) + (if D w c then 1 else 0)) ≤
            ∑ _c ∈ outN D v, ∑ _w ∈ outN D v, 1 := by
          refine sum_le_sum fun c _ => sum_le_sum fun w _ => ?_
          split_ifs with hcw hwc
          · exact absurd hwc (isQFree_asymm (le_refl 2) hf2 hcw)
          · omega
          · omega
          · omega
        simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hpair
        omega
      have hreal : ((∑ c ∈ outN D v, (outN D c ∩ outN D v).card : ℕ) : ℝ) ≤
          (1 / 2 : ℝ) * (((outN D v).card : ℝ) * ((outN D v).card : ℝ)) := by
        have : (2 : ℝ) * ((∑ c ∈ outN D v, (outN D c ∩ outN D v).card : ℕ) : ℝ) ≤
            ((outN D v).card : ℝ) * ((outN D v).card : ℝ) := by exact_mod_cast hori
        linarith
      rw [div_le_iff₀ hdv_pos]
      linarith
  have hbe : (∑ u ∈ U, ((outN D u ∩ U).card : ℝ)) = ∑ v ∈ U, ((inN D v ∩ U).card : ℝ) := by
    have hnat : (∑ u ∈ U, (outN D u ∩ U).card) = ∑ v ∈ U, (inN D v ∩ U).card := by
      have hL : (∑ u ∈ U, (outN D u ∩ U).card) = ∑ u ∈ U, ∑ v ∈ U, if D u v then 1 else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext v; simp [mem_inter, mem_outN, and_comm]
      have hR : (∑ v ∈ U, (inN D v ∩ U).card) = ∑ v ∈ U, ∑ u ∈ U, if D u v then 1 else 0 := by
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext u; simp [mem_inter, mem_inN, and_comm]
      rw [hL, hR, sum_comm]
    exact_mod_cast hnat
  -- Multiply `hM` by `√2`: `2√2 ∑ √(b_v d_v) ≤ 3 ∑ |N₂⁺| + 2 ∑ d_v`!
  -- And pointwise for `2 b_v ≤ d_v`: `6 b_v ≤ d_v + 2√2 √(b_v d_v)`!
  -- Proof of pointwise: `√(2 b_v) ≤ √d_v`, so `2 b_v ≤ √(2 b_v d_v)`, hence
  -- `6 b_v - 2√2 √(b_v d_v) = 6 b_v - 2 √(2 b_v d_v) ≤ 6 b_v - 4 b_v = 2 b_v ≤ d_v`!
  have hpt_bd : ∀ v ∈ U,
      6 * ((inN D v ∩ U).card : ℝ) ≤
      ((outN D v).card : ℝ) +
        2 * Real.sqrt 2 * Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
    intro v hv
    have hh : 2 * ((inN D v ∩ U).card : ℝ) ≤ ((outN D v).card : ℝ) := by exact_mod_cast hhalf v hv
    have hsq : 2 * ((inN D v ∩ U).card : ℝ) ≤
        Real.sqrt 2 * Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by
      have h1 : (2 * ((inN D v ∩ U).card : ℝ)) ^ 2 ≤
          (Real.sqrt 2 * Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        nlinarith [Nat.cast_nonneg (α := ℝ) (inN D v ∩ U).card]
      nlinarith [Nat.cast_nonneg (α := ℝ) (inN D v ∩ U).card,
        mul_nonneg hs2.le (Real.sqrt_nonneg (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)))]
    linarith
  have hsum_bd := sum_le_sum hpt_bd
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hsum_bd
  have hM2 : 2 * Real.sqrt 2 * ∑ v ∈ U, Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) ≤
      3 * (∑ u ∈ U, ((secondOutN D u).card : ℝ)) + 2 * (∑ u ∈ U, ((outN D u).card : ℝ)) := by
    have hcomb : 2 * ∑ v ∈ U, Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) ≤
        (3 / Real.sqrt 2) * (∑ u ∈ U, ((secondOutN D u).card : ℝ)) +
        (2 / Real.sqrt 2) * (∑ u ∈ U, ((outN D u).card : ℝ)) := by
      have hθs := mul_le_mul_of_nonneg_left hs_le hθ.le
      have hθt := mul_le_mul_of_nonneg_left htt_le (inv_nonneg.mpr hθ.le)
      have hcoef : θ + θ⁻¹ * (1 / 2 : ℝ) = 2 / Real.sqrt 2 := by
        rw [hθinv]; dsimp only [θ]
        field_simp [hs2.ne']
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      have hcomb_d : θ * (∑ u ∈ U, ((outN D u).card : ℝ)) +
          θ⁻¹ * ((1 / 2 : ℝ) * ∑ v ∈ U, ((outN D v).card : ℝ)) =
          (2 / Real.sqrt 2) * (∑ u ∈ U, ((outN D u).card : ℝ)) := by
        rw [← mul_assoc, ← add_mul, hcoef]
      rw [hθsum] at hM
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hs2.le
    have hL : Real.sqrt 2 * (2 * ∑ v ∈ U, Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ))) =
        2 * Real.sqrt 2 * ∑ v ∈ U, Real.sqrt (((inN D v ∩ U).card : ℝ) * ((outN D v).card : ℝ)) := by ring
    have hR : Real.sqrt 2 * ((3 / Real.sqrt 2) * (∑ u ∈ U, ((secondOutN D u).card : ℝ)) +
        (2 / Real.sqrt 2) * (∑ u ∈ U, ((outN D u).card : ℝ))) =
        3 * (∑ u ∈ U, ((secondOutN D u).card : ℝ)) + 2 * (∑ u ∈ U, ((outN D u).card : ℝ)) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hs2.ne', mul_div_cancel₀ _ hs2.ne']
    linarith
  have hreal : 2 * (∑ u ∈ U, ((outN D u ∩ U).card : ℝ)) ≤
      (∑ u ∈ U, ((outN D u).card : ℝ)) + (∑ u ∈ U, ((secondOutN D u).card : ℝ)) := by
    linarith
  rw [sum_add_distrib]
  exact_mod_cast hreal

end GaleChargeRelay

/-! ## Section 5.8: Breaking the Cyclic-Neighborhood Barrier for ALL `r ≥ 3`
    (`thm:hall-bwd-master` & `thm:girth-r-all`: All `r`-Regular Girth-`≥ r` Digraphs!) -/

section GirthRBarrierBreak

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma hasWalk_trans {D : V → V → Prop} : ∀ {k₁ k₂ : ℕ} {u v w : V},
    hasWalk D k₁ u v → hasWalk D k₂ v w → hasWalk D (k₁ + k₂) u w
  | 0, _, _, _, _, h1, h2 => by
      have heq : _ = _ := h1
      subst heq; simpa [hasWalk] using h2
  | k₁ + 1, k₂, u, v, w, ⟨x, hux, hxv⟩, h2 => by
      rw [Nat.succ_add]
      exact ⟨x, hux, hasWalk_trans hxv h2⟩

omit [Fintype V] [DecidableEq V] in
lemma hasWalk_rev {D : V → V → Prop} : ∀ {k : ℕ} {u v : V},
    hasWalk (revAdj D) k u v → hasWalk D k v u
  | 0, _, _, h => h.symm
  | k + 1, u, v, ⟨x, hux, hxv⟩ => by
      have h1 : hasWalk D k v x := hasWalk_rev hxv
      have h2 : hasWalk D 1 x u := ⟨u, hux, rfl⟩
      exact hasWalk_trans h1 h2

omit [Fintype V] [DecidableEq V] in
lemma isQFree_rev {D : V → V → Prop} {q : ℕ} (hf : IsQFree D q) : IsQFree (revAdj D) q :=
  fun k hk1 hkq u hw => hf k hk1 hkq u (hasWalk_rev hw)

/-- In any `q`-free digraph (`q ≥ 1`), every nonempty subset `S` of size `≤ q` has a sink. -/
lemma exists_sink_of_isQFree_card_le {D : V → V → Prop} [DecidableRel D] {q : ℕ}
    (hf : IsQFree D q) {S : Finset V} (hne : S.Nonempty) (hcard : S.card ≤ q) :
    ∃ y₀ ∈ S, outN D y₀ ∩ S = ∅ := by
  by_contra hno
  push Not at hno
  have hnext : ∀ x : {v // v ∈ S}, ∃ y : {v // v ∈ S}, D x.1 y.1 := by
    intro x
    obtain ⟨y, hy⟩ := hno x.1 x.2
    exact ⟨⟨y, (mem_inter.mp hy).2⟩, mem_outN.mp (mem_inter.mp hy).1⟩
  choose step hstep using hnext
  obtain ⟨x₀, hx₀⟩ := hne
  let seq : ℕ → {v // v ∈ S} := fun k => step^[k] ⟨x₀, hx₀⟩
  have hwalk : ∀ (i d : ℕ), hasWalk D d (seq i).1 (seq (i + d)).1 := by
    intro i d
    induction d generalizing i with
    | zero => simp [hasWalk]
    | succ d ih =>
        have h1 : D (seq i).1 (seq (i + 1)).1 := by
          dsimp only [seq]
          rw [Function.iterate_succ_apply']
          exact hstep (step^[i] ⟨x₀, hx₀⟩)
        have h2 : hasWalk D d (seq (i + 1)).1 (seq ((i + 1) + d)).1 := ih (i + 1)
        have heq : (i + 1) + d = i + (d + 1) := by omega
        rw [heq] at h2
        exact ⟨(seq (i + 1)).1, h1, h2⟩
  have hlt : Fintype.card {v // v ∈ S} < Fintype.card (Fin (S.card + 1)) := by
    simp
  obtain ⟨a, b, hne_ab, heq_ab⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (S.card + 1) => seq i.1) hlt
  have hcase : ∀ (i j : ℕ), i < j → j ≤ S.card → seq i = seq j → False := by
    intro i j hij hj heq
    have hw := hwalk i (j - i)
    have hadd : i + (j - i) = j := by omega
    rw [hadd, ← heq] at hw
    exact hf (j - i) (by omega) (by omega) (seq i).1 hw
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt' | hgt'
  · exact hcase a.1 b.1 hlt' (by omega) heq_ab
  · exact hcase b.1 a.1 hgt' (by omega) heq_ab.symm

/-- **Exact Structure of Cyclic Out-Neighborhoods at Girth `≥ r` (`r ≥ 3`):**
In any `r`-regular (`r ≥ 3`) digraph with `IsQFree D (r - 1)`:
1. Every vertex `u` has `r - 1 ≤ |N₂⁺(u)|`.
2. Every vertex `z` with `|N₂⁺(z)| = r - 1` has `D[outN D z] ≅ C_r` and complete `outN D z → N₂⁺(z)`
   of size `r - 1`, forcing every `x ∈ outN D z` to satisfy `r + 1 ≤ |N₂⁺(x)|` and to have an
   out-neighbor `x⁺ ∈ outN D x ∩ outN D z`. -/
lemma girth_r_outN_structure {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 3 ≤ r)
    (hf : IsQFree D (r - 1)) (hreg : IsOutRegular D r) :
    (∀ u : V, r - 1 ≤ (secondOutN D u).card) ∧
    (∀ z : V, (secondOutN D z).card = r - 1 →
      ∀ x ∈ outN D z, r + 1 ≤ (secondOutN D x).card ∧ ∃ x' ∈ outN D z, D x x') := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  -- Core lemma: if `S = outN D z` has no sink, then every `x ∈ S` has unique out-neighbor `x⁺ ∈ S`,
  -- and `x⁺⁺ ∈ outN D x⁺ ∩ S` satisfies `x⁺⁺ ≠ x`, `x⁺⁺ ≠ x⁺`, `¬ D x x⁺⁺`!
  have hcyc : ∀ z : V, (∀ x ∈ outN D z, (outN D x ∩ outN D z).Nonempty) →
      ∀ x ∈ outN D z, ∃ x1 x2 : V,
        x1 ∈ outN D z ∧ x2 ∈ outN D z ∧
        outN D x ∩ outN D z = {x1} ∧ D x1 x2 ∧ x2 ≠ x ∧ x2 ≠ x1 ∧ ¬ D x x2 := by
    intro z hnosink
    let S : Finset V := outN D z
    have hScard : S.card = r := hreg z
    have hnext : ∀ x : {v // v ∈ S}, ∃ y : {v // v ∈ S}, D x.1 y.1 := by
      intro x
      obtain ⟨y, hy⟩ := hnosink x.1 x.2
      exact ⟨⟨y, (mem_inter.mp hy).2⟩, mem_outN.mp (mem_inter.mp hy).1⟩
    choose step hstep using hnext
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hSne
    let seq : ℕ → {v // v ∈ S} := fun k => step^[k] ⟨v₀, hv₀⟩
    have hwalk : ∀ (i d : ℕ), hasWalk D d (seq i).1 (seq (i + d)).1 := by
      intro i d
      induction d generalizing i with
      | zero => simp [hasWalk]
      | succ d ih =>
          have h1 : D (seq i).1 (seq (i + 1)).1 := by
            dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hstep _
          have h2 : hasWalk D d (seq (i + 1)).1 (seq ((i + 1) + d)).1 := ih (i + 1)
          have heq : (i + 1) + d = i + (d + 1) := by omega
          rw [heq] at h2
          exact ⟨(seq (i + 1)).1, h1, h2⟩
    have hlt : Fintype.card {v // v ∈ S} < Fintype.card (Fin (r + 1)) := by
      simp [hScard]
    obtain ⟨a, b, hne_ab, heq_ab⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (r + 1) => seq i.1) hlt
    -- Any collision `seq i = seq j` with `0 ≤ i < j ≤ r` must satisfy `j - i = r`, i.e. `i = 0, j = r`!
    have hno_short : ∀ (i j : ℕ), i < j → j - i ≤ r - 1 → seq i ≠ seq j := by
      intro i j hij hle heq
      have hw := hwalk i (j - i)
      have hadd : i + (j - i) = j := by omega
      rw [hadd, ← heq] at hw
      exact hf (j - i) (by omega) hle (seq i).1 hw
    have hseq0r : seq 0 = seq r := by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt' | hgt'
      · have hdiff : b.1 - a.1 = r := by
          by_contra hne
          exact hno_short a.1 b.1 hlt' (by omega) heq_ab
        have ha0 : a.1 = 0 := by omega
        have hb : b.1 = r := by omega
        rwa [ha0, hb] at heq_ab
      · have hdiff : a.1 - b.1 = r := by
          by_contra hne
          exact hno_short b.1 a.1 hgt' (by omega) heq_ab.symm
        have hb0 : b.1 = 0 := by omega
        have ha : a.1 = r := by omega
        rw [ha, hb0] at heq_ab
        exact heq_ab.symm
    -- `seq` is periodic with period `r`, and `seq 0, ..., seq (r - 1)` biject onto `S`!
    have hper : ∀ k, seq (k + r) = seq k := by
      intro k
      induction k with
      | zero => simpa using hseq0r.symm
      | succ k ih =>
          dsimp only [seq] at ih ⊢
          have h1 : k + 1 + r = (k + r) + 1 := by omega
          rw [h1, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hinj : ∀ (i j : Fin r), seq i.1 = seq j.1 → i = j := by
      intro i j heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
      · exact hno_short i.1 j.1 hlt' (by omega) heq
      · exact hno_short j.1 i.1 hgt' (by omega) heq.symm
    have hsurj : ∀ x ∈ S, ∃ i : Fin r, (seq i.1).1 = x := by
      let img : Finset V := univ.image fun i : Fin r => (seq i.1).1
      have hsub : img ⊆ S := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        exact (seq i.1).2
      have hcard_img : img.card = r := by
        rw [card_image_of_injective]
        · simp
        · intro i j heq
          exact hinj i j (Subtype.ext heq)
      have heqS : img = S := Finset.eq_of_subset_of_card_le hsub (by omega)
      intro x hx
      rw [← heqS] at hx
      obtain ⟨i, _, hi⟩ := mem_image.mp hx
      exact ⟨i, hi⟩
    intro x hx
    obtain ⟨i, hi⟩ := hsurj x hx
    let x1 : V := (seq (i.1 + 1)).1
    let x2 : V := (seq (i.1 + 2)).1
    have hx1S : x1 ∈ S := (seq (i.1 + 1)).2
    have hx2S : x2 ∈ S := (seq (i.1 + 2)).2
    have hxx1 : D x x1 := by
      rw [← hi]; dsimp only [x1, seq]; rw [Function.iterate_succ_apply']; exact hstep _
    have hx1x2 : D x1 x2 := by
      dsimp only [x1, x2, seq]
      have hstep2 : step^[i.1 + 2] ⟨v₀, hv₀⟩ = step (step^[i.1 + 1] ⟨v₀, hv₀⟩) :=
        Function.iterate_succ_apply' step (i.1 + 1) _
      rw [hstep2]
      exact hstep _
    -- Unique out-neighbor in `S`: any `y ∈ outN D x ∩ S` must equal `x1` (no chords!).
    have huniq : outN D x ∩ S = {x1} := by
      ext y
      simp only [mem_inter, mem_outN, mem_singleton]
      constructor
      · rintro ⟨hxy, hyS⟩
        obtain ⟨j, hj⟩ := hsurj y hyS
        by_contra hyne
        -- Build a short walk from `y = seq j` back to `x = seq i` of length `d ∈ [0, r - 2]`!
        have hstep_mod : ∀ (k : ℕ), seq (k % r) = seq k := by
          intro k
          induction k using Nat.strongRecOn with
          | ind k ih =>
              by_cases hkr : k < r
              · rw [Nat.mod_eq_of_lt hkr]
              · have hsub : k = (k - r) + r := by omega
                have hmod : k % r = (k - r) % r := by
                  conv_lhs => rw [hsub, Nat.add_mod_right]
                rw [hmod, ih (k - r) (by omega), ← hper (k - r), ← hsub]
        have hji_ne : j.1 ≠ (i.1 + 1) % r := by
          intro hjeq
          apply hyne
          rw [← hj, hjeq, hstep_mod (i.1 + 1)]
        have hji_ne0 : j.1 ≠ i.1 := by
          intro hjeq
          have : y = x := by rw [← hj, hjeq, hi]
          exact isQFree_irrefl (by omega) hf x (this ▸ hxy)
        let d : ℕ := if j.1 < i.1 then i.1 - j.1 else i.1 + r - j.1
        have hd_ge : 1 ≤ d := by dsimp only [d]; split_ifs <;> omega
        have hd_le : d ≤ r - 2 := by
          dsimp only [d]
          split_ifs with hji
          · -- `j < i < r`, and `j ≠ (i + 1) % r`; if `i - j = r - 1` then `j = 0, i = r - 1`, so `(i + 1) % r = 0 = j`!
            have hmod : (i.1 + 1) % r = if i.1 + 1 = r then 0 else i.1 + 1 := by
              split_ifs with h1
              · rw [h1, Nat.mod_self]
              · exact Nat.mod_eq_of_lt (by omega)
            rw [hmod] at hji_ne
            split_ifs at hji_ne <;> omega
          · -- `i < j < r`, and `j ≠ (i + 1) % r = i + 1`, so `j ≥ i + 2`, hence `i + r - j ≤ r - 2`!
            have hmod : (i.1 + 1) % r = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod] at hji_ne
            omega
        have hback : hasWalk D d y x := by
          have hw := hwalk j.1 d
          rw [hj] at hw
          have heq_end : seq (j.1 + d) = seq i.1 := by
            dsimp only [d]
            split_ifs with hji
            · have : j.1 + (i.1 - j.1) = i.1 := by omega
              rw [this]
            · have : j.1 + (i.1 + r - j.1) = i.1 + r := by omega
              rw [this, hper]
          rw [heq_end, hi] at hw
          exact hw
        exact hf (d + 1) (by omega) (by omega) x ⟨y, hxy, hback⟩
      · rintro rfl; exact ⟨hxx1, hx1S⟩
    have hx2_ne_x : x2 ≠ x := fun h => isQFree_asymm (by omega) hf hxx1 (h ▸ hx1x2)
    have hx2_ne_x1 : x2 ≠ x1 := fun h => isQFree_irrefl (by omega) hf x1 (h ▸ hx1x2)
    have hnx2 : ¬ D x x2 := by
      intro hxx2
      have hmem : x2 ∈ outN D x ∩ S := mem_inter.mpr ⟨mem_outN.mpr hxx2, hx2S⟩
      rw [huniq, mem_singleton] at hmem
      exact hx2_ne_x1 hmem
    exact ⟨x1, x2, hx1S, hx2S, huniq, hx1x2, hx2_ne_x, hx2_ne_x1, hnx2⟩
  constructor
  · -- Part 1: `∀ u, r - 1 ≤ |N₂⁺(u)|`.
    intro u
    by_cases hsink : ∃ y₀ ∈ outN D u, outN D y₀ ∩ outN D u = ∅
    · obtain ⟨y₀, hy₀, h0⟩ := hsink
      have hpt := pointwise_subset_secondOutN hf2 hreg univ u (by simpa [inter_univ] using hy₀)
      simp only [inter_univ, hreg u, h0, card_empty, add_zero] at hpt
      omega
    · push Not at hsink
      have hSne : (outN D u).Nonempty := Finset.card_pos.mp (by rw [hreg u]; omega)
      obtain ⟨x, hx⟩ := hSne
      obtain ⟨x1, _, _, _, huniq, _, _, _, _⟩ := hcyc u hsink x hx
      have hpt := pointwise_subset_secondOutN hf2 hreg univ u (by simpa [inter_univ] using hx)
      simp only [inter_univ, hreg u, huniq, card_singleton] at hpt
      omega
  · -- Part 2: `|N₂⁺(z)| = r - 1` → every `x ∈ outN D z` has `|N₂⁺(x)| ≥ r + 1` and `x' ∈ outN D z` with `D x x'`.
    intro z hbad
    have hnosink : ∀ x ∈ outN D z, (outN D x ∩ outN D z).Nonempty := by
      by_contra h
      push Not at h
      obtain ⟨y₀, hy₀, h0⟩ := h
      have hpt := pointwise_subset_secondOutN hf2 hreg univ z (by simpa [inter_univ] using hy₀)
      simp only [inter_univ, hreg z, h0, card_empty, add_zero] at hpt
      omega
    -- Every `x ∈ outN D z` has `outN D x \ outN D z = secondOutN D z` (complete `outN D z → B_z`)!
    have hcomp : ∀ x ∈ outN D z, outN D x \ outN D z = secondOutN D z := by
      intro x hx
      obtain ⟨x1, _, _, _, huniq, _, _, _, _⟩ := hcyc z hnosink x hx
      have hsub : outN D x \ outN D z ⊆ secondOutN D z := by
        intro w hw
        obtain ⟨hxw, hnu⟩ := mem_sdiff.mp hw
        refine mem_secondOutN.mpr ⟨?_, fun hzw => hnu (mem_outN.mpr hzw), x, mem_outN.mp hx, mem_outN.mp hxw⟩
        rintro rfl
        exact isQFree_asymm (by omega) hf (mem_outN.mp hx) (mem_outN.mp hxw)
      have hsd := card_sdiff_add_card_inter (outN D x) (outN D z)
      rw [hreg x, huniq, card_singleton] at hsd
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    -- `B_z = secondOutN D z` has size `r - 1`, so it admits a sink `b*`!
    have hBne : (secondOutN D z).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨bStar, hbStar, hbSink⟩ := exists_sink_of_isQFree_card_le hf hBne (by omega)
    intro x hx
    obtain ⟨x1, x2, hx1S, hx2S, huniq, hx1x2, hx2_ne_x, hx2_ne_x1, hnx2⟩ := hcyc z hnosink x hx
    refine ⟨?_, x1, hx1S, mem_outN.mp (mem_inter.mp (huniq.symm ▸ mem_singleton_self x1)).1⟩
    -- Show `insert x2 (outN D bStar) ⊆ secondOutN D x` and `x2 ∉ outN D bStar`!
    have hxb : D x bStar := by
      have hmem : bStar ∈ outN D x \ outN D z := (hcomp x hx).symm ▸ hbStar
      exact mem_outN.mp (mem_sdiff.mp hmem).1
    have hx1_edge : D x x1 := mem_outN.mp (mem_inter.mp (huniq.symm ▸ mem_singleton_self x1)).1
    have hx2_mem : x2 ∈ secondOutN D x :=
      mem_secondOutN.mpr ⟨hx2_ne_x, hnx2, x1, hx1_edge, hx1x2⟩
    have hbOut_disj_Oz : ∀ w ∈ outN D bStar, w ∉ outN D z := by
      intro w hw hwz
      have hwb : D w bStar := mem_outN.mp (mem_sdiff.mp ((hcomp w hwz).symm ▸ hbStar)).1
      exact isQFree_asymm (by omega) hf hwb (mem_outN.mp hw)
    have hbOut_sub : outN D bStar ⊆ secondOutN D x := by
      intro w hw
      have hbw : D bStar w := mem_outN.mp hw
      refine mem_secondOutN.mpr ⟨?_, ?_, bStar, hxb, hbw⟩
      · rintro rfl; exact isQFree_asymm (by omega) hf hxb hbw
      · intro hxw
        by_cases hwz : w ∈ outN D z
        · exact hbOut_disj_Oz w hw hwz
        · have hwB : w ∈ secondOutN D z := by
            rw [← hcomp x hx]; exact mem_sdiff.mpr ⟨mem_outN.mpr hxw, hwz⟩
          have : w ∈ outN D bStar ∩ secondOutN D z := mem_inter.mpr ⟨hw, hwB⟩
          rw [hbSink] at this
          exact Finset.notMem_empty w this
    have hx2_not_bOut : x2 ∉ outN D bStar := fun h => hbOut_disj_Oz x2 h hx2S
    have hsub_all : insert x2 (outN D bStar) ⊆ secondOutN D x :=
      insert_subset hx2_mem hbOut_sub
    have hcard := card_le_card hsub_all
    rw [card_insert_of_notMem hx2_not_bOut, hreg bStar] at hcard
    omega

/-- **FLAGSHIP THEOREM (`thm:girth-r-all`(i)): Explicit Two-Valued Perron Witness for `EulerianQ`
on ALL `r`-Regular Digraphs of Girth `≥ r` (`r ≥ 3`, including ALL 3-regular oriented and
ALL 4-regular 3-free digraphs — breaking the cyclic-neighborhood barrier for ALL `r ≥ 3`!):** -/
theorem eulerianQ_of_regular_girth_ge {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 3 ≤ r)
    (hf : IsQFree D (r - 1)) (hreg : IsOutRegular D r) :
    EulerianQ D := by
  obtain ⟨hmin, hbad_str⟩ := girth_r_outN_structure hr hf hreg
  let Vbad : Finset V := univ.filter fun z => (secondOutN D z).card = r - 1
  let Scyc : Finset V := Vbad.biUnion (outN D)
  let y : V → ℝ := fun v => if v ∈ Scyc then ((r - 1 : ℕ) : ℝ) / (r : ℝ) else 1
  have hrp : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrm1p : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hy_le_one : ∀ v, y v ≤ 1 := by
    intro v; dsimp only [y]; split_ifs
    · rw [div_le_one hrp]; exact_mod_cast (by omega : r - 1 ≤ r)
    · exact le_refl 1
  refine ⟨y, ?_, ?_⟩
  · intro v; dsimp only [y]; split_ifs
    · exact div_pos hrm1p hrp
    · exact zero_lt_one
  · intro u
    by_cases huS : u ∈ Scyc
    · -- Case 1: `u ∈ Scyc` → `|N₂⁺(u)| ≥ r + 1` and `∃ u' ∈ outN D u ∩ Scyc`!
      obtain ⟨z, hzV, huz⟩ := mem_biUnion.mp huS
      obtain ⟨huN2, u', hu'z, huu'⟩ := hbad_str z (mem_filter.mp hzV).2 u huz
      have hu'S : u' ∈ Scyc := mem_biUnion.mpr ⟨z, hzV, hu'z⟩
      have hu'O : u' ∈ outN D u := mem_outN.mpr huu'
      have hsum_le : ∑ v ∈ outN D u, y v ≤ ((r - 1 : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ) / (r : ℝ) := by
        rw [← add_sum_erase _ _ hu'O]
        have h1 : y u' = ((r - 1 : ℕ) : ℝ) / (r : ℝ) := by simp [y, hu'S]
        have h2 : ∑ v ∈ (outN D u).erase u', y v ≤ ∑ _v ∈ (outN D u).erase u', (1 : ℝ) :=
          sum_le_sum fun v _ => hy_le_one v
        rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hu'O, hreg u] at h2
        linarith
      have hyu : y u = ((r - 1 : ℕ) : ℝ) / (r : ℝ) := by simp [y, huS]
      rw [hyu]
      have hN2R : ((r + 1 : ℕ) : ℝ) ≤ ((secondOutN D u).card : ℝ) := by exact_mod_cast huN2
      have hcalc : ((r - 1 : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ) / (r : ℝ) =
          ((r + 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) / (r : ℝ)) := by
        have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        field_simp [hrp.ne']
      have hmul := mul_le_mul_of_nonneg_right hN2R (div_nonneg hrm1p.le hrp.le)
      linarith
    · by_cases huB : u ∈ Vbad
      · -- Case 2: `u ∈ Vbad` (`u ∉ Scyc`) → `y u = 1`, `∀ v ∈ outN D u, y v = (r-1)/r`!
        have hyu : y u = 1 := by simp [y, huS]
        rw [hyu, mul_one]
        have hsum : ∑ v ∈ outN D u, y v = ((r - 1 : ℕ) : ℝ) := by
          have hpt : ∀ v ∈ outN D u, y v = ((r - 1 : ℕ) : ℝ) / (r : ℝ) := fun v hv => by
            have hvS : v ∈ Scyc := mem_biUnion.mpr ⟨u, huB, hv⟩
            simp [y, hvS]
          rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul, hreg u, mul_div_cancel₀ _ hrp.ne']
        rw [hsum, (mem_filter.mp huB).2]
      · -- Case 3: `u ∉ Scyc ∪ Vbad` → `y u = 1`, `|N₂⁺(u)| ≥ r`!
        have hyu : y u = 1 := by simp [y, huS]
        rw [hyu, mul_one]
        have hN2ge : r ≤ (secondOutN D u).card := by
          have h1 := hmin u
          have hne : (secondOutN D u).card ≠ r - 1 := fun heq => huB (mem_filter.mpr ⟨mem_univ u, heq⟩)
          omega
        calc
          ∑ v ∈ outN D u, y v ≤ ∑ _v ∈ outN D u, (1 : ℝ) := sum_le_sum fun v _ => hy_le_one v
          _ = (r : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hreg u]
          _ ≤ ((secondOutN D u).card : ℝ) := by exact_mod_cast hN2ge

/-- **Universal `r`-Regular `HALL-BWD` Column-Partition Master Bound (`thm:hall-bwd-master`(ii)):**
On ANY `r`-regular oriented digraph `D` and ANY arc subset `S ⊆ A`, partitioning `V = T ⊔ P ⊔ E`
into full (`|Y_c| = r`), partial (`1 ≤ |Y_c| ≤ r - 1`), and empty (`Y_c = ∅`) columns:
`∑ c ∈ T, (|N₂⁻(c)| - r) + ∑ c ∈ P, (r - |Y_c| - d⁻_{Y_c}(y_c)) + ∑ c ∈ E, (|I_c ∩ T| - d⁻_{I_c ∩ T}(x_c))`
is a lower bound on `(∑ c, |Z_c(S)|) + |N₂(S)| - 2 * |S|`. -/
theorem hallBwd_regular_master_col {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    (hf2 : IsQFree D 2) (hin : ∀ v, (inN D v).card = r)
    (S : Finset (V × V)) (hSarc : ∀ p ∈ S, D p.1 p.2)
    (yP : V → V) (hyP : ∀ c, 1 ≤ ((S.filter fun p => p.2 = c).image Prod.fst).card →
      ((S.filter fun p => p.2 = c).image Prod.fst).card ≤ r - 1 →
      yP c ∈ (S.filter fun p => p.2 = c).image Prod.fst)
    (xE : V → V) (hxE : ∀ c, ((S.filter fun p => p.2 = c).image Prod.fst) = ∅ →
      (inN D c ∩ univ.filter fun v => ((S.filter fun p => p.2 = v).image Prod.fst).card = r).Nonempty →
      xE c ∈ inN D c ∩ univ.filter fun v => ((S.filter fun p => p.2 = v).image Prod.fst).card = r) :
    let Y : V → Finset V := fun c => (S.filter fun p => p.2 = c).image Prod.fst
    let Z : V → Finset V := fun c => (Y c ∪ (Y c).biUnion (inN D)) ∩ inN D c
    let N2S : Finset (V × V) := univ.filter fun q =>
      q.2 ∈ secondOutN D q.1 ∧
      ((∃ v, (q.1, v) ∈ S ∧ D v q.2) ∨ (∃ u, D q.1 u ∧ (u, q.2) ∈ S))
    let T : Finset V := univ.filter fun c => (Y c).card = r
    let P : Finset V := univ.filter fun c => 1 ≤ (Y c).card ∧ (Y c).card ≤ r - 1
    let E : Finset V := univ.filter fun c => (Y c).card = 0
    (∑ c ∈ T, (((secondOutN (revAdj D) c).card : ℤ) - (r : ℤ))) +
    (∑ c ∈ P, ((r : ℤ) - ((Y c).card : ℤ) - ((inN D (yP c) ∩ Y c).card : ℤ))) +
    (∑ c ∈ E, if (inN D c ∩ T).Nonempty then
      (((inN D c ∩ T).card : ℤ) - ((inN D (xE c) ∩ (inN D c ∩ T)).card : ℤ)) else 0) ≤
    ((∑ c, (Z c).card : ℕ) : ℤ) + (N2S.card : ℤ) - 2 * (S.card : ℤ) := by
  intro Y Z N2S T P E
  have hYsub : ∀ c, Y c ⊆ inN D c := by
    intro c u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    obtain ⟨hpS, hp2⟩ := mem_filter.mp hp
    exact mem_inN.mpr (hp2 ▸ hSarc p hpS)
  have hYle : ∀ c, (Y c).card ≤ r := fun c => by rw [← hin c]; exact card_le_card (hYsub c)
  have hSsum : S.card = ∑ c, (Y c).card := by
    have hpart : ∀ c, (Y c).card = (S.filter fun p => p.2 = c).card := fun c => by
      dsimp only [Y]
      refine card_image_of_injOn fun p1 hp1 p2 hp2 heq => ?_
      exact Prod.ext heq ((mem_filter.mp hp1).2.trans (mem_filter.mp hp2).2.symm)
    simp_rw [hpart]
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := S) (t := (univ : Finset V))
      (fun _ _ => mem_univ _)
    exact hfib
  -- Partition `N2S` by second coordinate `c : V`: `N2S.card = ∑ c, (N2S.filter (·.2 = c)).card`!
  let N2c : V → Finset V := fun c => (N2S.filter fun q => q.2 = c).image Prod.fst
  have hN2sum : N2S.card = ∑ c, (N2c c).card := by
    have hpart : ∀ c, (N2c c).card = (N2S.filter fun q => q.2 = c).card := fun c => by
      dsimp only [N2c]
      refine card_image_of_injOn fun q1 hq1 q2 hq2 heq => ?_
      exact Prod.ext heq ((mem_filter.mp hq1).2.trans (mem_filter.mp hq2).2.symm)
    simp_rw [hpart]
    exact Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := N2S) (t := (univ : Finset V))
      (fun _ _ => mem_univ _)
  -- Partition `univ = T ⊔ P ⊔ E` and prove the pointwise inequality on each vertex `c : V`!
  have hpt : ∀ c : V,
      (if c ∈ T then (((secondOutN (revAdj D) c).card : ℤ) - (r : ℤ))
       else if c ∈ P then ((r : ℤ) - ((Y c).card : ℤ) - ((inN D (yP c) ∩ Y c).card : ℤ))
       else if (inN D c ∩ T).Nonempty then
         (((inN D c ∩ T).card : ℤ) - ((inN D (xE c) ∩ (inN D c ∩ T)).card : ℤ)) else 0) ≤
      ((Z c).card : ℤ) + ((N2c c).card : ℤ) - 2 * ((Y c).card : ℤ) := by
    intro c
    by_cases hcT : c ∈ T
    · simp only [hcT, ↓reduceIte]
      have hYc_eq : Y c = inN D c :=
        Finset.eq_of_subset_of_card_le (hYsub c) (by rw [hin c, (mem_filter.mp hcT).2])
      have hZc_eq : Z c = inN D c := by
        ext a; simp only [Z, mem_inter, mem_union, hYc_eq]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨Or.inl h, h⟩
      have hN2m_sub : secondOutN (revAdj D) c ⊆ N2c c := by
        intro a ha
        obtain ⟨hne, hno, u, hcu, hua⟩ := mem_secondOutN.mp ha
        have huc : D u c := hcu
        have hau : D a u := hua
        have hna : ¬ D a c := hno
        have huY : u ∈ Y c := hYc_eq.symm ▸ mem_inN.mpr huc
        obtain ⟨p, hp, rfl⟩ := mem_image.mp huY
        obtain ⟨hpS, hp2⟩ := mem_filter.mp hp
        have hucS : (p.1, c) ∈ S := by
          have : (p.1, c) = p := Prod.ext rfl hp2.symm
          exact this ▸ hpS
        refine mem_image.mpr ⟨(a, c), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩, rfl⟩
        · exact mem_secondOutN.mpr ⟨hne.symm, hna, p.1, hau, huc⟩
        · exact Or.inr ⟨p.1, hau, hucS⟩
      have h1 : (secondOutN (revAdj D) c).card ≤ (N2c c).card := card_le_card hN2m_sub
      rw [hZc_eq, hYc_eq, hin c]
      omega
    · by_cases hcP : c ∈ P
      · simp only [hcT, hcP, ↓reduceIte]
        obtain ⟨hY1, hYr⟩ := (mem_filter.mp hcP).2
        have hy_mem : yP c ∈ Y c := hyP c hY1 hYr
        let Uc : Finset V := (Y c).biUnion (inN D) \ inN D c
        have hUc_sub : Uc ⊆ N2c c := by
          intro a ha
          obtain ⟨haBi, hanot⟩ := mem_sdiff.mp ha
          obtain ⟨u, huY, hau⟩ := mem_biUnion.mp haBi
          obtain ⟨p, hp, rfl⟩ := mem_image.mp huY
          obtain ⟨hpS, hp2⟩ := mem_filter.mp hp
          have huc : D p.1 c := hp2 ▸ hSarc p hpS
          have hau' : D a p.1 := mem_inN.mp hau
          have hucS : (p.1, c) ∈ S := by
            have : (p.1, c) = p := Prod.ext rfl hp2.symm
            exact this ▸ hpS
          refine mem_image.mpr ⟨(a, c), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩, rfl⟩
          · refine mem_secondOutN.mpr ⟨?_, fun hac => hanot (mem_inN.mpr hac), p.1, hau', huc⟩
            intro heq; dsimp only at heq; exact isQFree_asymm (le_refl 2) hf2 hau' (heq ▸ huc)
          · exact Or.inr ⟨p.1, hau', hucS⟩
        have hdisjZU : Disjoint (Z c) Uc := by
          rw [Finset.disjoint_left]
          intro a h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
        have hunion : Z c ∪ Uc = Y c ∪ ((Y c).biUnion (inN D) \ Y c) := by
          ext a; simp only [Z, Uc, mem_union, mem_inter, mem_sdiff]
          constructor
          · rintro (⟨h1 | h2, _⟩ | ⟨h2, _⟩)
            · exact Or.inl h1
            · by_cases haY : a ∈ Y c
              · exact Or.inl haY
              · exact Or.inr ⟨h2, haY⟩
            · by_cases haY : a ∈ Y c
              · exact Or.inl haY
              · exact Or.inr ⟨h2, haY⟩
          · rintro (haY | ⟨h2, _⟩)
            · exact Or.inl ⟨Or.inl haY, hYsub c haY⟩
            · by_cases hac : a ∈ inN D c
              · exact Or.inl ⟨Or.inr h2, hac⟩
              · exact Or.inr ⟨h2, hac⟩
        have hcard_eq : (Z c).card + Uc.card = (Y c).card + ((Y c).biUnion (inN D) \ Y c).card := by
          rw [← card_union_of_disjoint hdisjZU, hunion, card_union_of_disjoint disjoint_sdiff]
        have hsub_y : inN D (yP c) \ Y c ⊆ (Y c).biUnion (inN D) \ Y c := fun a ha =>
          mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨yP c, hy_mem, (mem_sdiff.mp ha).1⟩, (mem_sdiff.mp ha).2⟩
        have h1 : Uc.card ≤ (N2c c).card := card_le_card hUc_sub
        have h2 : (inN D (yP c) \ Y c).card ≤ ((Y c).biUnion (inN D) \ Y c).card := card_le_card hsub_y
        have h3 := card_sdiff_add_card_inter (inN D (yP c)) (Y c)
        rw [hin (yP c)] at h3
        omega
      · -- Case `c ∈ E` (`Y c = ∅`)!
        simp only [hcT, hcP, ↓reduceIte]
        have hY0 : (Y c).card = 0 := by
          have hle := hYle c
          have h1 : (Y c).card ≠ r := fun h => hcT (mem_filter.mpr ⟨mem_univ c, h⟩)
          have h2 : ¬ (1 ≤ (Y c).card ∧ (Y c).card ≤ r - 1) :=
            fun h => hcP (mem_filter.mpr ⟨mem_univ c, h⟩)
          omega
        have hYemp : Y c = ∅ := Finset.card_eq_zero.mp hY0
        split_ifs with hne
        · have hx_mem : xE c ∈ inN D c ∩ T := hxE c hYemp hne
          have hxc : D (xE c) c := mem_inN.mp (mem_inter.mp hx_mem).1
          have hxT : xE c ∈ T := (mem_inter.mp hx_mem).2
          have hYx_eq : Y (xE c) = inN D (xE c) :=
            Finset.eq_of_subset_of_card_le (hYsub (xE c)) (by rw [hin (xE c), (mem_filter.mp hxT).2])
          -- Every `a ∈ inN D (xE c) \ inN D c` gives `(a, xE c) ∈ S` and `D (xE c) c`, so `a ∈ N2c c`!
          have hFsub : inN D (xE c) \ inN D c ⊆ N2c c := by
            intro a ha
            obtain ⟨hax, hanot⟩ := mem_sdiff.mp ha
            have haY : a ∈ Y (xE c) := hYx_eq.symm ▸ hax
            obtain ⟨p, hp, rfl⟩ := mem_image.mp haY
            obtain ⟨hpS, hp2⟩ := mem_filter.mp hp
            have haxS : (p.1, xE c) ∈ S := by
              have : (p.1, xE c) = p := Prod.ext rfl hp2.symm
              exact this ▸ hpS
            refine mem_image.mpr ⟨(p.1, c), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩, rfl⟩
            · refine mem_secondOutN.mpr ⟨?_, fun hac => hanot (mem_inN.mpr hac), xE c, mem_inN.mp hax, hxc⟩
              intro heq; exact isQFree_asymm (le_refl 2) hf2 (mem_inN.mp hax) (heq ▸ hxc)
            · exact Or.inl ⟨xE c, haxS, hxc⟩
          have h1 : (inN D (xE c) \ inN D c).card ≤ (N2c c).card := card_le_card hFsub
          have h2 := card_sdiff_add_card_inter (inN D (xE c)) (inN D c)
          rw [hin (xE c)] at h2
          have hsplit : inN D (xE c) ∩ inN D c ⊆
              (inN D (xE c) ∩ (inN D c ∩ T)) ∪ (inN D c \ T) := by
            intro a ha
            obtain ⟨h1, h2⟩ := mem_inter.mp ha
            by_cases haT : a ∈ T
            · exact mem_union_left _ (mem_inter.mpr ⟨h1, mem_inter.mpr ⟨h2, haT⟩⟩)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨h2, haT⟩)
          have h3 : (inN D (xE c) ∩ inN D c).card ≤
              (inN D (xE c) ∩ (inN D c ∩ T)).card + (inN D c \ T).card :=
            (card_le_card hsplit).trans (card_union_le _ _)
          have h4 := card_sdiff_add_card_inter (inN D c) T
          rw [hin c] at h4
          omega
        · omega
  have hsum := sum_le_sum fun c (_ : c ∈ univ) => hpt c
  have hRHS : (∑ c, (((Z c).card : ℤ) + ((N2c c).card : ℤ) - 2 * ((Y c).card : ℤ))) =
      ((∑ c, (Z c).card : ℕ) : ℤ) + (N2S.card : ℤ) - 2 * (S.card : ℤ) := by
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [hSsum, hN2sum]
    push_cast
    rfl
  -- Split LHS over the partition `univ = T ⊔ P ⊔ E`!
  have hdTP : Disjoint T P := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    have a1 := (mem_filter.mp h1).2
    have a2 := (mem_filter.mp h2).2
    omega
  have hdTPE : Disjoint (T ∪ P) E := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    have aE := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with hT | hP
    · have aT := (mem_filter.mp hT).2; omega
    · have aP := (mem_filter.mp hP).2; omega
  have hcov : (T ∪ P) ∪ E = univ := by
    ext c
    simp only [mem_union, mem_univ, iff_true, T, P, E, mem_filter, true_and]
    have hle := hYle c
    omega
  have hLHS :
      (∑ c : V,
        (if c ∈ T then (((secondOutN (revAdj D) c).card : ℤ) - (r : ℤ))
         else if c ∈ P then ((r : ℤ) - ((Y c).card : ℤ) - ((inN D (yP c) ∩ Y c).card : ℤ))
         else if (inN D c ∩ T).Nonempty then
           (((inN D c ∩ T).card : ℤ) - ((inN D (xE c) ∩ (inN D c ∩ T)).card : ℤ)) else 0)) =
      (∑ c ∈ T, (((secondOutN (revAdj D) c).card : ℤ) - (r : ℤ))) +
      (∑ c ∈ P, ((r : ℤ) - ((Y c).card : ℤ) - ((inN D (yP c) ∩ Y c).card : ℤ))) +
      (∑ c ∈ E, if (inN D c ∩ T).Nonempty then
        (((inN D c ∩ T).card : ℤ) - ((inN D (xE c) ∩ (inN D c ∩ T)).card : ℤ)) else 0) := by
    conv_lhs => rw [← hcov]
    rw [sum_union hdTPE, sum_union hdTP]
    congr 1
    · congr 1
      · refine sum_congr rfl fun c hc => by simp only [hc, ↓reduceIte]
      · refine sum_congr rfl fun c hc => ?_
        have hnotT : c ∉ T := Finset.disjoint_right.mp hdTP hc
        simp only [hnotT, hc, ↓reduceIte]
    · refine sum_congr rfl fun c hc => ?_
      have hnotTP : c ∉ T ∪ P := Finset.disjoint_right.mp hdTPE hc
      have hnotT : c ∉ T := fun h => hnotTP (mem_union_left _ h)
      have hnotP : c ∉ P := fun h => hnotTP (mem_union_right _ h)
      simp only [hnotT, hnotP, ↓reduceIte]
  linarith

/-- **FLAGSHIP THEOREM (`thm:girth-r-all`(ii)–(iii)): FULL CLOSURE OF `BwdTriOnlyFeasible`
FOR ALL `r`-REGULAR DIGRAPHS OF GIRTH `≥ r` (`r ≥ 3`, INCLUDING ALL 3-REGULAR ORIENTED AND
ALL 4-REGULAR 3-FREE DIGRAPHS — BREAKING THE CYCLIC-IN-NEIGHBORHOOD BARRIER FOR ALL `r ≥ 3`!):** -/
theorem bwdTriOnly_of_regular_girth_ge [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} (hr : 3 ≤ r) (hf : IsQFree D (r - 1))
    (hreg : IsOutRegular D r) (hin : ∀ v, (inN D v).card = r) :
    BwdTriOnlyFeasible D (fun _ => (1 : ℝ) / (Fintype.card V : ℝ)) := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  have hnp : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hrp : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  -- Step 1: Apply `girth_r_outN_structure` to `revAdj D` to get `MF-(1/r)` on `D^rev`!
  have hreg_rev : IsOutRegular (revAdj D) r := fun u => by
    have : outN (revAdj D) u = inN D u := by ext v; simp [mem_outN, mem_inN, revAdj]
    rw [this]; exact hin u
  obtain ⟨hmin_rev, hbad_rev⟩ := girth_r_outN_structure hr (isQFree_rev hf) hreg_rev
  let Vbadm : Finset V := univ.filter fun c => (secondOutN (revAdj D) c).card = r - 1
  -- Explicit `MF-(1/r)` cut bound: `r * ∑ c ∈ T, (r - |N₂⁻(c)|) ≤ e_D(T → V \ T)`!
  have hMF_rev : ∀ T : Finset V,
      (r : ℤ) * (∑ c ∈ T, ((r : ℤ) - ((secondOutN (revAdj D) c).card : ℤ))) ≤
        (∑ c ∈ univ \ T, ((inN D c ∩ T).card : ℤ)) := by
    intro T
    -- Flow `f(x → c) = 1` iff `c ∈ Vbadm` (scaled by `r`):
    -- For every `v : V`, `r * (r - |N₂⁻(v)|) ≤ (∑ x ∈ inN D v, f x v) - (∑ c ∈ outN D v, f v c)`!
    let f : V → V → ℤ := fun x c => if D x c ∧ c ∈ Vbadm then 1 else 0
    have hpt_f : ∀ v : V,
        (r : ℤ) * ((r : ℤ) - ((secondOutN (revAdj D) v).card : ℤ)) ≤
        (∑ x, f x v) - (∑ c, f v c) := by
      intro v
      by_cases hvB : v ∈ Vbadm
      · -- `v ∈ Vbadm`: `|N₂⁻(v)| = r - 1`, `∑ x, f x v = r`, and `∑ c, f v c = 0` (`Vbadm` independent)!
        have hcard : (secondOutN (revAdj D) v).card = r - 1 := (mem_filter.mp hvB).2
        have hin_f : (∑ x, f x v) = (r : ℤ) := by
          have h1 : (∑ x, f x v) = ∑ x, if D x v then (1 : ℤ) else 0 :=
            sum_congr rfl fun x _ => by simp [f, hvB]
          rw [h1, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          change ((inN D v).card : ℤ) = (r : ℤ)
          rw [hin v]
        have hout_f : (∑ c, f v c) = 0 := by
          refine sum_eq_zero fun c _ => ?_
          dsimp only [f]
          split_ifs with h
          · obtain ⟨hvc, hcB⟩ := h
            have hv_in : v ∈ outN (revAdj D) c := mem_outN.mpr hvc
            obtain ⟨hge, _⟩ := hbad_rev c (mem_filter.mp hcB).2 v hv_in
            omega
          · rfl
        rw [hin_f, hout_f, hcard]
        have hdiff : ((r : ℤ) - ((r - 1 : ℕ) : ℤ)) = 1 := by omega
        rw [hdiff, mul_one, sub_zero]
      · -- `v ∉ Vbadm`: `∑ x, f x v = 0`!
        have hin_f : (∑ x, f x v) = 0 := sum_eq_zero fun x _ => by simp [f, hvB]
        by_cases hhit : ∃ c ∈ Vbadm, D v c
        · obtain ⟨c, hcB, hvc⟩ := hhit
          obtain ⟨hge, _⟩ := hbad_rev c (mem_filter.mp hcB).2 v (mem_outN.mpr hvc)
          have hout_le : (∑ c', f v c') ≤ (r : ℤ) := by
            have h1 : (∑ c', f v c') ≤ ∑ c', if D v c' then (1 : ℤ) else 0 :=
              sum_le_sum fun c' _ => by
                dsimp only [f]
                split_ifs with h1 h2
                · exact le_refl 1
                · exact absurd h1.1 h2
                · exact zero_le_one
                · exact le_refl 0
            have h2 : (∑ c', if D v c' then (1 : ℤ) else 0) = ((outN D v).card : ℤ) := by
              rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl
            rw [h2, hreg v] at h1
            exact h1
          rw [hin_f]
          have hneg : (r : ℤ) * ((r : ℤ) - ((secondOutN (revAdj D) v).card : ℤ)) ≤ -(r : ℤ) := by
            nlinarith
          linarith
        · push Not at hhit
          have hout_f : (∑ c, f v c) = 0 := sum_eq_zero fun c _ => by
            dsimp only [f]; split_ifs with h
            · exact absurd h.1 (hhit c h.2)
            · rfl
          have hge : r ≤ (secondOutN (revAdj D) v).card := by
            have h1 := hmin_rev v
            have hne : (secondOutN (revAdj D) v).card ≠ r - 1 :=
              fun heq => hvB (mem_filter.mpr ⟨mem_univ v, heq⟩)
            omega
          rw [hin_f, hout_f]
          have : ((r : ℤ) - ((secondOutN (revAdj D) v).card : ℤ)) ≤ 0 := by omega
          nlinarith
    have hsum_f := sum_le_sum fun v (_ : v ∈ T) => hpt_f v
    rw [← mul_sum, sum_sub_distrib] at hsum_f
    -- Cancel internal `T × T` flow: `(∑ v ∈ T, ∑ x, f x v) - (∑ v ∈ T, ∑ c, f v c) ≤ ∑ x ∉ T, ∑ v ∈ T, f x v`!
    have hcut_f : (∑ v ∈ T, ∑ x, f x v) - (∑ v ∈ T, ∑ c, f v c) ≤
        ∑ x ∈ univ \ T, ∑ v ∈ T, if D x v then (1 : ℤ) else 0 := by
      have hsplit1 : (∑ v ∈ T, ∑ x, f x v) =
          (∑ v ∈ T, ∑ x ∈ T, f x v) + (∑ v ∈ T, ∑ x ∈ univ \ T, f x v) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ T)]
      have hsplit2 : (∑ v ∈ T, ∑ c, f v c) =
          (∑ v ∈ T, ∑ c ∈ T, f v c) + (∑ v ∈ T, ∑ c ∈ univ \ T, f v c) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ T)]
      have hcancel : (∑ v ∈ T, ∑ x ∈ T, f x v) = (∑ v ∈ T, ∑ c ∈ T, f v c) := sum_comm
      have hnn_out : 0 ≤ ∑ v ∈ T, ∑ c ∈ univ \ T, f v c :=
        sum_nonneg fun v _ => sum_nonneg fun c _ => by dsimp only [f]; split_ifs <;> norm_num
      have hle_cut : (∑ v ∈ T, ∑ x ∈ univ \ T, f x v) ≤
          ∑ x ∈ univ \ T, ∑ v ∈ T, if D x v then (1 : ℤ) else 0 := by
        rw [sum_comm]
        exact sum_le_sum fun x _ => sum_le_sum fun v _ => by
          dsimp only [f]
          split_ifs with h1 h2
          · exact le_refl 1
          · exact absurd h1.1 h2
          · exact zero_le_one
          · exact le_refl 0
      linarith
    -- Eulerian cut-balance on `T`: `e_D((V \ T) → T) = e_D(T → (V \ T))`!
    have heul_cut : (∑ x ∈ univ \ T, ∑ v ∈ T, if D x v then (1 : ℤ) else 0) =
        ∑ c ∈ univ \ T, ((inN D c ∩ T).card : ℤ) := by
      have hR : (∑ c ∈ univ \ T, ((inN D c ∩ T).card : ℤ)) =
          ∑ v ∈ T, ∑ c ∈ univ \ T, if D v c then (1 : ℤ) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext v; simp [mem_inter, mem_inN, and_comm]
      rw [hR]
      have htot : (∑ v ∈ T, ∑ x : V, if D x v then (1 : ℤ) else 0) =
          (∑ v ∈ T, ∑ c : V, if D v c then (1 : ℤ) else 0) := by
        refine sum_congr rfl fun v _ => ?_
        have h1 : (∑ x : V, if D x v then (1 : ℤ) else 0) = ((inN D v).card : ℤ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl
        have h2 : (∑ c : V, if D v c then (1 : ℤ) else 0) = ((outN D v).card : ℤ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl
        rw [h1, h2, hin v, hreg v]
      have hsp1 : (∑ v ∈ T, ∑ x : V, if D x v then (1 : ℤ) else 0) =
          (∑ v ∈ T, ∑ x ∈ T, if D x v then (1 : ℤ) else 0) +
          (∑ v ∈ T, ∑ x ∈ univ \ T, if D x v then (1 : ℤ) else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ T)]
      have hsp2 : (∑ v ∈ T, ∑ c : V, if D v c then (1 : ℤ) else 0) =
          (∑ v ∈ T, ∑ c ∈ T, if D v c then (1 : ℤ) else 0) +
          (∑ v ∈ T, ∑ c ∈ univ \ T, if D v c then (1 : ℤ) else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ T)]
      have hcn : (∑ v ∈ T, ∑ x ∈ T, if D x v then (1 : ℤ) else 0) =
          (∑ v ∈ T, ∑ c ∈ T, if D v c then (1 : ℤ) else 0) := sum_comm
      rw [sum_comm]
      linarith
    rw [sum_sub_distrib] at hsum_f ⊢
    linarith
  -- Step 2: Prove `HALL-BWD` for every arc subset `S` using `hallBwd_regular_master_col`!
  refine bwdTriOnly_of_hallBwd (fun _ => by positivity) fun S hSarc => ?_
  let Y : V → Finset V := fun c => (S.filter fun p => p.2 = c).image Prod.fst
  let T : Finset V := univ.filter fun c => (Y c).card = r
  let P : Finset V := univ.filter fun c => 1 ≤ (Y c).card ∧ (Y c).card ≤ r - 1
  let E : Finset V := univ.filter fun c => (Y c).card = 0
  -- Choose a source `yP c ∈ Y c` on every partial column `c ∈ P` (since `|Y c| ≤ r - 1` and `IsQFree (revAdj D) (r - 1)`!).
  have hyP_ex : ∀ c : V, ∃ y : V,
      1 ≤ (Y c).card → (Y c).card ≤ r - 1 → y ∈ Y c ∧ inN D y ∩ Y c = ∅ := by
    intro c
    by_cases h : 1 ≤ (Y c).card ∧ (Y c).card ≤ r - 1
    · obtain ⟨y, hy, h0⟩ :=
        exists_sink_of_isQFree_card_le (isQFree_rev hf) (Finset.card_pos.mp (by omega)) h.2
      have heq : outN (revAdj D) y = inN D y := by ext w; simp [mem_outN, mem_inN, revAdj]
      rw [heq] at h0
      exact ⟨y, fun _ _ => ⟨hy, h0⟩⟩
    · exact ⟨Classical.arbitrary V, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose yP hyP_spec using hyP_ex
  -- Choose `xE c ∈ inN D c ∩ T` minimizing `|inN D x ∩ (inN D c ∩ T)|` on `c ∈ E`!
  have hxE_ex : ∀ c : V, ∃ x : V,
      Y c = ∅ → (inN D c ∩ T).Nonempty →
      x ∈ inN D c ∩ T ∧ (inN D x ∩ (inN D c ∩ T)).card < (inN D c ∩ T).card := by
    intro c
    by_cases h : Y c = ∅ ∧ (inN D c ∩ T).Nonempty
    · let X : Finset V := inN D c ∩ T
      obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image X (fun u => (inN D u ∩ X).card) h.2
      -- Orientedness gives `2 * ∑ u ∈ X, |inN D u ∩ X| ≤ |X| * (|X| - 1)`, so `|inN D x ∩ X| < |X|`!
      have hori : 2 * (∑ u ∈ X, (inN D u ∩ X).card) ≤ X.card * (X.card - 1) := by
        have h1 : (∑ u ∈ X, (inN D u ∩ X).card) = ∑ u ∈ X, ∑ w ∈ X, if D w u then 1 else 0 := by
          refine sum_congr rfl fun u _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          congr 1; ext w; simp [mem_inter, mem_inN, and_comm]
        have h2 : (∑ u ∈ X, ∑ w ∈ X, if D w u then 1 else 0) =
            ∑ u ∈ X, ∑ w ∈ X, if D u w then 1 else 0 := sum_comm
        have hpair : ∑ u ∈ X, ∑ w ∈ X, ((if D w u then 1 else 0) + (if D u w then 1 else 0)) ≤
            ∑ u ∈ X, ∑ w ∈ X, if u = w then 0 else 1 := by
          refine sum_le_sum fun u _ => sum_le_sum fun w _ => ?_
          by_cases huw_eq : u = w
          · subst huw_eq
            have hirr : ¬ D u u := isQFree_irrefl (by omega) hf u
            simp [hirr]
          · simp only [huw_eq, ↓reduceIte]
            by_cases hwu : D w u
            · have hnuw : ¬ D u w := isQFree_asymm (by omega) hf hwu
              simp [hwu, hnuw]
            · split_ifs <;> omega
        have hdiag : (∑ u ∈ X, ∑ w ∈ X, if u = w then 0 else 1) = X.card * (X.card - 1) := by
          have hrow : ∀ u ∈ X, (∑ w ∈ X, if u = w then 0 else 1) = X.card - 1 := fun u hu => by
            rw [← add_sum_erase _ _ hu]
            simp only [↓reduceIte, zero_add]
            have h1 : ∑ w ∈ X.erase u, (if u = w then 0 else 1) = ∑ _w ∈ X.erase u, 1 :=
              sum_congr rfl fun w hw => by simp [Ne.symm (mem_erase.mp hw).1]
            rw [h1, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hu]
          rw [sum_congr rfl hrow, sum_const, smul_eq_mul]
        simp only [sum_add_distrib] at hpair
        omega
      have hmul : X.card * (inN D x ∩ X).card ≤ ∑ u ∈ X, (inN D u ∩ X).card := by
        calc
          X.card * (inN D x ∩ X).card = ∑ _u ∈ X, (inN D x ∩ X).card := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ u ∈ X, (inN D u ∩ X).card := sum_le_sum fun u hu => hmin u hu
      have hXpos : 0 < X.card := Finset.card_pos.mpr h.2
      have hlt_x : (inN D x ∩ X).card < X.card := by
        have h1 : (2 : ℤ) * ((X.card : ℤ) * ((inN D x ∩ X).card : ℤ)) ≤
            (X.card : ℤ) * ((X.card : ℤ) - 1) := by
          have h1a : 2 * (X.card * (inN D x ∩ X).card) ≤ X.card * (X.card - 1) := by omega
          have hsub : ((X.card - 1 : ℕ) : ℤ) = (X.card : ℤ) - 1 := by omega
          have h1z : (2 : ℤ) * ((X.card : ℤ) * ((inN D x ∩ X).card : ℤ)) ≤
              (X.card : ℤ) * ((X.card - 1 : ℕ) : ℤ) := by exact_mod_cast h1a
          rwa [hsub] at h1z
        have hXpZ : (0 : ℤ) < (X.card : ℤ) := by exact_mod_cast hXpos
        have hltZ : ((inN D x ∩ X).card : ℤ) < (X.card : ℤ) := by nlinarith
        exact_mod_cast hltZ
      exact ⟨x, fun _ _ => ⟨hx, hlt_x⟩⟩
    · exact ⟨Classical.arbitrary V, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose xE hxE_spec using hxE_ex
  have hmaster := hallBwd_regular_master_col (by omega) hf2 hin S hSarc
    yP (fun c h1 h2 => (hyP_spec c h1 h2).1)
    xE (fun c h1 h2 => (hxE_spec c h1 h2).1)
  dsimp only at hmaster
  -- Multiply `hmaster` by `r`, apply `hMF_rev T`, and bound `P` and `E` terms!
  have hP_ge : (∑ c ∈ P, ((inN D c ∩ T).card : ℤ)) ≤
      (r : ℤ) * ∑ c ∈ P, ((r : ℤ) - ((Y c).card : ℤ) - ((inN D (yP c) ∩ Y c).card : ℤ)) := by
    rw [mul_sum]
    refine sum_le_sum fun c hc => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.mp hc).2
    have h0 := (hyP_spec c h1 h2).2
    rw [h0, card_empty]
    have hle : (inN D c ∩ T).card ≤ r := by rw [← hin c]; exact card_le_card inter_subset_left
    have hge1 : (1 : ℤ) ≤ (r : ℤ) - ((Y c).card : ℤ) - (0 : ℕ) := by omega
    have hleZ : ((inN D c ∩ T).card : ℤ) ≤ (r : ℤ) := by exact_mod_cast hle
    nlinarith
  have hE_ge : (∑ c ∈ E, ((inN D c ∩ T).card : ℤ)) ≤
      (r : ℤ) * ∑ c ∈ E, if (inN D c ∩ T).Nonempty then
        (((inN D c ∩ T).card : ℤ) - ((inN D (xE c) ∩ (inN D c ∩ T)).card : ℤ)) else 0 := by
    rw [mul_sum]
    refine sum_le_sum fun c hc => ?_
    have hYemp : Y c = ∅ := Finset.card_eq_zero.mp (mem_filter.mp hc).2
    split_ifs with hne
    · have hlt := (hxE_spec c hYemp hne).2
      have hle : (inN D c ∩ T).card ≤ r := by rw [← hin c]; exact card_le_card inter_subset_left
      have hge1 : (1 : ℤ) ≤ ((inN D c ∩ T).card : ℤ) - ((inN D (xE c) ∩ (inN D c ∩ T)).card : ℤ) := by omega
      have hleZ : ((inN D c ∩ T).card : ℤ) ≤ (r : ℤ) := by exact_mod_cast hle
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; simp
  have hPE_eq : univ \ T = P ∪ E := by
    ext c
    simp only [mem_sdiff, mem_univ, true_and, mem_union, T, P, E, mem_filter]
    have hYsub : Y c ⊆ inN D c := fun u hu => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      obtain ⟨hpS, hp2⟩ := mem_filter.mp hp
      exact mem_inN.mpr (hp2 ▸ hSarc p hpS)
    have hle : (Y c).card ≤ r := by rw [← hin c]; exact card_le_card hYsub
    omega
  have hdPE : Disjoint P E := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    have a1 := (mem_filter.mp h1).2
    have a2 := (mem_filter.mp h2).2
    omega
  have hMF := hMF_rev T
  rw [hPE_eq, sum_union hdPE] at hMF
  have hsum_neg : (r : ℤ) * (∑ c ∈ T, (((secondOutN (revAdj D) c).card : ℤ) - (r : ℤ))) =
      -((r : ℤ) * (∑ c ∈ T, ((r : ℤ) - ((secondOutN (revAdj D) c).card : ℤ)))) := by
    rw [← mul_neg, ← sum_neg_distrib]
    congr 1; refine sum_congr rfl fun c _ => by ring
  have hmaster_r := mul_le_mul_of_nonneg_left hmaster (show (0 : ℤ) ≤ (r : ℤ) by omega)
  have hint_nonneg : (0 : ℤ) ≤
      ((∑ c, (((Y c ∪ (Y c).biUnion (inN D)) ∩ inN D c).card) : ℕ) : ℤ) +
      ((univ.filter fun q : V × V => q.2 ∈ secondOutN D q.1 ∧
        ((∃ v, (q.1, v) ∈ S ∧ D v q.2) ∨ (∃ u, D q.1 u ∧ (u, q.2) ∈ S))).card : ℤ) -
      2 * (S.card : ℤ) := by
    nlinarith
  -- Multiply integer inequality by `1 / |V|` to obtain `HALL-BWD`!
  have hreal : (2 * (S.card : ℝ)) ≤
      (∑ c, ((((Y c ∪ (Y c).biUnion (inN D)) ∩ inN D c).card) : ℝ)) +
      ((univ.filter fun q : V × V => q.2 ∈ secondOutN D q.1 ∧
        ((∃ v, (q.1, v) ∈ S ∧ D v q.2) ∨ (∃ u, D q.1 u ∧ (u, q.2) ∈ S))).card : ℝ) := by
    have hz : (2 * (S.card : ℤ)) ≤
        ((∑ c, (((Y c ∪ (Y c).biUnion (inN D)) ∩ inN D c).card) : ℕ) : ℤ) +
        ((univ.filter fun q : V × V => q.2 ∈ secondOutN D q.1 ∧
          ((∃ v, (q.1, v) ∈ S ∧ D v q.2) ∨ (∃ u, D q.1 u ∧ (u, q.2) ∈ S))).card : ℤ) := by omega
    have hr' : (2 * (S.card : ℝ)) ≤
        (((∑ c, (((Y c ∪ (Y c).biUnion (inN D)) ∩ inN D c).card) : ℕ) : ℝ)) +
        ((univ.filter fun q : V × V => q.2 ∈ secondOutN D q.1 ∧
          ((∃ v, (q.1, v) ∈ S ∧ D v q.2) ∨ (∃ u, D q.1 u ∧ (u, q.2) ∈ S))).card : ℝ) := by
      exact_mod_cast hz
    simpa [Nat.cast_sum] using hr'
  have hmul := mul_le_mul_of_nonneg_right hreal (show 0 ≤ (1 : ℝ) / (Fintype.card V : ℝ) by positivity)
  have hL : 2 * (∑ _p ∈ S, (1 : ℝ) / (Fintype.card V : ℝ)) =
      (2 * (S.card : ℝ)) * ((1 : ℝ) / (Fintype.card V : ℝ)) := by
    rw [sum_const, nsmul_eq_mul]; ring
  have hR : (∑ c, ((((Y c ∪ (Y c).biUnion (inN D)) ∩ inN D c).card) : ℝ) *
        ((1 : ℝ) / (Fintype.card V : ℝ))) +
      (∑ _q ∈ univ.filter (fun q : V × V => q.2 ∈ secondOutN D q.1 ∧
        ((∃ v, (q.1, v) ∈ S ∧ D v q.2) ∨ (∃ u, D q.1 u ∧ (u, q.2) ∈ S))),
        (1 : ℝ) / (Fintype.card V : ℝ)) =
      ((∑ c, ((((Y c ∪ (Y c).biUnion (inN D)) ∩ inN D c).card) : ℝ)) +
      ((univ.filter fun q : V × V => q.2 ∈ secondOutN D q.1 ∧
        ((∃ v, (q.1, v) ∈ S ∧ D v q.2) ∨ (∃ u, D q.1 u ∧ (u, q.2) ∈ S))).card : ℝ)) *
        ((1 : ℝ) / (Fintype.card V : ℝ)) := by
    rw [← sum_mul, sum_const, nsmul_eq_mul, add_mul]
  dsimp only
  linarith

/-- **Universal Stationary Bridge `EulerianQ` → `TargetC` (NO regularity required!):**
On ANY finite `r`-out-regular (`r ≥ 1`) digraph with stationary distribution `α`,
`EulerianQ D` (`∃ y > 0, A y ≤ diag(|N₂⁺|) y`) implies `r ≤ ∑ v, α v * |N₂⁺(v)|`,
and adding Theorem J immediately yields `TargetC D r α` (→ full literal `CH(3)`!). -/
theorem targetC_of_eulerianQ {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 0 < r)
    {α : V → ℝ} (hreg : IsOutRegular D r) (hst : IsStationary D r α) (hQ : EulerianQ D) :
    TargetC D r α := by
  obtain ⟨y, hypos, hQy⟩ := hQ
  have hJ := theoremJ_stationary_inDeg hr hreg hst
  have hpt : ∀ u : V,
      α u * (∑ v ∈ outN D u, (Real.log (y v) - Real.log (y u))) ≤
      α u * (((secondOutN D u).card : ℝ) - (r : ℝ)) := by
    intro u
    have h1 : (∑ v ∈ outN D u, (Real.log (y v) - Real.log (y u))) ≤
        ((secondOutN D u).card : ℝ) - (r : ℝ) := by
      have hlog_step : ∀ v ∈ outN D u, Real.log (y v) - Real.log (y u) ≤ y v / y u - 1 := by
        intro v _
        have h := Real.log_le_sub_one_of_pos (div_pos (hypos v) (hypos u))
        rwa [Real.log_div (hypos v).ne' (hypos u).ne'] at h
      calc
        ∑ v ∈ outN D u, (Real.log (y v) - Real.log (y u))
            ≤ ∑ v ∈ outN D u, (y v / y u - 1) := sum_le_sum hlog_step
        _ = (∑ v ∈ outN D u, y v) / y u - (r : ℝ) := by
              rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one, hreg u]
        _ ≤ (((secondOutN D u).card : ℝ) * y u) / y u - (r : ℝ) := by
              have hdiv := div_le_div_of_nonneg_right (hQy u) (hypos u).le
              linarith
        _ = ((secondOutN D u).card : ℝ) - (r : ℝ) := by
              rw [mul_div_cancel_right₀ _ (hypos u).ne']
    exact mul_le_mul_of_nonneg_left h1 (hst.1 u)
  have hsum := sum_le_sum fun u (_ : u ∈ univ) => hpt u
  -- Stationary telescoping: `∑ u, α u * ∑ v ∈ outN D u, (log y_v - log y_u) = 0`!
  have htel : (∑ u, α u * ∑ v ∈ outN D u, (Real.log (y v) - Real.log (y u))) = 0 := by
    have hexp : ∀ u, α u * ∑ v ∈ outN D u, (Real.log (y v) - Real.log (y u)) =
        (∑ v ∈ outN D u, α u * Real.log (y v)) - (r : ℝ) * α u * Real.log (y u) := by
      intro u
      rw [sum_sub_distrib, mul_sub, mul_sum, sum_const, nsmul_eq_mul, hreg u]
      ring
    simp_rw [hexp, sum_sub_distrib]
    have hswap : (∑ u, ∑ v ∈ outN D u, α u * Real.log (y v)) =
        ∑ v, (r : ℝ) * α v * Real.log (y v) := by
      simp only [outN, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, ← sum_mul]
      change (∑ u ∈ inN D v, α u) * Real.log (y v) = _
      rw [hst.2.2 v]
    rw [hswap, sub_self]
  rw [htel] at hsum
  have hN2 : (r : ℝ) ≤ ∑ u, α u * ((secondOutN D u).card : ℝ) := by
    have hsplit : (∑ u, α u * (((secondOutN D u).card : ℝ) - (r : ℝ))) =
        (∑ u, α u * ((secondOutN D u).card : ℝ)) - (r : ℝ) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hst.2.1, one_mul]
    linarith
  have hcomb : (∑ v, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ))) =
      (∑ v, α v * ((inN D v).card : ℝ)) + (∑ v, α v * ((secondOutN D v).card : ℝ)) := by
    simp only [mul_add, sum_add_distrib]
  unfold TargetC
  linarith

/-- **Standalone 10-Line Proof of Full Literal `CH(3)` for ALL `r ≤ 4` (ZERO case splits,
ZERO regularity assumption!):**
For `r ≤ 3`, applies `literal_CH3_of_r_le_three`; for `r = 4`, `IsQFree D 3 = IsQFree D (4 - 1)`
so `eulerianQ_of_regular_girth_ge` (which needs NO in-regularity!) proves `EulerianQ D`
and `targetC_of_eulerianQ` closes `TargetC` → literal `CH(3)`. -/
theorem literal_CH3_of_r_le_four {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hr4 : r ≤ 4)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (hsize : n ≤ 3 * r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases hr3 : r ≤ 3
  · exact literal_CH3_of_r_le_three hn hr hr3 hloop hdeg hsize
  have hr_eq : r = 4 := by omega
  subst hr_eq
  by_cases h2 : n ≤ 2 * 4
  · exact ch_q_le_two hn hr hloop hdeg h2
  have hq : 3 ≤ CH.ceilDiv n 4 := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have : NeZero n := ⟨hn.ne'⟩
  by_contra hbad
  have hfree : IsQFree (chAdj G n) 3 :=
    fun k hk h => ch_noCycle_to_isQFree hloop hbad k hk (h.trans hq)
  obtain ⟨D', _, hfree', hreg'⟩ :=
    exists_outReg_sub_q3 (chAdj G n) hfree (ch_minOutdeg_to_finset_card hdeg)
  obtain ⟨α, hst⟩ := exists_stationary_of_outReg hreg'
  have hQ : EulerianQ D' := eulerianQ_of_regular_girth_ge (by omega : 3 ≤ 4) hfree' hreg'
  have hTC : TargetC D' 4 α := targetC_of_eulerianQ hr hreg' hst hQ
  have hgt := order_gt_three_mul_of_targetC hfree' hreg' hst.1 hst.2.1 hTC
  rw [Fintype.card_fin] at hgt
  omega

end GirthRBarrierBreak

/-! ## Section 5.9: All-`r` Girth `≥ r - 1` (`r ≥ 4`) Cycle Discharging (`thm:girth-r-minus-1`):
    `MF-(1/(r - 1))`, `MF-1`, and Sullivan Conjecture 6.15 for ALL `4`-Regular Oriented
    and ALL `5`-Regular `3`-Free Digraphs! -/

section GirthRMinusOne

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma mod_eq_sub_of_le_lt {a m : ℕ} (hge : m ≤ a) (hlt : a < 2 * m) :
    a % m = a - m := by
  have h1 : (a - m + m) % m = (a - m) % m := Nat.add_mod_right (a - m) m
  have h2 : a - m + m = a := by omega
  rw [h2] at h1
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private lemma add_mod_eq_ite {a m : ℕ} (hlt : a < 2 * m) :
    a % m = if a < m then a else a - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · exact mod_eq_sub_of_le_lt (by omega) hlt

private lemma mod_add_mod_left (a b m : ℕ) : (a % m + b) % m = (a + b) % m := by
  conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma add_const_mod_inj {a b c m : ℕ} (ha : a < m) (hb : b < m) (hc : c ≤ m)
    (h : (a + c) % m = (b + c) % m) : a = b := by
  rw [add_mod_eq_ite (by omega), add_mod_eq_ite (by omega)] at h
  split_ifs at h <;> omega

private lemma add_mod_ne_add_mod {i a b m : ℕ} (hi : i < m) (ha : a < m) (hb : b < m)
    (hne : a ≠ b) : (i + a) % m ≠ (i + b) % m := by
  intro h
  rw [add_mod_eq_ite (by omega), add_mod_eq_ite (by omega)] at h
  split_ifs at h <;> omega

private lemma mod_sub_eq_iff {i j c m : ℕ} (hi : i < m) (hj : j < m) (hc1 : 1 ≤ c) (hc2 : c < m) :
    (i + m - j) % m = m - c ↔ j = (i + c) % m := by
  rw [add_mod_eq_ite (by omega), add_mod_eq_ite (by omega)]
  split_ifs <;> omega

/-- Helper: in any finite digraph with `IsQFree D q`, any nonempty finset `S` in which every
vertex has at least one out-neighbor in `S` contains a simple directed cycle `seq : Fin L → V`
of minimum length `q + 1 ≤ L ≤ S.card` (all vertices distinct, no chords shorter than `L`). -/
lemma exists_min_cycle_in_noSink {D : V → V → Prop} [DecidableRel D] {q : ℕ}
    (hf : IsQFree D q) {S : Finset V} (hne : S.Nonempty)
    (hnosink : ∀ x ∈ S, (outN D x ∩ S).Nonempty) :
    ∃ (L : ℕ) (cyc : Fin L → V),
      q + 1 ≤ L ∧ L ≤ S.card ∧
      Function.Injective cyc ∧
      (∀ i : Fin L, cyc i ∈ S) ∧
      (∀ i : Fin L, D (cyc i) (cyc ⟨(i.1 + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩)) ∧
      (∀ (i j : Fin L), D (cyc i) (cyc j) →
        L ≤ 1 + ((i.1 + L - j.1) % L) ∨ j.1 = (i.1 + 1) % L) := by
  -- Define predicate: there exists a closed walk of length `L ≥ 1` staying inside `S`.
  let hasS : ℕ → Prop := fun L => 1 ≤ L ∧ ∃ f : ℕ → V,
    (∀ k, f k ∈ S) ∧ (∀ k, D (f k) (f (k + 1))) ∧ f L = f 0
  have hex : ∃ L, hasS L := by
    have hnext : ∀ x : {v // v ∈ S}, ∃ y : {v // v ∈ S}, D x.1 y.1 := by
      intro x; obtain ⟨y, hy⟩ := hnosink x.1 x.2
      exact ⟨⟨y, (mem_inter.mp hy).2⟩, mem_outN.mp (mem_inter.mp hy).1⟩
    choose step hstep using hnext
    obtain ⟨v₀, hv₀⟩ := hne
    let seq : ℕ → {v // v ∈ S} := fun k => step^[k] ⟨v₀, hv₀⟩
    have hlt : Fintype.card {v // v ∈ S} < Fintype.card (Fin (S.card + 1)) := by simp
    obtain ⟨a, b, hne_ab, heq_ab⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (S.card + 1) => seq i.1) hlt
    have hmk : ∀ i j : ℕ, i < j → seq i = seq j → ∃ L, hasS L := by
      intro i j hij heq
      refine ⟨j - i, by omega, fun k => (seq (i + k)).1, fun k => (seq (i + k)).2, fun k => ?_, ?_⟩
      · dsimp only [seq]
        have h1 : i + (k + 1) = (i + k) + 1 := by omega
        rw [h1, Function.iterate_succ_apply']
        exact hstep _
      · dsimp only
        have h1 : i + (j - i) = j := by omega
        rw [h1, ← heq, add_zero]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with h1 | h2
    · exact hmk a.1 b.1 h1 heq_ab
    · exact hmk b.1 a.1 h2 heq_ab.symm
  let L : ℕ := Nat.find hex
  have hL : hasS L := Nat.find_spec hex
  have hLmin : ∀ L', L' < L → ¬ hasS L' := fun L' hlt => Nat.find_min hex hlt
  obtain ⟨hL1, f, hfS, hfD, hfper⟩ := hL
  -- Helper: any walk `f i → ... → f (i + d)` gives `hasWalk D d (f i) (f (i + d))`.
  have hfwalk : ∀ i d, hasWalk D d (f i) (f (i + d)) := by
    intro i d
    induction d generalizing i with
    | zero => simp [hasWalk]
    | succ d ih =>
        have h1 : (i + 1) + d = i + (d + 1) := by omega
        exact ⟨f (i + 1), hfD i, h1 ▸ ih (i + 1)⟩
  have hLq : q + 1 ≤ L := by
    by_contra hlt
    have hw := hfwalk 0 L
    rw [zero_add, hfper] at hw
    exact hf L hL1 (by omega) (f 0) hw
  -- Periodic version `g k := f (k % L)` satisfies `g k ∈ S`, `D (g k) (g (k + 1))`, and `g (k + L) = g k`.
  let g : ℕ → V := fun k => f (k % L)
  have hgS : ∀ k, g k ∈ S := fun k => hfS (k % L)
  have hgD : ∀ k, D (g k) (g (k + 1)) := by
    intro k
    dsimp only [g]
    have hm : k % L < L := Nat.mod_lt k (by omega)
    by_cases hlast : k % L + 1 = L
    · have hmod : (k + 1) % L = 0 := by
        rw [← mod_add_mod_left k 1 L, hlast, Nat.mod_self]
      rw [hmod, ← hfper]
      have hstep := hfD (k % L)
      rwa [hlast] at hstep
    · have hmod : (k + 1) % L = k % L + 1 := by
        rw [← mod_add_mod_left k 1 L, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      exact hfD (k % L)
  have hg_per : ∀ k, g (k + L) = g k := fun k => by dsimp only [g]; rw [Nat.add_mod_right]
  -- Injectivity on `Fin L` (by minimality of `L`!).
  let cyc : Fin L → V := fun i => g i.1
  have hinj : Function.Injective cyc := by
    intro i j heq
    by_contra hne
    have hcase : ∀ a b : Fin L, a.1 < b.1 → g a.1 = g b.1 → False := by
      intro a b hab heq'
      refine hLmin (b.1 - a.1) (by omega) ⟨by omega, fun k => g (a.1 + k), fun k => hgS _,
        fun k => ?_, ?_⟩
      · dsimp only
        have h1 : a.1 + (k + 1) = (a.1 + k) + 1 := by omega
        rw [h1]; exact hgD _
      · dsimp only
        have h1 : a.1 + (b.1 - a.1) = b.1 := by omega
        rw [h1, add_zero, heq']
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
    · exact hcase i j h1 heq
    · exact hcase j i h2 heq.symm
  have hLcard : L ≤ S.card := by
    have hsub : (univ.image cyc) ⊆ S := by
      intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hgS i.1
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hcard
    exact hcard
  refine ⟨L, cyc, hLq, hLcard, hinj, fun i => hgS i.1, fun i => ?_, fun i j hij => ?_⟩
  · dsimp only [cyc]
    have h1 : g ((i.1 + 1) % L) = g (i.1 + 1) := by dsimp only [g]; rw [Nat.mod_mod]
    rw [h1]; exact hgD i.1
  · -- Any chord `D (cyc i) (cyc j)` with `j ≠ (i + 1) % L` creates a closed walk of length `1 + d`,
    -- so minimality of `L` forces `L ≤ 1 + d`!
    by_cases hnext : j.1 = (i.1 + 1) % L
    · exact Or.inr hnext
    · left
      by_contra hlt
      let d : ℕ := (i.1 + L - j.1) % L
      have hd_lt : d + 1 < L := by omega
      -- Build periodic walk `h k`: step 0 is `cyc i`, step 1 is `cyc j`, steps `1 + t` follow `g (j + t)` up to `g (j + d) = cyc i`!
      have hj_end : g (j.1 + d) = g i.1 := by
        dsimp only [g, d]
        have hmod : (j.1 + (i.1 + L - j.1) % L) % L = i.1 % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hadd : j.1 + (i.1 + L - j.1) = i.1 + L := by omega
          rw [hadd, Nat.add_mod_right]
        rw [hmod]
      -- Construct closed walk of length `d + 1` inside `S`:
      let w : ℕ → V := fun k =>
        if k % (d + 1) = 0 then g i.1 else g (j.1 + (k % (d + 1) - 1))
      refine hLmin (d + 1) hd_lt ⟨by omega, w, ?_, ?_, ?_⟩
      · intro k; dsimp only [w]; split_ifs <;> exact hgS _
      · intro k
        dsimp only [w]
        set r0 := k % (d + 1) with hr0
        have hr0_lt : r0 < d + 1 := Nat.mod_lt k (by omega)
        by_cases h0 : r0 = 0
        · by_cases hd0 : d = 0
          · -- `d = 0` means `i = j`, so `D (cyc i) (cyc i)` is a 1-cycle!
            have hmod1 : (k + 1) % (d + 1) = 0 := by rw [hd0]; exact Nat.mod_one _
            simp only [h0, hmod1, ↓reduceIte]
            have hji : g j.1 = g i.1 := by rw [← hj_end, hd0, add_zero]
            have hij' : D (g i.1) (g j.1) := hij
            rwa [hji] at hij'
          · have hmod1 : (k + 1) % (d + 1) = 1 := by
              rw [← mod_add_mod_left k 1 (d + 1), ← hr0, h0, zero_add, Nat.mod_eq_of_lt (by omega)]
            simp only [h0, hmod1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, Nat.sub_self, add_zero]
            exact hij
        · by_cases hlast : r0 = d
          · have hmod1 : (k + 1) % (d + 1) = 0 := by
              rw [← mod_add_mod_left k 1 (d + 1), ← hr0, hlast, Nat.mod_self]
            simp only [h0, hmod1, ↓reduceIte]
            have h1 : j.1 + (r0 - 1) + 1 = j.1 + d := by omega
            rw [← hj_end, ← h1]
            exact hgD _
          · have hmod1 : (k + 1) % (d + 1) = r0 + 1 := by
              rw [← mod_add_mod_left k 1 (d + 1), ← hr0, Nat.mod_eq_of_lt (by omega)]
            simp only [h0, hmod1, show r0 + 1 ≠ 0 by omega, ↓reduceIte]
            have h1 : j.1 + (r0 - 1) + 1 = j.1 + (r0 + 1 - 1) := by omega
            rw [← h1]
            exact hgD _
      · dsimp only [w]
        simp only [Nat.mod_self, Nat.zero_mod, ↓reduceIte]

/-- **Universal Girth `≥ r - 1` Out-Neighborhood Minimum Degree Bound (`r ≥ 4`):**
In ANY finite (possibly non-regular!) `r`-out-regular digraph `D` (`r ≥ 4`) with `IsQFree D (r - 2)`,
every vertex `u` has an out-neighbor `x ∈ outN D u` with `|outN D x ∩ outN D u| ≤ 1`. -/
lemma girth_r_minus_1_exists_deg_le_one {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 4 ≤ r)
    (hf : IsQFree D (r - 2)) (hreg : IsOutRegular D r) (u : V) :
    ∃ x ∈ outN D u, (outN D x ∩ outN D u).card ≤ 1 := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  by_contra hno
  push Not at hno
  have hdeg2 : ∀ x ∈ outN D u, 2 ≤ (outN D x ∩ outN D u).card := fun x hx => by
    have := hno x hx; omega
  have hSne : (outN D u).Nonempty := Finset.card_pos.mp (by rw [hreg u]; omega)
  have hnosink : ∀ x ∈ outN D u, (outN D x ∩ outN D u).Nonempty := fun x hx =>
    Finset.card_pos.mp (by have := hdeg2 x hx; omega)
  obtain ⟨L, cyc, hLge, hLle, hinj, hcycS, hcycD, hchord⟩ :=
    exists_min_cycle_in_noSink hf hSne hnosink
  rw [hreg u] at hLle
  let C : Finset V := univ.image cyc
  have hCsub : C ⊆ outN D u := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hcycS i
  have hCcard : C.card = L := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  by_cases hL_small : L = r - 1
  · -- Case `L = r - 1`: `C` is chordless, so every `x ∈ C` points to the unique `w₀ ∈ outN D u \ C`,
    -- forcing `outN D w₀ ∩ outN D u = ∅`, contradiction!
    have hdiff_card : (outN D u \ C).card = 1 := by
      rw [card_sdiff_of_subset hCsub, hreg u, hCcard]; omega
    obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hw₀_mem : w₀ ∈ outN D u \ C := hw₀_eq.symm ▸ mem_singleton_self w₀
    have hw₀S : w₀ ∈ outN D u := (mem_sdiff.mp hw₀_mem).1
    have hC_to_w0 : ∀ i : Fin L, D (cyc i) w₀ := by
      intro i
      -- `cyc i` has at most 1 out-neighbor in `C` (namely `cyc (i + 1)`); since `|outN (cyc i) ∩ outN u| ≥ 2`,
      -- it must hit `outN u \ C = {w₀}`!
      let next_i : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
      have hsubC : outN D (cyc i) ∩ C ⊆ {cyc next_i} := by
        intro y hy
        obtain ⟨hyO, hyC⟩ := mem_inter.mp hy
        obtain ⟨j, _, rfl⟩ := mem_image.mp hyC
        rw [mem_singleton]
        rcases hchord i j (mem_outN.mp hyO) with hge | hnext
        · -- `L ≤ 1 + ((i + L - j) % L)` and `L = r - 1` → `(i + L - j) % L = L - 1` → `j = (i + 1) % L`!
          have hmod_lt : (i.1 + L - j.1) % L < L := Nat.mod_lt _ (by omega)
          have hmod_eq : (i.1 + L - j.1) % L = L - 1 := by omega
          have hj_eq : j = next_i :=
            Fin.ext ((mod_sub_eq_iff i.2 j.2 (by omega) (by omega)).mp hmod_eq)
          rw [hj_eq]
        · exact congrArg cyc (Fin.ext hnext)
      have hcardC : (outN D (cyc i) ∩ C).card ≤ 1 := (card_le_card hsubC).trans (by simp)
      have hsd : ((outN D (cyc i) ∩ outN D u) \ C).Nonempty := by
        have h1 := card_sdiff_add_card_inter (outN D (cyc i) ∩ outN D u) C
        have h2 : (outN D (cyc i) ∩ outN D u) ∩ C = outN D (cyc i) ∩ C := by
          ext y; simp only [mem_inter]; constructor
          · exact fun h => ⟨h.1.1, h.2⟩
          · exact fun h => ⟨⟨h.1, hCsub h.2⟩, h.2⟩
        rw [h2] at h1
        have h3 := hdeg2 (cyc i) (hcycS i)
        exact Finset.card_pos.mp (by omega)
      obtain ⟨z, hz⟩ := hsd
      have hz_diff : z ∈ outN D u \ C :=
        mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).2, (mem_sdiff.mp hz).2⟩
      rw [hw₀_eq, mem_singleton] at hz_diff
      subst hz_diff
      exact mem_outN.mp (mem_inter.mp (mem_sdiff.mp hz).1).1
    have hw0_deg := hdeg2 w₀ hw₀S
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (outN D w₀ ∩ outN D u).card)
    obtain ⟨hwz, hzu⟩ := mem_inter.mp hz
    by_cases hzC : z ∈ C
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hzC
      exact isQFree_asymm (le_refl 2) hf2 (hC_to_w0 i) (mem_outN.mp hwz)
    · have hz_diff : z ∈ outN D u \ C := mem_sdiff.mpr ⟨hzu, hzC⟩
      rw [hw₀_eq, mem_singleton] at hz_diff
      rw [hz_diff] at hwz
      exact isQFree_irrefl (by omega) hf2 w₀ (mem_outN.mp hwz)
  · -- Case `L = r`: `C = outN D u`! Every chord must be a `+2` chord, so `v₀ → v₂ → v₄ → ... → v₀`
    -- gives a closed walk of length `r - 2`, contradicting `IsQFree D (r - 2)`!
    have hLr : L = r := by omega
    have hCeq : C = outN D u := Finset.eq_of_subset_of_card_le hCsub (by rw [hCcard, hreg u]; omega)
    -- Every `i : Fin L` has out-arc to `(i + 2) % L`!
    have hplus2 : ∀ i : Fin L, D (cyc i) (cyc ⟨(i.1 + 2) % L, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      let next_i : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
      have hcard_er : ((outN D (cyc i) ∩ C).erase (cyc next_i)).Nonempty := by
        have h1 : (outN D (cyc i) ∩ C).card ≥ 2 := by rw [hCeq]; exact hdeg2 (cyc i) (hcycS i)
        have h2 : ((outN D (cyc i) ∩ C).erase (cyc next_i)).card ≥ (outN D (cyc i) ∩ C).card - 1 := by
          by_cases hm : cyc next_i ∈ outN D (cyc i) ∩ C
          · rw [card_erase_of_mem hm]
          · rw [erase_eq_of_notMem hm]; omega
        exact Finset.card_pos.mp (by omega)
      obtain ⟨y, hy⟩ := hcard_er
      have hyne : y ≠ cyc next_i := (mem_erase.mp hy).1
      obtain ⟨hyO, hyC⟩ := mem_inter.mp (mem_erase.mp hy).2
      obtain ⟨j, _, rfl⟩ := mem_image.mp hyC
      have hjne_next : j.1 ≠ (i.1 + 1) % L := fun h => hyne (congrArg cyc (Fin.ext h))
      have hjne_i : j.1 ≠ i.1 := fun h => by
        have hji : j = i := Fin.ext h
        subst hji
        exact isQFree_irrefl (by omega) hf2 (cyc j) (mem_outN.mp hyO)
      have hd_ge : r - 1 ≤ 1 + ((i.1 + L - j.1) % L) := by
        by_contra hshort
        let d : ℕ := (i.1 + L - j.1) % L
        have hd_walk : ∀ (a t : ℕ), hasWalk D t (cyc ⟨a % L, Nat.mod_lt _ (by omega)⟩)
            (cyc ⟨(a + t) % L, Nat.mod_lt _ (by omega)⟩) := by
          intro a t
          induction t generalizing a with
          | zero => simp [hasWalk]
          | succ t ih =>
              refine ⟨cyc ⟨(a + 1) % L, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
              · have hstep := hcycD ⟨a % L, Nat.mod_lt _ (by omega)⟩
                have hmod : (a % L + 1) % L = (a + 1) % L := mod_add_mod_left a 1 L
                simpa [hmod] using hstep
              · have h1 := ih (a + 1)
                have h2 : a + 1 + t = a + (t + 1) := by omega
                simpa [h2] using h1
        have hw := hd_walk j.1 d
        have hjmod : j.1 % L = j.1 := Nat.mod_eq_of_lt j.2
        have hend : (j.1 + d) % L = i.1 := by
          dsimp only [d]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hadd : j.1 + (i.1 + L - j.1) = i.1 + L := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        have hw' : hasWalk D d (cyc j) (cyc i) := by
          have hA : (⟨j.1 % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j := Fin.ext hjmod
          have hB : (⟨(j.1 + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := Fin.ext hend
          rwa [hA, hB] at hw
        exact hf (d + 1) (by omega) (by omega) (cyc i) ⟨cyc j, mem_outN.mp hyO, hw'⟩
      have hd_ne : (i.1 + L - j.1) % L ≠ L - 1 := fun heq =>
        hjne_next ((mod_sub_eq_iff i.2 j.2 (by omega) (by omega)).mp heq)
      have hd_eq : (i.1 + L - j.1) % L = L - 2 := by
        have hlt_mod : (i.1 + L - j.1) % L < L := Nat.mod_lt _ (by omega)
        omega
      have hj_eq : j = ⟨(i.1 + 2) % L, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext ((mod_sub_eq_iff i.2 j.2 (by omega) (by omega)).mp hd_eq)
      exact hj_eq ▸ mem_outN.mp hyO
    -- Now combine `v₀ → v₂ → v₄ → v₅ → ... → v₀` into a closed walk of length `r - 2`!
    let v0 : Fin L := ⟨0, by omega⟩
    let v2 : Fin L := ⟨2 % L, Nat.mod_lt _ (by omega)⟩
    let v4 : Fin L := ⟨4 % L, Nat.mod_lt _ (by omega)⟩
    have h02 : D (cyc v0) (cyc v2) := hplus2 v0
    have h24 : D (cyc v2) (cyc v4) := by
      have hp := hplus2 v2
      have hmod : (2 % L + 2) % L = 4 % L := mod_add_mod_left 2 2 L
      simpa [v2, v4, hmod] using hp
    have h40 : hasWalk D (r - 4) (cyc v4) (cyc v0) := by
      have hd_walk : ∀ (a t : ℕ), hasWalk D t (cyc ⟨a % L, Nat.mod_lt _ (by omega)⟩)
          (cyc ⟨(a + t) % L, Nat.mod_lt _ (by omega)⟩) := by
        intro a t
        induction t generalizing a with
        | zero => simp [hasWalk]
        | succ t ih =>
            refine ⟨cyc ⟨(a + 1) % L, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
            · have hstep := hcycD ⟨a % L, Nat.mod_lt _ (by omega)⟩
              have hmod : (a % L + 1) % L = (a + 1) % L := mod_add_mod_left a 1 L
              simpa [hmod] using hstep
            · have h1 := ih (a + 1)
              have h2 : a + 1 + t = a + (t + 1) := by omega
              simpa [h2] using h1
      have hw := hd_walk 4 (r - 4)
      have hend : (4 + (r - 4)) % L = 0 := by
        have h1 : 4 + (r - 4) = L := by omega
        rw [h1, Nat.mod_self]
      have hB : (⟨(4 + (r - 4)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = v0 := Fin.ext hend
      rwa [hB] at hw
    have hclosed : hasWalk D (r - 2) (cyc v0) (cyc v0) := by
      have h1 : r - 2 = (r - 4) + 2 := by omega
      rw [h1]
      exact ⟨cyc v2, h02, cyc v4, h24, h40⟩
    exact hf (r - 2) (by omega) (le_refl _) (cyc v0) hclosed

/-- **Universal Girth `≥ r - 1` Minimum Second Neighborhood Bound (`thm:girth-r-minus-1`(i),
NO in-regularity required!):**
For EVERY `r ≥ 4` and EVERY finite (possibly non-regular!) `r`-out-regular digraph `D`
with `IsQFree D (r - 2)` (in particular EVERY `4`-out-regular oriented and EVERY
`5`-out-regular `3`-free digraph!), EVERY vertex `u` satisfies `r - 1 ≤ |N₂⁺(u)|`. -/
theorem girth_r_minus_1_min_secondOutN {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 4 ≤ r)
    (hf : IsQFree D (r - 2)) (hreg : IsOutRegular D r) (u : V) :
    r - 1 ≤ (secondOutN D u).card := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  obtain ⟨x, hx, hle1⟩ := girth_r_minus_1_exists_deg_le_one hr hf hreg u
  have hpt := pointwise_subset_secondOutN hf2 hreg univ u (by simpa [inter_univ] using hx)
  simp only [inter_univ, hreg u] at hpt
  omega

/-- **All-`r` Girth `≥ r - 1` (`r ≥ 5`) Cycle Surplus + Acyclic Out-Neighborhood (`thm:girth-r-minus-1`(ii)):**
On any `r`-regular (`r ≥ 5`) digraph of directed girth at least `r - 1`, every vertex `u`
with `|N₂⁺(u)| = r - 1` has a cycle `C ⊆ outN D u` of size `≥ r - 1` such that EVERY
`x ∈ C` has `|N₂⁺(x)| ≥ r + 1`, at least one predecessor `x⁻ ∈ inN D x ∩ C`, AND `D[outN D x]`
is completely acyclic (every nonempty subset `S ⊆ outN D x` admits a sink)! -/
theorem girth_r_minus_1_cycle_surplus {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 5 ≤ r)
    (hf : IsQFree D (r - 2)) (hreg : IsOutRegular D r) (hin : ∀ v, (inN D v).card = r)
    {u : V} (hbad : (secondOutN D u).card = r - 1) :
    ∃ C : Finset V, C ⊆ outN D u ∧ r - 1 ≤ C.card ∧
      (∀ x ∈ C, r + 1 ≤ (secondOutN D x).card) ∧
      (∀ x ∈ C, (inN D x ∩ C).Nonempty) ∧
      (∀ x ∈ C, ∀ S ⊆ outN D x, S.Nonempty → ∃ y ∈ S, outN D y ∩ S = ∅) := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  have hf3 : IsQFree D 3 := fun k hk h => hf k hk (by omega)
  let H : Finset V := outN D u
  let B : Finset V := secondOutN D u
  have hHcard : H.card = r := hreg u
  have hBcard : B.card = r - 1 := hbad
  -- Every `x ∈ H` has `outN D x \ H ⊆ B` and `|outN D x ∩ H| ≥ 1` (since `|B| = r - 1`).
  have hnosink : ∀ x ∈ H, (outN D x ∩ H).Nonempty := by
    intro x hx
    by_contra hemp
    have h0 : outN D x ∩ outN D u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hpt := pointwise_subset_secondOutN hf2 hreg univ u (by simpa [inter_univ] using hx)
    simp only [inter_univ, hreg u, h0, card_empty, add_zero] at hpt
    omega
  have hout_sub_B : ∀ x ∈ H, outN D x \ H ⊆ B := by
    intro x hx w hw
    obtain ⟨hxw, hnh⟩ := mem_sdiff.mp hw
    refine mem_secondOutN.mpr ⟨?_, fun huw => hnh (mem_outN.mpr huw), x, mem_outN.mp hx, mem_outN.mp hxw⟩
    rintro rfl
    exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hx) (mem_outN.mp hxw)
  -- Helper: counting internal arcs in `B`: `e(B) + e(H → B) ≤ r * |B| = r * (r - 1)`,
  -- while `e(H → B) = r^2 - e(H)`, so `e(B) ≤ e(H) - r`!
  have heB_bound :
      (∑ w ∈ B, (outN D w ∩ B).card) + r ≤ ∑ x ∈ H, (outN D x ∩ H).card := by
    have hHB : (∑ x ∈ H, (outN D x \ H).card) + (∑ x ∈ H, (outN D x ∩ H).card) = r * r := by
      rw [← sum_add_distrib]
      have hpt : ∀ x ∈ H, (outN D x \ H).card + (outN D x ∩ H).card = r := fun x _ => by
        rw [card_sdiff_add_card_inter, hreg x]
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hHcard]
    have hHB_eq : (∑ x ∈ H, (outN D x \ H).card) = ∑ w ∈ B, (inN D w ∩ H).card := by
      have h1 : (∑ x ∈ H, (outN D x \ H).card) = ∑ x ∈ H, ∑ w ∈ B, if D x w then 1 else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext w
        simp only [mem_filter, mem_sdiff, mem_outN]
        constructor
        · exact fun h => ⟨hout_sub_B x hx (mem_sdiff.mpr ⟨mem_outN.mpr h.1, h.2⟩), h.1⟩
        · rintro ⟨hwB, hxw⟩; exact ⟨hxw, fun hwh => (mem_secondOutN.mp hwB).2.1 (mem_outN.mp hwh)⟩
      have h2 : (∑ w ∈ B, (inN D w ∩ H).card) = ∑ w ∈ B, ∑ x ∈ H, if D x w then 1 else 0 := by
        refine sum_congr rfl fun w _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext x; simp [mem_inter, mem_inN, and_comm]
      rw [h1, h2, sum_comm]
    have heB_in : (∑ w ∈ B, (outN D w ∩ B).card) = ∑ w ∈ B, (inN D w ∩ B).card := by
      have h1 : (∑ w ∈ B, (outN D w ∩ B).card) = ∑ w ∈ B, ∑ z ∈ B, if D w z then 1 else 0 := by
        refine sum_congr rfl fun w _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext z; simp [mem_inter, mem_outN, and_comm]
      have h2 : (∑ w ∈ B, (inN D w ∩ B).card) = ∑ w ∈ B, ∑ z ∈ B, if D z w then 1 else 0 := by
        refine sum_congr rfl fun w _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext z; simp [mem_inter, mem_inN, and_comm]
      rw [h1, h2, sum_comm]
    have hdisjHB : Disjoint H B := by
      rw [Finset.disjoint_left]
      intro w hwH hwB; exact (mem_secondOutN.mp hwB).2.1 (mem_outN.mp hwH)
    have hslot : (∑ w ∈ B, (inN D w ∩ B).card) + (∑ w ∈ B, (inN D w ∩ H).card) ≤ r * (r - 1) := by
      rw [← sum_add_distrib]
      have hpt : ∀ w ∈ B, (inN D w ∩ B).card + (inN D w ∩ H).card ≤ r := fun w _ => by
        have hd : Disjoint (inN D w ∩ B) (inN D w ∩ H) :=
          Disjoint.mono inter_subset_right inter_subset_right hdisjHB.symm
        rw [← card_union_of_disjoint hd, ← hin w]
        exact card_le_card (union_subset inter_subset_left inter_subset_left)
      calc
        ∑ w ∈ B, ((inN D w ∩ B).card + (inN D w ∩ H).card) ≤ ∑ _w ∈ B, r := sum_le_sum hpt
        _ = (r - 1) * r := by rw [sum_const, smul_eq_mul, hBcard]
        _ = r * (r - 1) := mul_comm _ _
    have hrr : r * r = r * (r - 1) + r := by
      calc r * r = r * ((r - 1) + 1) := by congr 1; omega
      _ = r * (r - 1) + r := by ring
    omega
  -- Helper: number of sinks `S_B = {w ∈ B | outN D w ∩ B = ∅}` satisfies `|B| ≤ |S_B| + e(B)`!
  let SB : Finset V := B.filter fun w => outN D w ∩ B = ∅
  -- Helper: if `SB.Nonempty`, then EVERY nonempty subset `S ⊆ B` has a sink (so `D[B]` is acyclic!),
  -- and any `x ∈ H` with `|outN D x ∩ H| ≤ 2` and no back-arcs `B → outN D x ∩ H` has `D[outN D x]` acyclic!
  have hacyc_outN : SB.Nonempty → ∀ x ∈ H, (outN D x ∩ H).card ≤ 2 →
      (∀ w ∈ B, ∀ z ∈ outN D x ∩ H, ¬ D w z) →
      ∀ S ⊆ outN D x, S.Nonempty → ∃ y ∈ S, outN D y ∩ S = ∅ := by
    intro hSBne x hxH hdeg2 hnoBH S hSsub hSne
    by_cases hSB : (S ∩ B).Nonempty
    · have hB_sink : ∃ w ∈ S ∩ B, outN D w ∩ (S ∩ B) = ∅ := by
        by_cases hle : (S ∩ B).card ≤ r - 2
        · exact exists_sink_of_isQFree_card_le hf hSB hle
        · have heqB : S ∩ B = B := Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
          obtain ⟨w, hw⟩ := hSBne
          exact ⟨w, heqB.symm ▸ (mem_filter.mp hw).1, by rw [heqB]; exact (mem_filter.mp hw).2⟩
      obtain ⟨w, hwSB, hw0⟩ := hB_sink
      have hwS : w ∈ S := (mem_inter.mp hwSB).1
      have hwB : w ∈ B := (mem_inter.mp hwSB).2
      refine ⟨w, hwS, ?_⟩
      ext z; simp only [mem_inter, mem_outN, Finset.notMem_empty, iff_false, not_and]
      intro hwz hzS
      have hzO : z ∈ outN D x := hSsub hzS
      by_cases hzH : z ∈ H
      · exact hnoBH w hwB z (mem_inter.mpr ⟨hzO, hzH⟩) hwz
      · have hzB : z ∈ B := hout_sub_B x hxH (mem_sdiff.mpr ⟨hzO, hzH⟩)
        have : z ∈ outN D w ∩ (S ∩ B) :=
          mem_inter.mpr ⟨mem_outN.mpr hwz, mem_inter.mpr ⟨hzS, hzB⟩⟩
        rw [hw0] at this; exact Finset.notMem_empty z this
    · have hSB0 : S ∩ B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSB
      have hSsubH : S ⊆ outN D x ∩ H := fun z hz => by
        have hzO : z ∈ outN D x := hSsub hz
        refine mem_inter.mpr ⟨hzO, ?_⟩
        by_contra hzNH
        have hzB : z ∈ B := hout_sub_B x hxH (mem_sdiff.mpr ⟨hzO, hzNH⟩)
        have : z ∈ S ∩ B := mem_inter.mpr ⟨hz, hzB⟩
        rw [hSB0] at this; exact Finset.notMem_empty z this
      exact exists_sink_of_isQFree_card_le hf2 hSne ((card_le_card hSsubH).trans hdeg2)
  have hSB_card : r - 1 ≤ SB.card + ∑ w ∈ B, (outN D w ∩ B).card := by
    have hnon : (B \ SB).card ≤ ∑ w ∈ B, (outN D w ∩ B).card := by
      calc
        (B \ SB).card = ∑ _w ∈ B \ SB, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ w ∈ B \ SB, (outN D w ∩ B).card := sum_le_sum fun w hw => by
            have hnot : w ∉ SB := (mem_sdiff.mp hw).2
            have hne : outN D w ∩ B ≠ ∅ := fun h0 => hnot (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, h0⟩)
            exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        _ ≤ ∑ w ∈ B, (outN D w ∩ B).card := sum_le_sum_of_subset sdiff_subset
    have hsd := card_sdiff_add_card_inter B SB
    have hinter : B ∩ SB = SB := inter_eq_right.mpr (filter_subset _ _)
    rw [hinter, hBcard] at hsd
    omega
  -- Case split on whether `H` contains a directed `r`-cycle `C_r` or only a `(r-1)`-cycle `C_{r-1}`!
  -- First check if `H` has a `C_r` directly!
  by_cases hasCr : ∃ cyc : Fin r → V, Function.Injective cyc ∧ (∀ i, cyc i ∈ H) ∧
      ∀ i : Fin r, D (cyc i) (cyc ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩)
  · -- **CASE A: `H` contains a Hamiltonian `r`-cycle `C_r = (x_0, ..., x_{r-1})`!**
    obtain ⟨cyc, hinj, hcycH, hcycD⟩ := hasCr
    let C : Finset V := univ.image cyc
    have hCeq : C = H := Finset.eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hcycH i)
      (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hHcard])
    -- Step A1: Every arc inside `H` from `cyc i` goes either to `cyc (i+1)` or to `cyc (i+2)`!
    let next1 : Fin r → Fin r := fun i => ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
    let next2 : Fin r → Fin r := fun i => ⟨(i.1 + 2) % r, Nat.mod_lt _ (by omega)⟩
    let next3 : Fin r → Fin r := fun i => ⟨(i.1 + 3) % r, Nat.mod_lt _ (by omega)⟩
    have hstep_walk : ∀ (a t : ℕ), hasWalk D t (cyc ⟨a % r, Nat.mod_lt _ (by omega)⟩)
        (cyc ⟨(a + t) % r, Nat.mod_lt _ (by omega)⟩) := by
      intro a t
      induction t generalizing a with
      | zero => simp [hasWalk]
      | succ t ih =>
          refine ⟨cyc ⟨(a + 1) % r, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
          · have hst := hcycD ⟨a % r, Nat.mod_lt _ (by omega)⟩
            have hmod : (a % r + 1) % r = (a + 1) % r := mod_add_mod_left a 1 r
            simpa [hmod] using hst
          · have h1 := ih (a + 1)
            have h2 : a + 1 + t = a + (t + 1) := by omega
            simpa [h2] using h1
    have hchord_only2 : ∀ i j : Fin r, D (cyc i) (cyc j) → j = next1 i ∨ j = next2 i := by
      intro i j hij
      by_cases h1 : j = next1 i
      · exact Or.inl h1
      · right
        have hjne_i : j.1 ≠ i.1 := fun h => by
          have hji : j = i := Fin.ext h
          subst hji
          exact isQFree_irrefl (by omega) hf2 (cyc j) hij
        let d : ℕ := (i.1 + r - j.1) % r
        have hd_ge : r - 1 ≤ 1 + d := by
          by_contra hshort
          have hw := hstep_walk j.1 d
          have hjmod : (⟨j.1 % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
          have hend : (⟨(j.1 + d) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i := by
            apply Fin.ext
            dsimp only [d]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hadd : j.1 + (i.1 + r - j.1) = i.1 + r := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          rw [hjmod, hend] at hw
          exact hf (d + 1) (by omega) (by omega) (cyc i) ⟨cyc j, hij, hw⟩
        have hd_ne : d ≠ r - 1 := fun heq =>
          h1 (Fin.ext ((mod_sub_eq_iff i.2 j.2 (by omega) (by omega)).mp heq))
        have hd_lt : d < r := Nat.mod_lt _ (by omega)
        have hd_eq : d = r - 2 := by omega
        exact Fin.ext ((mod_sub_eq_iff i.2 j.2 (by omega) (by omega)).mp hd_eq)
    -- Step A2: No two consecutive `+2` chords (`D (cyc i) (cyc (next2 i))` and `D (cyc (next2 i)) (cyc (next2 (next2 i)))`)!
    have hno_consec : ∀ i : Fin r, ¬ (D (cyc i) (cyc (next2 i)) ∧ D (cyc (next2 i)) (cyc (next2 (next2 i)))) := by
      rintro i ⟨h1, h2⟩
      have hw := hstep_walk (i.1 + 4) (r - 4)
      have hstart : (⟨(i.1 + 4) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = next2 (next2 i) := by
        apply Fin.ext; dsimp only [next2]
        rw [mod_add_mod_left]
      have hend : (⟨(i.1 + 4 + (r - 4)) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i := by
        apply Fin.ext
        change (i.1 + 4 + (r - 4)) % r = i.1
        have h3 : i.1 + 4 + (r - 4) = i.1 + r := by omega
        rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      rw [hstart, hend] at hw
      have hcl : hasWalk D (r - 2) (cyc i) (cyc i) := by
        have h3 : r - 2 = (r - 4) + 2 := by omega
        rw [h3]
        exact ⟨cyc (next2 i), h1, cyc (next2 (next2 i)), h2, hw⟩
      exact hf (r - 2) (by omega) (le_refl _) (cyc i) hcl
    -- Step A3: Count `M2 = {i | D (cyc i) (cyc (next2 i))}`: `2 * |M2| ≤ r`, so `e(B) ≤ r / 2` and `|SB| ≥ 2`!
    let M2 : Finset (Fin r) := univ.filter fun i => D (cyc i) (cyc (next2 i))
    have hM2_bound : 2 * M2.card ≤ r := by
      have hdisj : Disjoint M2 (M2.image next2) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        obtain ⟨i, hiM, rfl⟩ := mem_image.mp hj2
        exact hno_consec i ⟨(mem_filter.mp hiM).2, (mem_filter.mp hj1).2⟩
      have hinj2 : Function.Injective next2 := fun a b hab =>
        Fin.ext (add_const_mod_inj a.2 b.2 (by omega : 2 ≤ r) (congrArg Fin.val hab))
      have hcard := card_le_card (subset_univ (M2 ∪ M2.image next2))
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj2, card_univ, Fintype.card_fin] at hcard
      omega
    have hdegH_eq : ∀ i : Fin r, (outN D (cyc i) ∩ H).card = if i ∈ M2 then 2 else 1 := by
      intro i
      have hne12 : cyc (next1 i) ≠ cyc (next2 i) := fun h =>
        add_mod_ne_add_mod i.2 (by omega : 1 < r) (by omega : 2 < r) (by omega) (congrArg Fin.val (hinj h))
      by_cases hiM : i ∈ M2
      · simp only [hiM, ↓reduceIte]
        have hset : outN D (cyc i) ∩ H = {cyc (next1 i), cyc (next2 i)} := by
          ext y; simp only [mem_inter, mem_outN, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hiy, hyH⟩
            rw [← hCeq] at hyH; obtain ⟨j, _, rfl⟩ := mem_image.mp hyH
            rcases hchord_only2 i j hiy with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
          · rintro (rfl | rfl)
            · exact ⟨hcycD i, hcycH _⟩
            · exact ⟨(mem_filter.mp hiM).2, hcycH _⟩
        rw [hset, card_pair hne12]
      · simp only [hiM, ↓reduceIte]
        have hset : outN D (cyc i) ∩ H = {cyc (next1 i)} := by
          ext y; simp only [mem_inter, mem_outN, mem_singleton]
          constructor
          · rintro ⟨hiy, hyH⟩
            rw [← hCeq] at hyH; obtain ⟨j, _, rfl⟩ := mem_image.mp hyH
            rcases hchord_only2 i j hiy with rfl | rfl
            · rfl
            · exact absurd (mem_filter.mpr ⟨mem_univ i, hiy⟩) hiM
          · rintro rfl; exact ⟨hcycD i, hcycH _⟩
        rw [hset, card_singleton]
    have heH_eq : ∑ x ∈ H, (outN D x ∩ H).card = r + M2.card := by
      rw [show (∑ x ∈ H, (outN D x ∩ H).card) = ∑ x ∈ C, (outN D x ∩ H).card by rw [hCeq]]
      rw [sum_image (fun a _ b _ h => hinj h)]
      refine (sum_congr rfl fun i _ => hdegH_eq i).trans ?_
      have h1 : (∑ i : Fin r, if i ∈ M2 then 2 else 1) =
          (∑ _i : Fin r, 1) + (∑ i : Fin r, if i ∈ M2 then 1 else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => by split_ifs <;> omega
      rw [h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← sum_filter]
      have hfilt : (univ.filter fun i : Fin r => i ∈ M2) = M2 := by ext i; simp
      rw [hfilt, sum_const, smul_eq_mul, mul_one]
    have hSB_ge2 : 2 ≤ SB.card := by omega
    -- Helper: `i ∉ M2 → B ⊆ outN D (cyc i)`, and `i ∈ M2 → ∃! b ∈ B, ¬ D (cyc i) b`!
    have hM1_allB : ∀ i : Fin r, i ∉ M2 → ∀ w ∈ B, D (cyc i) w := by
      intro i hiM w hwB
      have hsub := hout_sub_B (cyc i) (hcycH i)
      have hsd := card_sdiff_add_card_inter (outN D (cyc i)) H
      rw [hreg (cyc i), hdegH_eq i] at hsd
      simp only [hiM, ↓reduceIte] at hsd
      have heqB : outN D (cyc i) \ H = B := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact mem_outN.mp (mem_sdiff.mp (heqB.symm ▸ hwB)).1
    have hM2_miss1 : ∀ i : Fin r, i ∈ M2 → ∃ b ∈ B, ∀ w ∈ B, w ≠ b → D (cyc i) w := by
      intro i hiM
      have hsub := hout_sub_B (cyc i) (hcycH i)
      have hsd := card_sdiff_add_card_inter (outN D (cyc i)) H
      rw [hreg (cyc i), hdegH_eq i] at hsd
      simp only [hiM, ↓reduceIte] at hsd
      have hdiff_card : (B \ (outN D (cyc i) \ H)).card = 1 := by
        rw [card_sdiff_of_subset hsub, hBcard]; omega
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hbB : b ∈ B := (mem_sdiff.mp (hb_eq.symm ▸ mem_singleton_self b)).1
      refine ⟨b, hbB, fun w hwB hne => ?_⟩
      by_contra hno
      have hw_not : w ∉ outN D (cyc i) \ H := fun h => hno (mem_outN.mp (mem_sdiff.mp h).1)
      have hw_in : w ∈ B \ (outN D (cyc i) \ H) := mem_sdiff.mpr ⟨hwB, hw_not⟩
      rw [hb_eq, mem_singleton] at hw_in
      exact hne hw_in
    -- Helper: any `w* ∈ SB` with `D (cyc i) w*` satisfies `outN D w* \ (outN D (cyc i) ∩ H) ⊆ secondOutN D (cyc i)`!
    have hsink_N2 : ∀ (i : Fin r) (wStar : V), wStar ∈ SB → D (cyc i) wStar →
        ∀ z ∈ outN D wStar, z ∉ outN D (cyc i) ∩ H → z ∈ secondOutN D (cyc i) := by
      intro i wStar hwS hiw z hzO hznH
      have hwB : wStar ∈ B := (mem_filter.mp hwS).1
      have hwSink : outN D wStar ∩ B = ∅ := (mem_filter.mp hwS).2
      refine mem_secondOutN.mpr ⟨?_, ?_, wStar, hiw, mem_outN.mp hzO⟩
      · rintro rfl; exact isQFree_asymm (le_refl 2) hf2 hiw (mem_outN.mp hzO)
      · intro hiz
        by_cases hzH : z ∈ H
        · exact hznH (mem_inter.mpr ⟨mem_outN.mpr hiz, hzH⟩)
        · have hzB : z ∈ B := hout_sub_B (cyc i) (hcycH i) (mem_sdiff.mpr ⟨mem_outN.mpr hiz, hzH⟩)
          have : z ∈ outN D wStar ∩ B := mem_inter.mpr ⟨hzO, hzB⟩
          rw [hwSink] at this; exact Finset.notMem_empty z this
    -- Step A4: Verify `r + 1 ≤ |N₂⁺(cyc i)|` for EVERY `i : Fin r`!
    refine ⟨C, hCeq.le, by rw [hCeq, hHcard]; omega, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      -- Distinctness helpers on `Fin r` (`r ≥ 5`)!
      have hne_mod : ∀ a b : ℕ, a < 4 → b < 4 → a ≠ b →
          (⟨(i.1 + a) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ≠
          ⟨(i.1 + b) % r, Nat.mod_lt _ (by omega)⟩ := fun a b ha hb hab heq =>
        add_mod_ne_add_mod i.2 (by omega) (by omega) hab (congrArg Fin.val heq)
      have hnext1_next1 : next1 (next1 i) = next2 i := by
        apply Fin.ext; dsimp only [next1, next2]; rw [mod_add_mod_left]
      have hnext2_next1 : next2 (next1 i) = next3 i := by
        apply Fin.ext; dsimp only [next1, next2, next3]; rw [mod_add_mod_left]
      have hnext1_next2 : next1 (next2 i) = next3 i := by
        apply Fin.ext; dsimp only [next1, next2, next3]; rw [mod_add_mod_left]
      by_cases hiM : i ∈ M2
      · -- `i ∈ M2`: `next2 i ∉ M2`, so `{b_i, cyc (next3 i)} ⊆ secondOutN D (cyc i)`!
        have hn2_M1 : next2 i ∉ M2 := fun h => hno_consec i ⟨(mem_filter.mp hiM).2, (mem_filter.mp h).2⟩
        obtain ⟨bi, hbiB, hbi_all⟩ := hM2_miss1 i hiM
        have hni_bi : ¬ D (cyc i) bi := by
          -- Count: `outN (cyc i) \ H ⊆ B` has size `r - 2`, while `B \ {bi} ⊆ outN (cyc i) \ H` has size `r - 2`!
          intro hdb
          have hsubB : B ⊆ outN D (cyc i) \ H := fun w hw => by
            refine mem_sdiff.mpr ⟨mem_outN.mpr ?_, fun hwh => (mem_secondOutN.mp hw).2.1 (mem_outN.mp hwh)⟩
            by_cases hwb : w = bi
            · exact hwb ▸ hdb
            · exact hbi_all w hw hwb
          have hle := card_le_card hsubB
          have hsd := card_sdiff_add_card_inter (outN D (cyc i)) H
          rw [hreg (cyc i), hdegH_eq i] at hsd
          simp only [hiM, ↓reduceIte] at hsd
          omega
        have hbi_N2 : bi ∈ secondOutN D (cyc i) := by
          refine mem_secondOutN.mpr ⟨?_, hni_bi, cyc (next2 i), (mem_filter.mp hiM).2,
            hM1_allB (next2 i) hn2_M1 bi hbiB⟩
          rintro rfl; exact (mem_secondOutN.mp hbiB).2.1 (mem_outN.mp (hcycH i))
        have hx3_N2 : cyc (next3 i) ∈ secondOutN D (cyc i) := by
          refine mem_secondOutN.mpr ⟨?_, ?_, cyc (next2 i), (mem_filter.mp hiM).2,
            hnext1_next2 ▸ hcycD (next2 i)⟩
          · intro heq
            have hv : (i.1 + 3) % r = (i.1 + 0) % r := by
              rw [add_zero, Nat.mod_eq_of_lt i.2]
              exact congrArg Fin.val (hinj heq)
            exact add_mod_ne_add_mod i.2 (by omega) (by omega) (by omega) hv
          · intro h3
            rcases hchord_only2 i (next3 i) h3 with h31 | h32
            · exact hne_mod 3 1 (by omega) (by omega) (by omega) (by simpa [next1, next3] using h31)
            · exact hne_mod 3 2 (by omega) (by omega) (by omega) (by simpa [next2, next3] using h32)
        have hne_bi_x3 : bi ≠ cyc (next3 i) := fun h =>
          (mem_secondOutN.mp hbiB).2.1 (mem_outN.mp (h ▸ hcycH (next3 i)))
        -- Pick `w* ∈ SB \ {bi}` (exists since `|SB| ≥ 2`)!
        have hSB_er : (SB.erase bi).Nonempty := Finset.card_pos.mp (by
          by_cases hm : bi ∈ SB
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega)
        obtain ⟨wStar, hwEr⟩ := hSB_er
        have hwne : wStar ≠ bi := (mem_erase.mp hwEr).1
        have hwS : wStar ∈ SB := (mem_erase.mp hwEr).2
        have hwB : wStar ∈ B := (mem_filter.mp hwS).1
        have hiw : D (cyc i) wStar := hbi_all wStar hwB hwne
        have hbi_not_wO : bi ∉ outN D wStar := fun h => by
          have : bi ∈ outN D wStar ∩ B := mem_inter.mpr ⟨h, hbiB⟩
          rw [(mem_filter.mp hwS).2] at this; exact Finset.notMem_empty bi this
        by_cases hw_x1 : D wStar (cyc (next1 i))
        · -- `w* → x_{i+1}` forces `next1 i ∈ M2`, hence `next3 i = next2 (next1 i) ∉ M2`, so `w* ⊄ x_{i+3}`!
          have hn1_M2 : next1 i ∈ M2 := by
            by_contra hn1_M1
            exact isQFree_asymm (le_refl 2) hf2 (hM1_allB (next1 i) hn1_M1 wStar hwB) hw_x1
          have hn3_M1 : next3 i ∉ M2 := fun h =>
            hno_consec (next1 i) ⟨(mem_filter.mp hn1_M2).2, (hnext2_next1.symm ▸ (mem_filter.mp h).2)⟩
          have hx3_not_wO : cyc (next3 i) ∉ outN D wStar := fun h =>
            isQFree_asymm (le_refl 2) hf2 (hM1_allB (next3 i) hn3_M1 wStar hwB) (mem_outN.mp h)
          have hsub : insert bi (insert (cyc (next3 i)) ((outN D wStar).erase (cyc (next1 i)))) ⊆
              secondOutN D (cyc i) := by
            refine insert_subset hbi_N2 (insert_subset hx3_N2 fun z hz => ?_)
            obtain ⟨hzne1, hzO⟩ := mem_erase.mp hz
            refine hsink_N2 i wStar hwS hiw z hzO fun hzIH => ?_
            obtain ⟨hiz, hzH⟩ := mem_inter.mp hzIH
            rw [← hCeq] at hzH; obtain ⟨j, _, rfl⟩ := mem_image.mp hzH
            rcases hchord_only2 i j (mem_outN.mp hiz) with rfl | rfl
            · exact hzne1 rfl
            · exact isQFree_asymm (le_refl 2) hf2 (hM1_allB (next2 i) hn2_M1 wStar hwB) (mem_outN.mp hzO)
          have hcard := card_le_card hsub
          have hx1_mem : cyc (next1 i) ∈ outN D wStar := mem_outN.mpr hw_x1
          have hbi_not2 : bi ∉ insert (cyc (next3 i)) ((outN D wStar).erase (cyc (next1 i))) := by
            simp [hne_bi_x3, hbi_not_wO]
          have hx3_not2 : cyc (next3 i) ∉ (outN D wStar).erase (cyc (next1 i)) := by
            simp [hx3_not_wO]
          rw [card_insert_of_notMem hbi_not2, card_insert_of_notMem hx3_not2,
            card_erase_of_mem hx1_mem, hreg wStar] at hcard
          omega
        · -- `w* ⊄ x_{i+1}`: ALL of `outN D wStar` lies in `secondOutN D (cyc i)` disjoint from `{bi}`!
          have hsub : insert bi (outN D wStar) ⊆ secondOutN D (cyc i) := by
            refine insert_subset hbi_N2 fun z hzO => hsink_N2 i wStar hwS hiw z hzO fun hzIH => ?_
            obtain ⟨hiz, hzH⟩ := mem_inter.mp hzIH
            rw [← hCeq] at hzH; obtain ⟨j, _, rfl⟩ := mem_image.mp hzH
            rcases hchord_only2 i j (mem_outN.mp hiz) with rfl | rfl
            · exact hw_x1 (mem_outN.mp hzO)
            · exact isQFree_asymm (le_refl 2) hf2 (hM1_allB (next2 i) hn2_M1 wStar hwB) (mem_outN.mp hzO)
          have hcard := card_le_card hsub
          rw [card_insert_of_notMem hbi_not_wO, hreg wStar] at hcard
          omega
      · -- `i ∉ M2`: `cyc i` hits ALL of `B` and `outN D (cyc i) ∩ H = {cyc (next1 i)}`!
        by_cases hn1_M2 : next1 i ∈ M2
        · -- Subcase: `next1 i ∈ M2` → `next3 i ∉ M2`, `cyc (next3 i) ∈ secondOutN D (cyc i)`,
          -- pick `w* ∈ SB \ {b_{i+1}}`!
          have hn3_M1 : next3 i ∉ M2 := fun h =>
            hno_consec (next1 i) ⟨(mem_filter.mp hn1_M2).2, (hnext2_next1.symm ▸ (mem_filter.mp h).2)⟩
          obtain ⟨b1, hb1B, hb1_all⟩ := hM2_miss1 (next1 i) hn1_M2
          have hSB_er : (SB.erase b1).Nonempty := Finset.card_pos.mp (by
            by_cases hm : b1 ∈ SB
            · rw [card_erase_of_mem hm]; omega
            · rw [erase_eq_of_notMem hm]; omega)
          obtain ⟨wStar, hwEr⟩ := hSB_er
          have hwne : wStar ≠ b1 := (mem_erase.mp hwEr).1
          have hwS : wStar ∈ SB := (mem_erase.mp hwEr).2
          have hwB : wStar ∈ B := (mem_filter.mp hwS).1
          have hiw : D (cyc i) wStar := hM1_allB i hiM wStar hwB
          have hx3_N2 : cyc (next3 i) ∈ secondOutN D (cyc i) := by
            refine mem_secondOutN.mpr ⟨?_, ?_, cyc (next1 i), hcycD i,
              hnext2_next1 ▸ (mem_filter.mp hn1_M2).2⟩
            · intro heq
              have hv : (i.1 + 3) % r = (i.1 + 0) % r := by
                rw [add_zero, Nat.mod_eq_of_lt i.2]
                exact congrArg Fin.val (hinj heq)
              exact add_mod_ne_add_mod i.2 (by omega) (by omega) (by omega) hv
            · intro h3
              rcases hchord_only2 i (next3 i) h3 with h31 | h32
              · exact hne_mod 3 1 (by omega) (by omega) (by omega) (by simpa [next1, next3] using h31)
              · exact hiM (mem_filter.mpr ⟨mem_univ i, h32 ▸ h3⟩)
          have hx3_not_wO : cyc (next3 i) ∉ outN D wStar := fun h =>
            isQFree_asymm (le_refl 2) hf2 (hM1_allB (next3 i) hn3_M1 wStar hwB) (mem_outN.mp h)
          have hsub : insert (cyc (next3 i)) (outN D wStar) ⊆ secondOutN D (cyc i) := by
            refine insert_subset hx3_N2 fun z hzO => hsink_N2 i wStar hwS hiw z hzO fun hzIH => ?_
            obtain ⟨hiz, hzH⟩ := mem_inter.mp hzIH
            rw [← hCeq] at hzH; obtain ⟨j, _, rfl⟩ := mem_image.mp hzH
            rcases hchord_only2 i j (mem_outN.mp hiz) with rfl | rfl
            · exact isQFree_asymm (le_refl 2) hf2 (hb1_all wStar hwB hwne) (mem_outN.mp hzO)
            · exact hiM (mem_filter.mpr ⟨mem_univ i, mem_outN.mp hiz⟩)
          have hcard := card_le_card hsub
          rw [card_insert_of_notMem hx3_not_wO, hreg wStar] at hcard
          omega
        · -- Subcase: `next1 i ∉ M2` → `cyc (next2 i) ∈ secondOutN D (cyc i)`, pick `w* ∈ SB` avoiding `b_{i+2}`!
          have hx2_N2 : cyc (next2 i) ∈ secondOutN D (cyc i) := by
            refine mem_secondOutN.mpr ⟨?_, fun h => hiM (mem_filter.mpr ⟨mem_univ i, h⟩),
              cyc (next1 i), hcycD i, hnext1_next1 ▸ hcycD (next1 i)⟩
            intro heq
            have hv : (i.1 + 2) % r = (i.1 + 0) % r := by
              rw [add_zero, Nat.mod_eq_of_lt i.2]
              exact congrArg Fin.val (hinj heq)
            exact add_mod_ne_add_mod i.2 (by omega) (by omega) (by omega) hv
          have hw_ex : ∃ wStar ∈ SB, D (cyc (next2 i)) wStar := by
            by_cases hn2_M2 : next2 i ∈ M2
            · obtain ⟨b2, _, hb2_all⟩ := hM2_miss1 (next2 i) hn2_M2
              have hSB_er : (SB.erase b2).Nonempty := Finset.card_pos.mp (by
                by_cases hm : b2 ∈ SB
                · rw [card_erase_of_mem hm]; omega
                · rw [erase_eq_of_notMem hm]; omega)
              obtain ⟨wStar, hwEr⟩ := hSB_er
              exact ⟨wStar, (mem_erase.mp hwEr).2,
                hb2_all wStar (mem_filter.mp (mem_erase.mp hwEr).2).1 (mem_erase.mp hwEr).1⟩
            · obtain ⟨wStar, hwS⟩ := Finset.card_pos.mp (by omega : 0 < SB.card)
              exact ⟨wStar, hwS, hM1_allB (next2 i) hn2_M2 wStar (mem_filter.mp hwS).1⟩
          obtain ⟨wStar, hwS, hx2w⟩ := hw_ex
          have hwB : wStar ∈ B := (mem_filter.mp hwS).1
          have hiw : D (cyc i) wStar := hM1_allB i hiM wStar hwB
          have hx2_not_wO : cyc (next2 i) ∉ outN D wStar := fun h =>
            isQFree_asymm (le_refl 2) hf2 hx2w (mem_outN.mp h)
          have hsub : insert (cyc (next2 i)) (outN D wStar) ⊆ secondOutN D (cyc i) := by
            refine insert_subset hx2_N2 fun z hzO => hsink_N2 i wStar hwS hiw z hzO fun hzIH => ?_
            obtain ⟨hiz, hzH⟩ := mem_inter.mp hzIH
            rw [← hCeq] at hzH; obtain ⟨j, _, rfl⟩ := mem_image.mp hzH
            rcases hchord_only2 i j (mem_outN.mp hiz) with rfl | rfl
            · exact isQFree_asymm (le_refl 2) hf2 (hM1_allB (next1 i) hn1_M2 wStar hwB) (mem_outN.mp hzO)
            · exact hiM (mem_filter.mpr ⟨mem_univ i, mem_outN.mp hiz⟩)
          have hcard := card_le_card hsub
          rw [card_insert_of_notMem hx2_not_wO, hreg wStar] at hcard
          omega
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      let prev_i : Fin r := ⟨(i.1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
      refine ⟨cyc prev_i, mem_inter.mpr ⟨mem_inN.mpr ?_, mem_image.mpr ⟨prev_i, mem_univ _, rfl⟩⟩⟩
      have hst := hcycD prev_i
      have hmod : (⟨(prev_i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i := by
        apply Fin.ext; dsimp only [prev_i]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h1 : i.1 + r - 1 + 1 = i.1 + r := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      rwa [hmod] at hst
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      refine hacyc_outN (Finset.card_pos.mp (by omega)) (cyc i) (hcycH i)
        (by rw [hdegH_eq i]; split_ifs <;> omega) (fun w hwB z hzIH hwz => ?_)
      have hzH : z ∈ H := (mem_inter.mp hzIH).2
      rw [← hCeq] at hzH; obtain ⟨j, _, rfl⟩ := mem_image.mp hzH
      by_cases hjM : j ∈ M2
      · obtain ⟨bj, _, hbj_all⟩ := hM2_miss1 j hjM
        by_cases hwb : w = bj
        · have hn2_M1 : next2 j ∉ M2 := fun h => hno_consec j ⟨(mem_filter.mp hjM).2, (mem_filter.mp h).2⟩
          exact isQFree_no_tri hf3 (mem_filter.mp hjM).2 (hM1_allB (next2 j) hn2_M1 w hwB) hwz
        · exact isQFree_asymm (le_refl 2) hf2 (hbj_all w hwB hwb) hwz
      · exact isQFree_asymm (le_refl 2) hf2 (hM1_allB j hjM w hwB) hwz
  · -- **CASE B: `H` has NO `r`-cycle!** So `exists_min_cycle_in_noSink` gives a chordless `(r-1)`-cycle `C`
    -- plus a unique outside vertex `y ∈ H \ C`!
    have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨L, cyc, hLge, hLle, hinj, hcycH, hcycD, hchord⟩ :=
      exists_min_cycle_in_noSink hf hHne hnosink
    have hL_eq : L = r - 1 := by
      by_contra hne
      have hLr : L = r := by omega
      subst hLr
      exact hasCr ⟨cyc, hinj, hcycH, hcycD⟩
    subst hL_eq
    let C : Finset V := univ.image cyc
    have hCsub : C ⊆ H := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hcycH i
    have hCcard : C.card = r - 1 := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hdiff_card : (H \ C).card = 1 := by rw [card_sdiff_of_subset hCsub, hHcard, hCcard]; omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hyH : y ∈ H := (mem_sdiff.mp (hy_eq.symm ▸ mem_singleton_self y)).1
    have hynotC : y ∉ C := (mem_sdiff.mp (hy_eq.symm ▸ mem_singleton_self y)).2
    have hHsplit : H = insert y C := by
      ext z; constructor
      · intro hzH
        by_cases hzC : z ∈ C
        · exact mem_insert_of_mem hzC
        · have : z ∈ H \ C := mem_sdiff.mpr ⟨hzH, hzC⟩
          rw [hy_eq, mem_singleton] at this; exact this ▸ mem_insert_self y C
      · intro hz; rcases mem_insert.mp hz with rfl | hzC
        · exact hyH
        · exact hCsub hzC
    -- `C` is chordless: every `cyc i` has unique out-neighbor `cyc (i+1)` inside `C`!
    let next1 : Fin (r - 1) → Fin (r - 1) := fun i => ⟨(i.1 + 1) % (r - 1), Nat.mod_lt _ (by omega)⟩
    let next2 : Fin (r - 1) → Fin (r - 1) := fun i => ⟨(i.1 + 2) % (r - 1), Nat.mod_lt _ (by omega)⟩
    have hC_chordless : ∀ i j : Fin (r - 1), D (cyc i) (cyc j) → j = next1 i := by
      intro i j hij
      rcases hchord i j hij with hge | hnext
      · have hmod_lt : (i.1 + (r - 1) - j.1) % (r - 1) < r - 1 := Nat.mod_lt _ (by omega)
        have hmod_eq : (i.1 + (r - 1) - j.1) % (r - 1) = (r - 1) - 1 := by omega
        exact Fin.ext ((mod_sub_eq_iff i.2 j.2 (by omega) (by omega)).mp hmod_eq)
      · exact Fin.ext hnext
    have hnext1_next1 : ∀ i, next1 (next1 i) = next2 i := fun i => by
      apply Fin.ext; dsimp only [next1, next2]; rw [mod_add_mod_left]
    have hne_02 : ∀ i, cyc (next2 i) ≠ cyc i := fun i heq => by
      have hv : (i.1 + 2) % (r - 1) = (i.1 + 0) % (r - 1) := by
        rw [add_zero, Nat.mod_eq_of_lt i.2]
        exact congrArg Fin.val (hinj heq)
      exact add_mod_ne_add_mod i.2 (by omega) (by omega) (by omega) hv
    have hC_pred : ∀ x ∈ C, (inN D x ∩ C).Nonempty := by
      intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      let prev_i : Fin (r - 1) := ⟨(i.1 + (r - 1) - 1) % (r - 1), Nat.mod_lt _ (by omega)⟩
      refine ⟨cyc prev_i, mem_inter.mpr ⟨mem_inN.mpr ?_, mem_image.mpr ⟨prev_i, mem_univ _, rfl⟩⟩⟩
      have hst := hcycD prev_i
      have hmod : (⟨(prev_i.1 + 1) % (r - 1), Nat.mod_lt _ (by omega)⟩ : Fin (r - 1)) = i := by
        apply Fin.ext; dsimp only [prev_i]
        rw [mod_add_mod_left]
        have h1 : i.1 + (r - 1) - 1 + 1 = i.1 + (r - 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      rwa [hmod] at hst
    -- Helper: `y` MUST have at least one out-neighbor in `C` (since `hnosink y hyH` and `¬ D y y`)!
    obtain ⟨z0, hz0⟩ := hnosink y hyH
    have hyz0 : D y z0 := mem_outN.mp (mem_inter.mp hz0).1
    have hz0C : z0 ∈ C := by
      rcases mem_insert.mp (hHsplit ▸ (mem_inter.mp hz0).2) with hzy | hc
      · exact absurd (hzy ▸ hyz0) (isQFree_irrefl (by omega) hf2 y)
      · exact hc
    obtain ⟨b0, _, rfl⟩ := mem_image.mp hz0C
    -- Split Case B into B1 (no arc from `C` to `y`) vs B2 (`∃ a, D (cyc a) y`)!
    by_cases hC_to_y : ∃ a : Fin (r - 1), D (cyc a) y
    · -- **CASE B2: `∃ a, D (cyc a) y` and `D y (cyc b0)`!**
      -- Show EVERY `(a, b)` with `D (cyc a) y ∧ D y (cyc b)` satisfies `b = next2 a`!
      have hstep_walk : ∀ (a t : ℕ), hasWalk D t (cyc ⟨a % (r - 1), Nat.mod_lt _ (by omega)⟩)
          (cyc ⟨(a + t) % (r - 1), Nat.mod_lt _ (by omega)⟩) := by
        intro a t
        induction t generalizing a with
        | zero => simp [hasWalk]
        | succ t ih =>
            refine ⟨cyc ⟨(a + 1) % (r - 1), Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
            · have hst := hcycD ⟨a % (r - 1), Nat.mod_lt _ (by omega)⟩
              have hmod : (a % (r - 1) + 1) % (r - 1) = (a + 1) % (r - 1) :=
                mod_add_mod_left a 1 (r - 1)
              simpa [hmod] using hst
            · have h1 := ih (a + 1)
              have h2 : a + 1 + t = a + (t + 1) := by omega
              simpa [h2] using h1
      have huniq_ab : ∀ a b : Fin (r - 1), D (cyc a) y → D y (cyc b) → b = next2 a := by
        intro a b hay hyb
        have hba_ne : b ≠ a := fun h => isQFree_asymm (le_refl 2) hf2 hay (h ▸ hyb)
        have hba_ne1 : b ≠ next1 a := by
          intro h1
          -- `cyc a → y → cyc (a+1) → ... → cyc a` is an `r`-cycle in `H`, contradicting `hasCr`!
          let cycR : Fin r → V := fun k =>
            if hk : k.1 = 0 then y
            else cyc ⟨(a.1 + k.1) % (r - 1), Nat.mod_lt _ (by omega)⟩
          have hinjR : Function.Injective cycR := by
            intro k1 k2 heq
            dsimp only [cycR] at heq
            by_cases hk1 : k1.1 = 0 <;> by_cases hk2 : k2.1 = 0
            · exact Fin.ext (by omega)
            · simp only [hk1, hk2, ↓reduceDIte] at heq
              exact absurd (heq ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩) hynotC
            · simp only [hk1, hk2, ↓reduceDIte] at heq
              exact absurd (heq.symm ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩) hynotC
            · simp only [hk1, hk2, ↓reduceDIte] at heq
              have hv : (a.1 + k1.1) % (r - 1) = (a.1 + k2.1) % (r - 1) := congrArg Fin.val (hinj heq)
              have hval : k1.1 - 1 = k2.1 - 1 := by
                have hshift : ((k1.1 - 1) + (a.1 + 1)) % (r - 1) = ((k2.1 - 1) + (a.1 + 1)) % (r - 1) := by
                  have h1' : k1.1 - 1 + (a.1 + 1) = a.1 + k1.1 := by omega
                  have h2' : k2.1 - 1 + (a.1 + 1) = a.1 + k2.1 := by omega
                  rw [h1', h2', hv]
                exact add_const_mod_inj (by omega) (by omega) (by omega : a.1 + 1 ≤ r - 1) hshift
              exact Fin.ext (by omega)
          refine hasCr ⟨cycR, hinjR, fun k => ?_, fun k => ?_⟩
          · dsimp only [cycR]; split_ifs <;> [exact hyH; exact hcycH _]
          · dsimp only [cycR]
            by_cases hk0 : k.1 = 0
            · have h01 : (0 + 1) % r = 1 := Nat.mod_eq_of_lt (by omega)
              have h1ne0 : (0 + 1) % r ≠ 0 := by omega
              simp only [hk0, h1ne0, ↓reduceDIte]
              have hmod1 : (⟨(a.1 + (0 + 1) % r) % (r - 1), Nat.mod_lt _ (by omega)⟩ : Fin (r - 1)) = next1 a := by
                apply Fin.ext; dsimp only [next1]; rw [h01]
              rw [hmod1, ← h1]
              exact hyb
            · by_cases hklast : k.1 = r - 1
              · have hnext0 : (k.1 + 1) % r = 0 := by
                  have : k.1 + 1 = r := by omega
                  rw [this, Nat.mod_self]
                simp only [hk0, hnext0, ↓reduceDIte]
                have haeq : (⟨(a.1 + k.1) % (r - 1), Nat.mod_lt _ (by omega)⟩ : Fin (r - 1)) = a := by
                  apply Fin.ext
                  change (a.1 + k.1) % (r - 1) = a.1
                  rw [hklast, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
                rwa [haeq]
              · have hnext_mid : (k.1 + 1) % r = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
                simp only [hk0, hnext_mid, show k.1 + 1 ≠ 0 by omega, ↓reduceDIte]
                have hst := hcycD ⟨(a.1 + k.1) % (r - 1), Nat.mod_lt _ (by omega)⟩
                have hmod : ((a.1 + k.1) % (r - 1) + 1) % (r - 1) = (a.1 + (k.1 + 1)) % (r - 1) := by
                  rw [mod_add_mod_left, add_assoc]
                simpa [hmod] using hst
        -- Now length of `cyc a → y → cyc b → ... → cyc a` is `d + 2`, so `IsQFree D (r - 2)` forces `r - 1 ≤ 2 + d`,
        -- hence `d ≥ r - 3`! Since `d < r - 1` and `d ≠ r - 2` (else `b = next1 a`), `d = r - 3`, forcing `b = next2 a`!
        let d : ℕ := (a.1 + (r - 1) - b.1) % (r - 1)
        have hd_ge : r - 1 ≤ 2 + d := by
          by_contra hshort
          have hw := hstep_walk b.1 d
          have hbmod : (⟨b.1 % (r - 1), Nat.mod_lt _ (by omega)⟩ : Fin (r - 1)) = b :=
            Fin.ext (Nat.mod_eq_of_lt b.2)
          have hend : (⟨(b.1 + d) % (r - 1), Nat.mod_lt _ (by omega)⟩ : Fin (r - 1)) = a := by
            apply Fin.ext; dsimp only [d]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h1 : b.1 + (a.1 + (r - 1) - b.1) = a.1 + (r - 1) := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
          rw [hbmod, hend] at hw
          exact hf (d + 2) (by omega) (by omega) (cyc a) ⟨y, hay, cyc b, hyb, hw⟩
        have hd_ne : d ≠ (r - 1) - 1 := fun heq =>
          hba_ne1 (Fin.ext ((mod_sub_eq_iff a.2 b.2 (by omega) (by omega)).mp heq))
        have hd_lt : d < r - 1 := Nat.mod_lt _ (by omega)
        have hd_eq : d = (r - 1) - 2 := by omega
        exact Fin.ext ((mod_sub_eq_iff a.2 b.2 (by omega) (by omega)).mp hd_eq)
      obtain ⟨a0, ha0y⟩ := hC_to_y
      have hb0_eq : b0 = next2 a0 := huniq_ab a0 b0 ha0y hyz0
      -- Uniqueness of `a0` (since `next2` is injective on `Fin (r - 1)`!) and `b0`:
      have huniq_a : ∀ a : Fin (r - 1), D (cyc a) y → a = a0 := fun a hay => by
        have h1 : b0 = next2 a := huniq_ab a b0 hay hyz0
        have h2 : next2 a = next2 a0 := h1.symm.trans hb0_eq
        exact Fin.ext (add_const_mod_inj a.2 a0.2 (by omega : 2 ≤ r - 1) (congrArg Fin.val h2))
      -- Compute exact degrees inside `H`: `y` has deg 1, `cyc a0` has deg 2, all other `cyc i` have deg 1!
      have hy_deg : (outN D y ∩ H).card = 1 := by
        have hset : outN D y ∩ H = {cyc b0} := by
          ext z; simp only [mem_inter, mem_outN, mem_singleton]
          constructor
          · rintro ⟨hyz, hzH⟩
            rcases mem_insert.mp (hHsplit ▸ hzH) with hzy | hzC
            · exact absurd (hzy ▸ hyz) (isQFree_irrefl (by omega) hf2 y)
            · obtain ⟨b, _, rfl⟩ := mem_image.mp hzC
              exact congrArg cyc ((huniq_ab a0 b ha0y hyz).trans hb0_eq.symm)
          · rintro rfl; exact ⟨hyz0, hcycH b0⟩
        rw [hset, card_singleton]
      have hci_deg : ∀ i : Fin (r - 1), (outN D (cyc i) ∩ H).card = if i = a0 then 2 else 1 := by
        intro i
        by_cases hia : i = a0
        · subst hia; simp only [↓reduceIte]
          have hset : outN D (cyc i) ∩ H = {cyc (next1 i), y} := by
            ext z; simp only [mem_inter, mem_outN, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hiz, hzH⟩
              rcases mem_insert.mp (hHsplit ▸ hzH) with hzy | hzC
              · exact Or.inr hzy
              · obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
                exact Or.inl (congrArg cyc (hC_chordless i j hiz))
            · rintro (rfl | rfl)
              · exact ⟨hcycD i, hcycH _⟩
              · exact ⟨ha0y, hyH⟩
          have hne : cyc (next1 i) ≠ y := fun h => hynotC (h ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)
          rw [hset, card_pair hne]
        · simp only [hia, ↓reduceIte]
          have hset : outN D (cyc i) ∩ H = {cyc (next1 i)} := by
            ext z; simp only [mem_inter, mem_outN, mem_singleton]
            constructor
            · rintro ⟨hiz, hzH⟩
              rcases mem_insert.mp (hHsplit ▸ hzH) with hzy | hzC
              · exact absurd (huniq_a i (hzy ▸ hiz)) hia
              · obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
                exact congrArg cyc (hC_chordless i j hiz)
            · rintro rfl; exact ⟨hcycD i, hcycH _⟩
          rw [hset, card_singleton]
      have heH_eq : ∑ x ∈ H, (outN D x ∩ H).card = r + 1 := by
        rw [show (∑ x ∈ H, (outN D x ∩ H).card) = ∑ x ∈ insert y C, (outN D x ∩ H).card by rw [hHsplit]]
        rw [sum_insert hynotC, hy_deg, sum_image (fun a _ b _ h => hinj h)]
        have hsumC : ∑ i : Fin (r - 1), (outN D (cyc i) ∩ H).card = r := by
          refine (sum_congr rfl fun i _ => hci_deg i).trans ?_
          have h1 : (∑ i : Fin (r - 1), if i = a0 then 2 else 1) =
              (∑ _i : Fin (r - 1), 1) + (∑ i : Fin (r - 1), if i = a0 then 1 else 0) := by
            rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => by split_ifs <;> omega
          rw [h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, sum_ite_eq']
          simp only [mem_univ, ↓reduceIte]
          omega
        rw [hsumC]; omega
      -- Therefore `e(B) ≤ 1` and `|SB| ≥ r - 2 ≥ 3 ≥ 2`!
      have hSB_ge2 : 2 ≤ SB.card := by omega
      -- `y` and every `cyc i` (`i ≠ a0`) hit ALL of `B`; `cyc a0` misses a unique `ba ∈ B`!
      have hallB_of_deg1 : ∀ x ∈ H, (outN D x ∩ H).card = 1 → ∀ w ∈ B, D x w := by
        intro x hxH hd1 w hwB
        have hsd := card_sdiff_add_card_inter (outN D x) H
        rw [hreg x, hd1] at hsd
        have heqB : outN D x \ H = B := Finset.eq_of_subset_of_card_le (hout_sub_B x hxH) (by omega)
        exact mem_outN.mp (mem_sdiff.mp (heqB.symm ▸ hwB)).1
      have ha0_miss : ∃ ba ∈ B, ∀ w ∈ B, w ≠ ba → D (cyc a0) w := by
        have hsub := hout_sub_B (cyc a0) (hcycH a0)
        have hsd := card_sdiff_add_card_inter (outN D (cyc a0)) H
        rw [hreg (cyc a0), hci_deg a0] at hsd
        simp only [↓reduceIte] at hsd
        have hdiff_card : (B \ (outN D (cyc a0) \ H)).card = 1 := by
          rw [card_sdiff_of_subset hsub, hBcard]; omega
        obtain ⟨ba, hba_eq⟩ := Finset.card_eq_one.mp hdiff_card
        refine ⟨ba, (mem_sdiff.mp (hba_eq.symm ▸ mem_singleton_self ba)).1, fun w hwB hne => ?_⟩
        by_contra hno
        have hw_in : w ∈ B \ (outN D (cyc a0) \ H) :=
          mem_sdiff.mpr ⟨hwB, fun h => hno (mem_outN.mp (mem_sdiff.mp h).1)⟩
        rw [hba_eq, mem_singleton] at hw_in; exact hne hw_in
      obtain ⟨ba, hbaB, hba_all⟩ := ha0_miss
      have hSB_er : (SB.erase ba).Nonempty := Finset.card_pos.mp (by
        by_cases hm : ba ∈ SB
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega)
      obtain ⟨wStar, hwEr⟩ := hSB_er
      have hwne : wStar ≠ ba := (mem_erase.mp hwEr).1
      have hwS : wStar ∈ SB := (mem_erase.mp hwEr).2
      have hwB : wStar ∈ B := (mem_filter.mp hwS).1
      -- EVERY vertex of `H` points to `wStar`!
      have hH_to_wStar : ∀ x ∈ H, D x wStar := by
        intro x hxH
        rcases mem_insert.mp (hHsplit ▸ hxH) with hxy | hxC
        · exact hxy ▸ hallB_of_deg1 y hyH hy_deg wStar hwB
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hxC
          by_cases hia : i = a0
          · exact hia ▸ hba_all wStar hwB hwne
          · exact hallB_of_deg1 (cyc i) (hcycH i) (by rw [hci_deg i]; simp only [hia, ↓reduceIte]) wStar hwB
      -- Hence for EVERY `i : Fin (r - 1)`, `insert (cyc (next2 i)) (outN D wStar) ⊆ secondOutN D (cyc i)`!
      refine ⟨C, hCsub, by omega, ?_, hC_pred, ?_⟩
      · intro x hxC; obtain ⟨i, _, rfl⟩ := mem_image.mp hxC
        have hx2_N2 : cyc (next2 i) ∈ secondOutN D (cyc i) := by
          refine mem_secondOutN.mpr ⟨hne_02 i, ?_, cyc (next1 i), hcycD i, hnext1_next1 i ▸ hcycD (next1 i)⟩
          intro h2
          exact add_mod_ne_add_mod i.2 (by omega : 2 < r - 1) (by omega : 1 < r - 1) (by omega)
            (congrArg Fin.val (hC_chordless i (next2 i) h2))
        have hx2_not_wO : cyc (next2 i) ∉ outN D wStar := fun h =>
          isQFree_asymm (le_refl 2) hf2 (hH_to_wStar (cyc (next2 i)) (hcycH _)) (mem_outN.mp h)
        have hwO_sub : outN D wStar ⊆ secondOutN D (cyc i) := by
          intro z hzO
          refine mem_secondOutN.mpr ⟨?_, ?_, wStar, hH_to_wStar (cyc i) (hcycH i), mem_outN.mp hzO⟩
          · rintro rfl; exact isQFree_asymm (le_refl 2) hf2 (hH_to_wStar (cyc i) (hcycH i)) (mem_outN.mp hzO)
          · intro hiz
            by_cases hzH : z ∈ H
            · exact isQFree_asymm (le_refl 2) hf2 (hH_to_wStar z hzH) (mem_outN.mp hzO)
            · have hzB : z ∈ B := hout_sub_B (cyc i) (hcycH i) (mem_sdiff.mpr ⟨mem_outN.mpr hiz, hzH⟩)
              have : z ∈ outN D wStar ∩ B := mem_inter.mpr ⟨hzO, hzB⟩
              rw [(mem_filter.mp hwS).2] at this; exact Finset.notMem_empty z this
        have hcard := card_le_card (insert_subset hx2_N2 hwO_sub)
        rw [card_insert_of_notMem hx2_not_wO, hreg wStar] at hcard
        omega
      · intro x hxC; obtain ⟨i, _, rfl⟩ := mem_image.mp hxC
        refine hacyc_outN (Finset.card_pos.mp (by omega)) (cyc i) (hcycH i)
          (by rw [hci_deg i]; split_ifs <;> omega) (fun w hwB z hzIH hwz => ?_)
        rcases mem_insert.mp (hHsplit ▸ (mem_inter.mp hzIH).2) with hzy | hzC
        · exact isQFree_asymm (le_refl 2) hf2 (hallB_of_deg1 y hyH hy_deg w hwB) (hzy ▸ hwz)
        · obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
          by_cases hja : j = a0
          · subst hja
            by_cases hwb : w = ba
            · exact isQFree_no_tri hf3 ha0y (hallB_of_deg1 y hyH hy_deg w hwB) hwz
            · exact isQFree_asymm (le_refl 2) hf2 (hba_all w hwB hwb) hwz
          · exact isQFree_asymm (le_refl 2) hf2
              (hallB_of_deg1 (cyc j) (hcycH j) (by rw [hci_deg j]; simp only [hja, ↓reduceIte]) w hwB) hwz
    · -- **CASE B1: NO arc from `C` to `y`!**
      -- Every `cyc i` has `outN D (cyc i) ∩ H = {cyc (next1 i)}`, so `C → B` is complete!
      -- And `y` sends `r - |outN D y ∩ C| ≥ 1` arcs into `B` (since `|outN D y ∩ H| ≤ |C| = r - 1`)!
      push Not at hC_to_y
      have hC_to_B : ∀ i : Fin (r - 1), ∀ w ∈ B, D (cyc i) w := by
        intro i w hwB
        have hdeg1 : (outN D (cyc i) ∩ H).card = 1 := by
          have hset : outN D (cyc i) ∩ H = {cyc (next1 i)} := by
            ext z; simp only [mem_inter, mem_outN, mem_singleton]
            constructor
            · rintro ⟨hiz, hzH⟩
              rcases mem_insert.mp (hHsplit ▸ hzH) with hzy | hzC
              · exact absurd (hzy ▸ hiz) (hC_to_y i)
              · obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
                exact congrArg cyc (hC_chordless i j hiz)
            · rintro rfl; exact ⟨hcycD i, hcycH _⟩
          rw [hset, card_singleton]
        have hsd := card_sdiff_add_card_inter (outN D (cyc i)) H
        rw [hreg (cyc i), hdeg1] at hsd
        have heqB : outN D (cyc i) \ H = B := Finset.eq_of_subset_of_card_le (hout_sub_B (cyc i) (hcycH i)) (by omega)
        exact mem_outN.mp (mem_sdiff.mp (heqB.symm ▸ hwB)).1
      -- `y` hits some `w0 ∈ B`!
      have hyB_ne : (outN D y \ H).Nonempty := by
        have hsub : outN D y ∩ H ⊆ C := fun z hz => by
          rcases mem_insert.mp (hHsplit ▸ (mem_inter.mp hz).2) with hzy | hzC
          · have hyz : D y z := mem_outN.mp (mem_inter.mp hz).1
            rw [hzy] at hyz
            exact absurd hyz (isQFree_irrefl (by omega) hf2 y)
          · exact hzC
        have hle : (outN D y ∩ H).card ≤ r - 1 := (card_le_card hsub).trans (by omega)
        have hsd := card_sdiff_add_card_inter (outN D y) H
        rw [hreg y] at hsd
        exact Finset.card_pos.mp (by omega)
      obtain ⟨w0, hw0⟩ := hyB_ne
      have hw0B : w0 ∈ B := hout_sub_B y hyH hw0
      have hyw0 : D y w0 := mem_outN.mp (mem_sdiff.mp hw0).1
      -- `w0` receives ALL `r` arcs from `H`, so `inN D w0 = H`, hence `inN D w0 ∩ B = ∅`!
      have hw0_noinB : ∀ w ∈ B, ¬ D w w0 := by
        intro w hwB hww0
        have hHsub : H ⊆ inN D w0 := fun x hxH => by
          rcases mem_insert.mp (hHsplit ▸ hxH) with hxy | hxC
          · exact hxy ▸ mem_inN.mpr hyw0
          · obtain ⟨i, _, rfl⟩ := mem_image.mp hxC; exact mem_inN.mpr (hC_to_B i w0 hw0B)
        have hHeq : H = inN D w0 := Finset.eq_of_subset_of_card_le hHsub (by rw [hin w0, hHcard])
        have hwH : w ∈ H := hHeq.symm ▸ mem_inN.mpr hww0
        exact (mem_secondOutN.mp hwB).2.1 (mem_outN.mp hwH)
      -- If `outN D w0 ∩ B = ∅`, then `w0` itself is a sink of `B`; otherwise `B.erase w0` has size `r - 2`
      -- and its sink `w*` cannot hit `w0` (by `hw0_noinB`), so `w*` is a sink of `B`!
      have hSB_ne : SB.Nonempty := by
        by_cases hw0_sink : outN D w0 ∩ B = ∅
        · exact ⟨w0, mem_filter.mpr ⟨hw0B, hw0_sink⟩⟩
        · have her_card : (B.erase w0).card = r - 2 := by rw [card_erase_of_mem hw0B, hBcard]; omega
          obtain ⟨wStar, hwEr, hwSink⟩ :=
            exists_sink_of_isQFree_card_le hf (S := B.erase w0) (Finset.card_pos.mp (by omega)) (by omega)
          have hwB : wStar ∈ B := (mem_erase.mp hwEr).2
          refine ⟨wStar, mem_filter.mpr ⟨hwB, ?_⟩⟩
          ext z; simp only [mem_inter, mem_outN, Finset.notMem_empty, iff_false, not_and]
          intro hwz hzB
          by_cases hzw0 : z = w0
          · exact hw0_noinB wStar hwB (hzw0 ▸ hwz)
          · have : z ∈ outN D wStar ∩ B.erase w0 :=
              mem_inter.mpr ⟨mem_outN.mpr hwz, mem_erase.mpr ⟨hzw0, hzB⟩⟩
            rw [hwSink] at this; exact Finset.notMem_empty z this
      obtain ⟨wStar, hwS⟩ := hSB_ne
      have hwB : wStar ∈ B := (mem_filter.mp hwS).1
      -- Every `cyc i` hits `wStar`, and `outN D wStar` is disjoint from `C ∪ B`, so `insert (cyc (next2 i)) (outN D wStar) ⊆ secondOutN D (cyc i)`!
      refine ⟨C, hCsub, by omega, ?_, hC_pred, ?_⟩
      · intro x hxC; obtain ⟨i, _, rfl⟩ := mem_image.mp hxC
        have hx2_N2 : cyc (next2 i) ∈ secondOutN D (cyc i) := by
          refine mem_secondOutN.mpr ⟨hne_02 i, ?_, cyc (next1 i), hcycD i, hnext1_next1 i ▸ hcycD (next1 i)⟩
          intro h2
          exact add_mod_ne_add_mod i.2 (by omega : 2 < r - 1) (by omega : 1 < r - 1) (by omega)
            (congrArg Fin.val (hC_chordless i (next2 i) h2))
        have hx2_not_wO : cyc (next2 i) ∉ outN D wStar := fun h =>
          isQFree_asymm (le_refl 2) hf2 (hC_to_B (next2 i) wStar hwB) (mem_outN.mp h)
        have hwO_sub : outN D wStar ⊆ secondOutN D (cyc i) := by
          intro z hzO
          refine mem_secondOutN.mpr ⟨?_, ?_, wStar, hC_to_B i wStar hwB, mem_outN.mp hzO⟩
          · rintro rfl; exact isQFree_asymm (le_refl 2) hf2 (hC_to_B i wStar hwB) (mem_outN.mp hzO)
          · intro hiz
            by_cases hzH : z ∈ H
            · rcases mem_insert.mp (hHsplit ▸ hzH) with hzy | hzC
              · exact hC_to_y i (hzy ▸ hiz)
              · obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
                exact isQFree_asymm (le_refl 2) hf2 (hC_to_B j wStar hwB) (mem_outN.mp hzO)
            · have hzB : z ∈ B := hout_sub_B (cyc i) (hcycH i) (mem_sdiff.mpr ⟨mem_outN.mpr hiz, hzH⟩)
              have : z ∈ outN D wStar ∩ B := mem_inter.mpr ⟨hzO, hzB⟩
              rw [(mem_filter.mp hwS).2] at this; exact Finset.notMem_empty z this
        have hcard := card_le_card (insert_subset hx2_N2 hwO_sub)
        rw [card_insert_of_notMem hx2_not_wO, hreg wStar] at hcard
        omega
      · intro x hxC; obtain ⟨i, _, rfl⟩ := mem_image.mp hxC
        have hset1 : outN D (cyc i) ∩ H = {cyc (next1 i)} := by
          ext z; simp only [mem_inter, mem_outN, mem_singleton]
          constructor
          · rintro ⟨hiz, hzH⟩
            rcases mem_insert.mp (hHsplit ▸ hzH) with hzy | hzC
            · exact absurd (hzy ▸ hiz) (hC_to_y i)
            · obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
              exact congrArg cyc (hC_chordless i j hiz)
          · rintro rfl; exact ⟨hcycD i, hcycH _⟩
        refine hacyc_outN ⟨wStar, hwS⟩ (cyc i) (hcycH i) (by rw [hset1, card_singleton]; omega)
          (fun w hwB z hzIH hwz => ?_)
        rw [hset1, mem_singleton] at hzIH
        exact isQFree_asymm (le_refl 2) hf2 (hC_to_B (next1 i) w hwB) (hzIH ▸ hwz)

/-- **FLAGSHIP ALL-`r` GIRTH `≥ r - 1` (`r ≥ 5`) CLOSURE OF `MF-1` AND SULLIVAN CONJECTURE 6.15
(`thm:girth-r-minus-1`(iii), INCLUDING ALL `5`-REGULAR `3`-FREE DIGRAPHS!):**
For every `r ≥ 5`, every finite `r`-regular digraph `D` of directed girth at least `r - 1`
satisfies `MF-(1/(r - 1))`, full `MF1 D`, and Sullivan Conjecture 6.15 (`EulerianTargetA D`). -/
theorem mf1_of_regular_girth_ge_sub_one {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hr : 5 ≤ r)
    (hf : IsQFree D (r - 2)) (hreg : IsOutRegular D r) (hin : ∀ v, (inN D v).card = r) :
    MF1 D := by
  have hmin : ∀ u : V, r - 1 ≤ (secondOutN D u).card :=
    fun u => girth_r_minus_1_min_secondOutN (by omega) hf hreg u
  let Vbad : Finset V := univ.filter fun u => (secondOutN D u).card = r - 1
  -- For every `u ∈ Vbad`, choose its surplus cycle `C u ⊆ outN D u`!
  have hC_ex : ∀ u : V, ∃ C : Finset V,
      u ∈ Vbad → C ⊆ outN D u ∧ r - 1 ≤ C.card ∧
        (∀ x ∈ C, r + 1 ≤ (secondOutN D x).card) ∧ (∀ x ∈ C, (inN D x ∩ C).Nonempty) := by
    intro u
    by_cases hu : u ∈ Vbad
    · obtain ⟨C, h1, h2, h3, h4, _⟩ := girth_r_minus_1_cycle_surplus hr hf hreg hin (mem_filter.mp hu).2
      exact ⟨C, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨∅, fun h => absurd h hu⟩
  choose C hC using hC_ex
  -- Define explicit charge-relay flow `f u v := 1 / |C u|` iff `u ∈ Vbad ∧ v ∈ C u`!
  let f : V → V → ℝ := fun u v =>
    if u ∈ Vbad ∧ v ∈ C u then (1 : ℝ) / ((C u).card : ℝ) else 0
  have hf_nn : ∀ u v, 0 ≤ f u v := fun u v => by
    dsimp only [f]; split_ifs <;> positivity
  have hf_le : ∀ u v, f u v ≤ if D u v then (1 : ℝ) else 0 := by
    intro u v
    dsimp only [f]
    split_ifs with h huv
    · obtain ⟨huB, hvC⟩ := h
      have hge := (hC u huB).2.1
      have hpos : (0 : ℝ) < ((C u).card : ℝ) := by exact_mod_cast (by omega : 0 < (C u).card)
      rw [div_le_one hpos]
      exact_mod_cast (by omega : 1 ≤ (C u).card)
    · obtain ⟨huB, hvC⟩ := h
      exact absurd (mem_outN.mp ((hC u huB).1 hvC)) huv
    · exact zero_le_one
    · exact le_refl 0
  -- Pointwise balance: `∀ v, (r : ℝ) - |N₂⁺(v)| ≤ (∑ w, f v w) - (∑ u, f u v)`!
  have hbal : ∀ v : V,
      ((r : ℝ) - ((secondOutN D v).card : ℝ)) ≤ (∑ w, f v w) - (∑ u, f u v) := by
    intro v
    by_cases hvB : v ∈ Vbad
    · -- `v ∈ Vbad`: outflow = 1, inflow = 0, `r - |N₂⁺(v)| = 1`!
      have hcard_pos : (0 : ℝ) < ((C v).card : ℝ) := by
        have := (hC v hvB).2.1; exact_mod_cast (by omega : 0 < (C v).card)
      have hout : (∑ w, f v w) = 1 := by
        dsimp only [f]
        have h1 : (∑ w, if v ∈ Vbad ∧ w ∈ C v then (1 : ℝ) / ((C v).card : ℝ) else 0) =
            ∑ w ∈ C v, (1 : ℝ) / ((C v).card : ℝ) := by
          rw [← sum_filter]; congr 1; ext w; simp [hvB]
        rw [h1, sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']
      have hin0 : (∑ u, f u v) = 0 := by
        refine sum_eq_zero fun u _ => ?_
        dsimp only [f]
        split_ifs with h
        · have hge := (hC u h.1).2.2.1 v h.2
          have hv_eq := (mem_filter.mp hvB).2
          omega
        · rfl
      have hv_eq : ((secondOutN D v).card : ℝ) = (r : ℝ) - 1 := by
        have h1 := (mem_filter.mp hvB).2
        have h2 : (secondOutN D v).card + 1 = r := by omega
        have h3 : ((secondOutN D v).card : ℝ) + 1 = (r : ℝ) := by exact_mod_cast h2
        linarith
      linarith
    · -- `v ∉ Vbad`: outflow = 0!
      have hout0 : (∑ w, f v w) = 0 := sum_eq_zero fun w _ => by simp [f, hvB]
      by_cases hhit : ∃ u ∈ Vbad, v ∈ C u
      · -- `v` receives positive charge → `|N₂⁺(v)| ≥ r + 1` and `v` has a predecessor `v⁻ ∉ Vbad`,
        -- so `|inN D v ∩ Vbad| ≤ r - 1` and total inflow `≤ (r - 1) * (1 / (r - 1)) = 1`!
        obtain ⟨u₀, hu₀B, hvC₀⟩ := hhit
        have hvN2 : r + 1 ≤ (secondOutN D v).card := (hC u₀ hu₀B).2.2.1 v hvC₀
        obtain ⟨vpred, hvpred⟩ := (hC u₀ hu₀B).2.2.2 v hvC₀
        have hvpred_in : vpred ∈ inN D v := (mem_inter.mp hvpred).1
        have hvpred_notB : vpred ∉ Vbad := fun hb => by
          have hge := (hC u₀ hu₀B).2.2.1 vpred (mem_inter.mp hvpred).2
          have heq := (mem_filter.mp hb).2
          omega
        have hin_le : (∑ u, f u v) ≤ 1 := by
          have hsub : univ.filter (fun u => u ∈ Vbad ∧ v ∈ C u) ⊆ (inN D v).erase vpred := by
            intro u hu
            obtain ⟨huB, hvC⟩ := (mem_filter.mp hu).2
            refine mem_erase.mpr ⟨fun heq => hvpred_notB (heq ▸ huB),
              mem_inN.mpr (mem_outN.mp ((hC u huB).1 hvC))⟩
          have hcard_er : (univ.filter (fun u => u ∈ Vbad ∧ v ∈ C u)).card ≤ r - 1 := by
            have h1 := card_le_card hsub
            rw [card_erase_of_mem hvpred_in, hin v] at h1
            exact h1
          have hrm1p : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
          have hpt : ∀ u, f u v ≤ if u ∈ Vbad ∧ v ∈ C u then (1 : ℝ) / ((r - 1 : ℕ) : ℝ) else 0 := by
            intro u; dsimp only [f]
            split_ifs with h
            · have hge : ((r - 1 : ℕ) : ℝ) ≤ ((C u).card : ℝ) := by exact_mod_cast (hC u h.1).2.1
              exact one_div_le_one_div_of_le hrm1p hge
            · exact le_refl 0
          calc
            ∑ u, f u v ≤ ∑ u, if u ∈ Vbad ∧ v ∈ C u then (1 : ℝ) / ((r - 1 : ℕ) : ℝ) else 0 :=
              sum_le_sum fun u _ => hpt u
            _ = ((univ.filter fun u => u ∈ Vbad ∧ v ∈ C u).card : ℝ) * ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) := by
              rw [← sum_filter, sum_const, nsmul_eq_mul]
            _ ≤ ((r - 1 : ℕ) : ℝ) * ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_er) (by positivity)
            _ = 1 := mul_one_div_cancel hrm1p.ne'
        have hvN2R : (r : ℝ) + 1 ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast hvN2
        linarith
      · -- `v` receives zero charge and `|N₂⁺(v)| ≥ r`!
        push Not at hhit
        have hin0 : (∑ u, f u v) = 0 := sum_eq_zero fun u _ => by
          dsimp only [f]; split_ifs with h
          · exact absurd h.2 (hhit u h.1)
          · rfl
        have hvN2 : r ≤ (secondOutN D v).card := by
          have h1 := hmin v
          have hne : (secondOutN D v).card ≠ r - 1 := fun heq => hvB (mem_filter.mpr ⟨mem_univ v, heq⟩)
          omega
        have hvN2R : (r : ℝ) ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast hvN2
        linarith
  -- Sum `hbal` over ANY `U : Finset V` to get `MF1 D`!
  intro U
  have hsum := sum_le_sum fun v (_ : v ∈ U) => hbal v
  rw [sum_sub_distrib, sum_sub_distrib] at hsum
  have hcut : (∑ v ∈ U, ∑ w, f v w) - (∑ v ∈ U, ∑ u, f u v) ≤
      ∑ v ∈ U, ((outN D v \ U).card : ℝ) := by
    have hsp1 : (∑ v ∈ U, ∑ w, f v w) =
        (∑ v ∈ U, ∑ w ∈ U, f v w) + (∑ v ∈ U, ∑ w ∈ univ \ U, f v w) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => ?_
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ U)]
    have hsp2 : (∑ v ∈ U, ∑ u, f u v) =
        (∑ v ∈ U, ∑ u ∈ U, f u v) + (∑ v ∈ U, ∑ u ∈ univ \ U, f u v) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => ?_
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ U)]
    have hcn : (∑ v ∈ U, ∑ w ∈ U, f v w) = (∑ v ∈ U, ∑ u ∈ U, f u v) := sum_comm
    have hnn : 0 ≤ ∑ v ∈ U, ∑ u ∈ univ \ U, f u v :=
      sum_nonneg fun v _ => sum_nonneg fun u _ => hf_nn u v
    have hle : (∑ v ∈ U, ∑ w ∈ univ \ U, f v w) ≤ ∑ v ∈ U, ((outN D v \ U).card : ℝ) := by
      refine sum_le_sum fun v _ => ?_
      calc
        ∑ w ∈ univ \ U, f v w ≤ ∑ w ∈ univ \ U, (if D v w then (1 : ℝ) else 0) :=
          sum_le_sum fun w _ => hf_le v w
        _ = ((outN D v \ U).card : ℝ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext w; simp [mem_sdiff, mem_outN, and_comm]
    linarith
  have hdegU : (∑ v ∈ U, ((outN D v \ U).card : ℝ)) + (∑ v ∈ U, ((outN D v ∩ U).card : ℝ)) =
      ∑ _v ∈ U, (r : ℝ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have hnat := card_sdiff_add_card_inter (outN D v) U
    rw [hreg v] at hnat
    exact_mod_cast hnat
  have hreal : (∑ u ∈ U, ((outN D u ∩ U).card : ℝ)) ≤ ∑ u ∈ U, ((secondOutN D u).card : ℝ) := by
    linarith
  exact_mod_cast hreal

/-- **Sullivan Conjecture 6.15 for ALL `r`-Regular Girth `≥ r - 1` Digraphs (`r ≥ 5`,
in particular ALL `5`-Regular `3`-Free Digraphs!):** -/
theorem eulerianTargetA_of_regular_girth_ge_sub_one {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} (hr : 5 ≤ r) (hf : IsQFree D (r - 2)) (hreg : IsOutRegular D r)
    (hin : ∀ v, (inN D v).card = r) :
    EulerianTargetA D :=
  eulerianTargetA_of_mf1 (mf1_of_regular_girth_ge_sub_one hr hf hreg hin)

/-! ## Section 5.10: All-`r` Non-Regular Girth `≥ r - 1` (`r ≥ 5`) Tight-Ring Multi-Hop Relay
    (`thm:nonreg-girth-r-minus-1` & `cor:ch3-r5`): Weighted `MF-(1/(r - 1))`, `WMF-1`, `TargetB`,
    `TargetC`, and Standalone Computer-Free Full Literal `CH(3)` for ALL `r ≤ 5`! -/

/-- A tight `(r - 1)`-ring `(C, B)`: `C` induces a directed `(r - 1)`-cycle `(v_0 → ... → v_{r-2} → v_0)`
disjoint from `B` (`|B| = r - 1`) such that `outN D (v_i) = {v_{i+1}} ⊔ B` for every `i`. -/
def IsTightRing (D : V → V → Prop) [DecidableRel D] (r : ℕ) (C B : Finset V) : Prop :=
  C.card = r - 1 ∧ B.card = r - 1 ∧ Disjoint C B ∧
  ∃ cyc : Fin (r - 1) → V, Function.Injective cyc ∧ univ.image cyc = C ∧
    ∀ i : Fin (r - 1),
      outN D (cyc i) = insert (cyc ⟨(i.1 + 1) % (r - 1), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩) B

/-- Membership in the union `K` of all tight `(r - 1)`-rings of `D`. -/
def InTightRing (D : V → V → Prop) [DecidableRel D] (r : ℕ) (v : V) : Prop :=
  ∃ C B : Finset V, IsTightRing D r C B ∧ v ∈ C

/-- In any `(r - 2)`-free digraph (`r ≥ 5`), every `(r - 1)`-set `B` and every `b ∈ B` admits
a vertex `w ∈ B.erase b` with at most `1` out-neighbor inside `B` (namely at most `b`), hence
`|outN D w \ B| ≥ r - 1` when `D` is `r`-out-regular. -/
private lemma girth_r_minus_1_exists_avoiding_deg_le_one {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} (hr : 5 ≤ r) (hf : IsQFree D (r - 2)) (hreg : IsOutRegular D r)
    {B : Finset V} (hBcard : B.card = r - 1) {b : V} (hbB : b ∈ B) :
    ∃ w ∈ B, w ≠ b ∧ r - 1 ≤ (outN D w \ B).card := by
  have her_card : (B.erase b).card = r - 2 := by rw [card_erase_of_mem hbB, hBcard]; omega
  obtain ⟨w, hwEr, hwSink⟩ :=
    exists_sink_of_isQFree_card_le hf (S := B.erase b) (Finset.card_pos.mp (by omega)) (by omega)
  have hne : w ≠ b := (mem_erase.mp hwEr).1
  have hwB : w ∈ B := (mem_erase.mp hwEr).2
  have hsub : outN D w ∩ B ⊆ {b} := by
    intro z hz
    rw [mem_singleton]
    by_contra hzb
    have : z ∈ outN D w ∩ B.erase b :=
      mem_inter.mpr ⟨(mem_inter.mp hz).1, mem_erase.mpr ⟨hzb, (mem_inter.mp hz).2⟩⟩
    rw [hwSink] at this
    exact Finset.notMem_empty z this
  have hle1 : (outN D w ∩ B).card ≤ 1 := (card_le_card hsub).trans (by simp)
  have hsd := card_sdiff_add_card_inter (outN D w) B
  rw [hreg w] at hsd
  exact ⟨w, hwB, hne, by omega⟩

/-- Shared tail lemma for tight `(r - 1)`-rings and non-regular `Vbad` cycles:
if `x` satisfies `outN D x = insert x1 B` with `|B| = r - 1`, `x1 ∉ B`, a vertex `x2 ∈ secondOutN D x`
that is not reached from `B`, and `B` sends no arcs into `{x, x1, x2}`, then `r ≤ |N₂⁺(x)|`,
and equality `|N₂⁺(x)| = r` forces every `w ∈ B` to satisfy `InTightRing D r w`! -/
private lemma girth_r_minus_1_tail_tightRing {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} (hr : 5 ≤ r) (hf : IsQFree D (r - 2)) (hreg : IsOutRegular D r)
    {B : Finset V} (hBcard : B.card = r - 1) {x x1 x2 : V}
    (hout : outN D x = insert x1 B) (hx2N2 : x2 ∈ secondOutN D x)
    (hnoBx : ∀ w ∈ B, ¬ D w x) (hnoBx1 : ∀ w ∈ B, ¬ D w x1) (hnoBx2 : ∀ w ∈ B, ¬ D w x2) :
    r ≤ (secondOutN D x).card ∧
      ((secondOutN D x).card = r → ∀ w ∈ B, InTightRing D r w) := by
  let B' : Finset V := B.biUnion fun w => outN D w \ B
  have hx2_not_B' : x2 ∉ B' := by
    intro hmem
    obtain ⟨w, hwB, hwx2⟩ := mem_biUnion.mp hmem
    exact hnoBx2 w hwB (mem_outN.mp (mem_sdiff.mp hwx2).1)
  have hB'_sub_N2 : B' ⊆ secondOutN D x := by
    intro z hz
    obtain ⟨w, hwB, hwz⟩ := mem_biUnion.mp hz
    have hDwx : D x w := mem_outN.mp (hout.symm ▸ mem_insert_of_mem hwB)
    have hDwz : D w z := mem_outN.mp (mem_sdiff.mp hwz).1
    have hznotB : z ∉ B := (mem_sdiff.mp hwz).2
    refine mem_secondOutN.mpr ⟨?_, ?_, w, hDwx, hDwz⟩
    · rintro rfl; exact hnoBx w hwB hDwz
    · intro hxz
      have hzins : z ∈ insert x1 B := hout ▸ mem_outN.mpr hxz
      rcases mem_insert.mp hzins with rfl | hzB
      · exact hnoBx1 w hwB hDwz
      · exact hznotB hzB
  have hcard_N2 : 1 + B'.card ≤ (secondOutN D x).card := by
    have h1 := card_le_card (insert_subset hx2N2 hB'_sub_N2)
    rw [card_insert_of_notMem hx2_not_B'] at h1
    omega
  by_cases hsink : ∃ wStar ∈ B, outN D wStar ∩ B = ∅
  · obtain ⟨wStar, hwB, hw0⟩ := hsink
    have hsub : outN D wStar ⊆ B' := fun z hz => by
      refine mem_biUnion.mpr ⟨wStar, hwB, mem_sdiff.mpr ⟨hz, fun hzB => ?_⟩⟩
      have : z ∈ outN D wStar ∩ B := mem_inter.mpr ⟨hz, hzB⟩
      rw [hw0] at this; exact Finset.notMem_empty z this
    have hle : r ≤ B'.card := by rw [← hreg wStar]; exact card_le_card hsub
    exact ⟨by omega, fun heq => by omega⟩
  · push Not at hsink
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨L, cycB, hLge, hLle, hinjB, hcycB_mem, hcycB_D, hchordB⟩ :=
      exists_min_cycle_in_noSink hf hBne hsink
    have hLeq : L = r - 1 := by omega
    subst hLeq
    have hBeq : univ.image cycB = B :=
      Finset.eq_of_subset_of_card_le
        (fun z hz => by obtain ⟨j, _, rfl⟩ := mem_image.mp hz; exact hcycB_mem j)
        (by rw [card_image_of_injective _ hinjB, card_univ, Fintype.card_fin, hBcard])
    let nextB : Fin (r - 1) → Fin (r - 1) :=
      fun j => ⟨(j.1 + 1) % (r - 1), Nat.mod_lt _ (by omega)⟩
    have hB_chordless : ∀ j k : Fin (r - 1), D (cycB j) (cycB k) → k = nextB j := by
      intro j k hjk
      rcases hchordB j k hjk with hge | hnext
      · have hmod_lt : (j.1 + (r - 1) - k.1) % (r - 1) < r - 1 := Nat.mod_lt _ (by omega)
        have hmod_eq : (j.1 + (r - 1) - k.1) % (r - 1) = (r - 1) - 1 := by omega
        exact Fin.ext ((mod_sub_eq_iff j.2 k.2 (by omega) (by omega)).mp hmod_eq)
      · exact Fin.ext hnext
    have hB_inter : ∀ j : Fin (r - 1), outN D (cycB j) ∩ B = {cycB (nextB j)} := by
      intro j; ext z; simp only [mem_inter, mem_outN, mem_singleton]
      constructor
      · rintro ⟨hjz, hzB⟩
        rw [← hBeq] at hzB; obtain ⟨k, _, rfl⟩ := mem_image.mp hzB
        exact congrArg cycB (hB_chordless j k hjz)
      · rintro rfl; exact ⟨hcycB_D j, hcycB_mem _⟩
    have hB_sdiff_card : ∀ j : Fin (r - 1), (outN D (cycB j) \ B).card = r - 1 := by
      intro j
      have hsd := card_sdiff_add_card_inter (outN D (cycB j)) B
      rw [hreg (cycB j), hB_inter j, card_singleton] at hsd
      omega
    have hB'_ge : r - 1 ≤ B'.card := by
      let j0 : Fin (r - 1) := ⟨0, by omega⟩
      have hsub : outN D (cycB j0) \ B ⊆ B' :=
        fun z hz => mem_biUnion.mpr ⟨cycB j0, hcycB_mem j0, hz⟩
      have := card_le_card hsub
      rw [hB_sdiff_card j0] at this
      exact this
    refine ⟨by omega, fun hEq w hwB => ?_⟩
    have hB'_card : B'.card = r - 1 := by omega
    have hdisjBB' : Disjoint B B' := by
      rw [Finset.disjoint_left]
      intro z hzB hzB'
      obtain ⟨w', _, hw'z⟩ := mem_biUnion.mp hzB'
      exact (mem_sdiff.mp hw'z).2 hzB
    have hringB : IsTightRing D r B B' := by
      refine ⟨hBcard, hB'_card, hdisjBB', cycB, hinjB, hBeq, fun j => ?_⟩
      have hsub : outN D (cycB j) \ B ⊆ B' :=
        fun z hz => mem_biUnion.mpr ⟨cycB j, hcycB_mem j, hz⟩
      have hsdiff_eq : outN D (cycB j) \ B = B' :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hB_sdiff_card j, hB'_card])
      ext z
      rw [mem_insert, ← hsdiff_eq]
      constructor
      · intro hzO
        by_cases hzB : z ∈ B
        · left
          have : z ∈ outN D (cycB j) ∩ B := mem_inter.mpr ⟨hzO, hzB⟩
          rw [hB_inter j, mem_singleton] at this
          exact this
        · exact Or.inr (mem_sdiff.mpr ⟨hzO, hzB⟩)
      · rintro (rfl | hzS)
        · exact mem_outN.mpr (hcycB_D j)
        · exact (mem_sdiff.mp hzS).1
    exact ⟨B, B', hringB, hwB⟩

/-- **Step 1 (Self-Closure of Tight `(r - 1)`-Rings, `thm:nonreg-girth-r-minus-1` Step 1):**
Every vertex `v` in a tight `(r - 1)`-ring satisfies `|N₂⁺(v)| ≥ r`, has a successor in a tight
`(r - 1)`-ring, and whenever `|N₂⁺(v)| = r`, EVERY out-neighbor of `v` lies in a tight `(r - 1)`-ring! -/
private lemma girth_r_minus_1_tightRing_self_closure {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} (hr : 5 ≤ r) (hf : IsQFree D (r - 2)) (hreg : IsOutRegular D r)
    {v : V} (hvK : InTightRing D r v) :
    r ≤ (secondOutN D v).card ∧
      (∃ v' ∈ outN D v, InTightRing D r v') ∧
      ((secondOutN D v).card = r → ∀ w ∈ outN D v, InTightRing D r w) := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  obtain ⟨C, B, ⟨hCcard, hBcard, hdisjCB, cyc, hinj, hCeq, hout⟩, hvC⟩ := hvK
  rw [← hCeq] at hvC
  obtain ⟨i, _, rfl⟩ := mem_image.mp hvC
  let next1 : Fin (r - 1) → Fin (r - 1) := fun j => ⟨(j.1 + 1) % (r - 1), Nat.mod_lt _ (by omega)⟩
  let next2 : Fin (r - 1) → Fin (r - 1) := fun j => ⟨(j.1 + 2) % (r - 1), Nat.mod_lt _ (by omega)⟩
  have hnext1_next1 : next1 (next1 i) = next2 i := by
    apply Fin.ext; dsimp only [next1, next2]; rw [mod_add_mod_left]
  have hcycC : ∀ j, cyc j ∈ C := fun j => hCeq ▸ mem_image.mpr ⟨j, mem_univ _, rfl⟩
  have hD_step : ∀ j, D (cyc j) (cyc (next1 j)) := fun j =>
    mem_outN.mp ((hout j).symm ▸ mem_insert_self _ _)
  have hC_to_B : ∀ j, ∀ w ∈ B, D (cyc j) w := fun j w hwB =>
    mem_outN.mp ((hout j).symm ▸ mem_insert_of_mem hwB)
  have hnoB_to_C : ∀ w ∈ B, ∀ j, ¬ D w (cyc j) := fun w hwB j hdw =>
    isQFree_asymm (le_refl 2) hf2 (hC_to_B j w hwB) hdw
  have hx2_N2 : cyc (next2 i) ∈ secondOutN D (cyc i) := by
    refine mem_secondOutN.mpr ⟨?_, ?_, cyc (next1 i), hD_step i, hnext1_next1 ▸ hD_step (next1 i)⟩
    · intro heq
      have hv : (i.1 + 2) % (r - 1) = (i.1 + 0) % (r - 1) := by
        rw [add_zero, Nat.mod_eq_of_lt i.2]; exact congrArg Fin.val (hinj heq)
      exact add_mod_ne_add_mod i.2 (by omega) (by omega) (by omega) hv
    · intro h2
      have hmem : cyc (next2 i) ∈ insert (cyc (next1 i)) B := hout i ▸ mem_outN.mpr h2
      rcases mem_insert.mp hmem with h12 | hB
      · exact add_mod_ne_add_mod i.2 (by omega : 2 < r - 1) (by omega : 1 < r - 1) (by omega)
          (congrArg Fin.val (hinj h12))
      · exact Finset.disjoint_left.mp hdisjCB (hcycC (next2 i)) hB
  obtain ⟨hge, hcloseB⟩ := girth_r_minus_1_tail_tightRing hr hf hreg hBcard (hout i) hx2_N2
    (fun w hw => hnoB_to_C w hw i)
    (fun w hw => hnoB_to_C w hw (next1 i))
    (fun w hw => hnoB_to_C w hw (next2 i))
  refine ⟨hge, ⟨cyc (next1 i), mem_outN.mpr (hD_step i), C, B, ⟨hCcard, hBcard, hdisjCB, cyc, hinj, hCeq, hout⟩,
    hcycC (next1 i)⟩, fun hEq w hwO => ?_⟩
  rw [hout i] at hwO
  rcases mem_insert.mp hwO with rfl | hwB
  · exact ⟨C, B, ⟨hCcard, hBcard, hdisjCB, cyc, hinj, hCeq, hout⟩, hcycC (next1 i)⟩
  · exact hcloseB hEq w hwB

/-- **Step 2 (Zero-In-Regularity `Vbad` Cycle Assignment, `thm:nonreg-girth-r-minus-1` Step 2):**
On ANY finite `r`-out-regular digraph (`r ≥ 5`, ZERO in-regularity assumed!) with `IsQFree D (r - 2)`,
every vertex `u` with `|N₂⁺(u)| = r - 1` has a cycle `C ⊆ outN D u` of size `≥ r - 1` such that
every `x ∈ C` has `|N₂⁺(x)| ≥ r`, has a cycle successor in `C`, and whenever `|N₂⁺(x)| = r`,
every out-neighbor of `x` lies in `C ∪ K`! -/
private lemma girth_r_minus_1_nonreg_vbad_cycle {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} (hr : 5 ≤ r) (hf : IsQFree D (r - 2)) (hreg : IsOutRegular D r)
    {u : V} (hbad : (secondOutN D u).card = r - 1) :
    ∃ C : Finset V, C ⊆ outN D u ∧ r - 1 ≤ C.card ∧
      (∀ x ∈ C, r ≤ (secondOutN D x).card) ∧
      (∀ x ∈ C, (outN D x ∩ C).Nonempty) ∧
      (∀ x ∈ C, (secondOutN D x).card = r → ∀ w ∈ outN D x, w ∈ C ∨ InTightRing D r w) := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  have hf3 : IsQFree D 3 := fun k hk h => hf k hk (by omega)
  let H : Finset V := outN D u
  let B : Finset V := secondOutN D u
  have hHcard : H.card = r := hreg u
  have hBcard : B.card = r - 1 := hbad
  have hdisjHB : Disjoint H B := by
    rw [Finset.disjoint_left]
    intro w hwH hwB; exact (mem_secondOutN.mp hwB).2.1 (mem_outN.mp hwH)
  have hnosink : ∀ x ∈ H, (outN D x ∩ H).Nonempty := by
    intro x hx
    by_contra hemp
    have h0 : outN D x ∩ outN D u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hpt := pointwise_subset_secondOutN hf2 hreg univ u (by simpa [inter_univ] using hx)
    simp only [inter_univ, hreg u, h0, card_empty, add_zero] at hpt
    omega
  have hout_sub_B : ∀ x ∈ H, outN D x \ H ⊆ B := by
    intro x hx w hw
    obtain ⟨hxw, hnh⟩ := mem_sdiff.mp hw
    refine mem_secondOutN.mpr ⟨?_, fun huw => hnh (mem_outN.mpr huw), x, mem_outN.mp hx, mem_outN.mp hxw⟩
    rintro rfl
    exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hx) (mem_outN.mp hxw)
  -- Helper: given `hnoBH : ∀ w ∈ B, ∀ z ∈ H, ¬ D w z`, for any `x ∈ H` and `w ∈ B` with `D x w`,
  -- `outN D w \ B ⊆ secondOutN D x` AND `Disjoint (outN D w \ B) (H ∪ B)`!
  have h_outw_N2 : (∀ w ∈ B, ∀ z ∈ H, ¬ D w z) → ∀ x ∈ H, ∀ w ∈ B, D x w →
      outN D w \ B ⊆ secondOutN D x ∧ Disjoint (outN D w \ B) H := by
    intro hnoBH x hxH w hwB hxw
    refine ⟨fun z hz => ?_, ?_⟩
    · obtain ⟨hwz, hznB⟩ := mem_sdiff.mp hz
      refine mem_secondOutN.mpr ⟨?_, ?_, w, hxw, mem_outN.mp hwz⟩
      · rintro rfl; exact hnoBH w hwB z hxH (mem_outN.mp hwz)
      · intro hxz
        by_cases hzH : z ∈ H
        · exact hnoBH w hwB z hzH (mem_outN.mp hwz)
        · exact hznB (hout_sub_B x hxH (mem_sdiff.mpr ⟨mem_outN.mpr hxz, hzH⟩))
    · rw [Finset.disjoint_left]
      intro z hz1 hzH; exact hnoBH w hwB z hzH (mem_outN.mp (mem_sdiff.mp hz1).1)
  -- Case split on whether `H` contains a Hamiltonian `r`-cycle `C_r`!
  by_cases hasCr : ∃ cyc : Fin r → V, Function.Injective cyc ∧ (∀ i, cyc i ∈ H) ∧
      ∀ i : Fin r, D (cyc i) (cyc ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩)
  · -- **CASE A: `H` has a Hamiltonian `r`-cycle `C_r = (x_0, ..., x_{r-1})`!**
    obtain ⟨cyc, hinj, hcycH, hcycD⟩ := hasCr
    let C : Finset V := univ.image cyc
    have hCeq : C = H := Finset.eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hcycH i)
      (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hHcard])
    let next1 : Fin r → Fin r := fun i => ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
    let next2 : Fin r → Fin r := fun i => ⟨(i.1 + 2) % r, Nat.mod_lt _ (by omega)⟩
    let next3 : Fin r → Fin r := fun i => ⟨(i.1 + 3) % r, Nat.mod_lt _ (by omega)⟩
    have hstep_walk : ∀ (a t : ℕ), hasWalk D t (cyc ⟨a % r, Nat.mod_lt _ (by omega)⟩)
        (cyc ⟨(a + t) % r, Nat.mod_lt _ (by omega)⟩) := by
      intro a t
      induction t generalizing a with
      | zero => simp [hasWalk]
      | succ t ih =>
          refine ⟨cyc ⟨(a + 1) % r, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
          · have hst := hcycD ⟨a % r, Nat.mod_lt _ (by omega)⟩
            have hmod : (a % r + 1) % r = (a + 1) % r := mod_add_mod_left a 1 r
            simpa [hmod] using hst
          · have h1 := ih (a + 1)
            have h2 : a + 1 + t = a + (t + 1) := by omega
            simpa [h2] using h1
    have hchord_only2 : ∀ i j : Fin r, D (cyc i) (cyc j) → j = next1 i ∨ j = next2 i := by
      intro i j hij
      by_cases h1 : j = next1 i
      · exact Or.inl h1
      · right
        have hjne_i : j.1 ≠ i.1 := fun h => by
          have hji : j = i := Fin.ext h; subst hji
          exact isQFree_irrefl (by omega) hf2 (cyc j) hij
        let d : ℕ := (i.1 + r - j.1) % r
        have hd_ge : r - 1 ≤ 1 + d := by
          by_contra hshort
          have hw := hstep_walk j.1 d
          have hjmod : (⟨j.1 % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
          have hend : (⟨(j.1 + d) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i := by
            apply Fin.ext; dsimp only [d]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hadd : j.1 + (i.1 + r - j.1) = i.1 + r := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          rw [hjmod, hend] at hw
          exact hf (d + 1) (by omega) (by omega) (cyc i) ⟨cyc j, hij, hw⟩
        have hd_ne : d ≠ r - 1 := fun heq =>
          h1 (Fin.ext ((mod_sub_eq_iff i.2 j.2 (by omega) (by omega)).mp heq))
        have hd_lt : d < r := Nat.mod_lt _ (by omega)
        have hd_eq : d = r - 2 := by omega
        exact Fin.ext ((mod_sub_eq_iff i.2 j.2 (by omega) (by omega)).mp hd_eq)
    have hno_consec : ∀ i : Fin r, ¬ (D (cyc i) (cyc (next2 i)) ∧ D (cyc (next2 i)) (cyc (next2 (next2 i)))) := by
      rintro i ⟨h1, h2⟩
      have hw := hstep_walk (i.1 + 4) (r - 4)
      have hstart : (⟨(i.1 + 4) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = next2 (next2 i) := by
        apply Fin.ext; dsimp only [next2]; rw [mod_add_mod_left]
      have hend : (⟨(i.1 + 4 + (r - 4)) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i := by
        apply Fin.ext
        change (i.1 + 4 + (r - 4)) % r = i.1
        have h3 : i.1 + 4 + (r - 4) = i.1 + r := by omega
        rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      rw [hstart, hend] at hw
      have hcl : hasWalk D (r - 2) (cyc i) (cyc i) := by
        have h3 : r - 2 = (r - 4) + 2 := by omega
        rw [h3]
        exact ⟨cyc (next2 i), h1, cyc (next2 (next2 i)), h2, hw⟩
      exact hf (r - 2) (by omega) (le_refl _) (cyc i) hcl
    let M2 : Finset (Fin r) := univ.filter fun i => D (cyc i) (cyc (next2 i))
    have hdegH_eq : ∀ i : Fin r, (outN D (cyc i) ∩ H).card = if i ∈ M2 then 2 else 1 := by
      intro i
      have hne12 : cyc (next1 i) ≠ cyc (next2 i) := fun h =>
        add_mod_ne_add_mod i.2 (by omega : 1 < r) (by omega : 2 < r) (by omega) (congrArg Fin.val (hinj h))
      by_cases hiM : i ∈ M2
      · simp only [hiM, ↓reduceIte]
        have hset : outN D (cyc i) ∩ H = {cyc (next1 i), cyc (next2 i)} := by
          ext y; simp only [mem_inter, mem_outN, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hiy, hyH⟩
            rw [← hCeq] at hyH; obtain ⟨j, _, rfl⟩ := mem_image.mp hyH
            rcases hchord_only2 i j hiy with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
          · rintro (rfl | rfl)
            · exact ⟨hcycD i, hcycH _⟩
            · exact ⟨(mem_filter.mp hiM).2, hcycH _⟩
        rw [hset, card_pair hne12]
      · simp only [hiM, ↓reduceIte]
        have hset : outN D (cyc i) ∩ H = {cyc (next1 i)} := by
          ext y; simp only [mem_inter, mem_outN, mem_singleton]
          constructor
          · rintro ⟨hiy, hyH⟩
            rw [← hCeq] at hyH; obtain ⟨j, _, rfl⟩ := mem_image.mp hyH
            rcases hchord_only2 i j hiy with rfl | rfl
            · rfl
            · exact absurd (mem_filter.mpr ⟨mem_univ i, hiy⟩) hiM
          · rintro rfl; exact ⟨hcycD i, hcycH _⟩
        rw [hset, card_singleton]
    have hM1_out : ∀ i : Fin r, i ∉ M2 → outN D (cyc i) = insert (cyc (next1 i)) B := by
      intro i hiM
      have hsd := card_sdiff_add_card_inter (outN D (cyc i)) H
      rw [hreg (cyc i), hdegH_eq i] at hsd
      simp only [hiM, ↓reduceIte] at hsd
      have heqB : outN D (cyc i) \ H = B :=
        Finset.eq_of_subset_of_card_le (hout_sub_B (cyc i) (hcycH i)) (by omega)
      ext z; rw [mem_insert]; constructor
      · intro hzO
        by_cases hzH : z ∈ H
        · left
          rw [← hCeq] at hzH; obtain ⟨j, _, rfl⟩ := mem_image.mp hzH
          rcases hchord_only2 i j (mem_outN.mp hzO) with rfl | rfl
          · rfl
          · have hM : i ∈ M2 := mem_filter.mpr ⟨mem_univ i, mem_outN.mp hzO⟩
            exact absurd hM hiM
        · exact Or.inr (heqB ▸ mem_sdiff.mpr ⟨hzO, hzH⟩)
      · intro hz
        rcases hz with rfl | hzB
        · exact mem_outN.mpr (hcycD i)
        · exact (mem_sdiff.mp (heqB.symm ▸ hzB)).1
    have hM1_allB : ∀ i : Fin r, i ∉ M2 → ∀ w ∈ B, D (cyc i) w := fun i hiM w hwB =>
      mem_outN.mp ((hM1_out i hiM).symm ▸ mem_insert_of_mem hwB)
    have hM2_miss1 : ∀ i : Fin r, i ∈ M2 → ∃ b ∈ B, ¬ D (cyc i) b ∧ ∀ w ∈ B, w ≠ b → D (cyc i) w := by
      intro i hiM
      have hsub := hout_sub_B (cyc i) (hcycH i)
      have hsd := card_sdiff_add_card_inter (outN D (cyc i)) H
      rw [hreg (cyc i), hdegH_eq i] at hsd
      simp only [hiM, ↓reduceIte] at hsd
      have hdiff_card : (B \ (outN D (cyc i) \ H)).card = 1 := by
        rw [card_sdiff_of_subset hsub, hBcard]; omega
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hb_in : b ∈ B \ (outN D (cyc i) \ H) := hb_eq.symm ▸ mem_singleton_self b
      have hbB : b ∈ B := (mem_sdiff.mp hb_in).1
      have hno : ¬ D (cyc i) b := fun h =>
        (mem_sdiff.mp hb_in).2 (mem_sdiff.mpr ⟨mem_outN.mpr h, fun hH => Finset.disjoint_left.mp hdisjHB hH hbB⟩)
      refine ⟨b, hbB, hno, fun w hwB hne => ?_⟩
      by_contra hnw
      have hw_in : w ∈ B \ (outN D (cyc i) \ H) :=
        mem_sdiff.mpr ⟨hwB, fun h => hnw (mem_outN.mp (mem_sdiff.mp h).1)⟩
      rw [hb_eq, mem_singleton] at hw_in
      exact hne hw_in
    -- **No back-arcs `B → H`** (by `3`-freeness: `x_i → x_{i+2} → b^(i)` forbids `b^(i) → x_i`!)
    have hnoBH : ∀ w ∈ B, ∀ z ∈ H, ¬ D w z := by
      intro w hwB z hzH hwz
      rw [← hCeq] at hzH; obtain ⟨i, _, rfl⟩ := mem_image.mp hzH
      by_cases hiM : i ∈ M2
      · obtain ⟨bi, _, _, hbi_all⟩ := hM2_miss1 i hiM
        by_cases hwb : w = bi
        · have hn2_M1 : next2 i ∉ M2 := fun h => hno_consec i ⟨(mem_filter.mp hiM).2, (mem_filter.mp h).2⟩
          exact isQFree_no_tri hf3 (mem_filter.mp hiM).2 (hM1_allB (next2 i) hn2_M1 w hwB) hwz
        · exact isQFree_asymm (le_refl 2) hf2 (hbi_all w hwB hwb) hwz
      · exact isQFree_asymm (le_refl 2) hf2 (hM1_allB i hiM w hwB) hwz
    -- Verify all 3 conclusions on `C = H`!
    have hstep_i : ∀ i : Fin r,
        r ≤ (secondOutN D (cyc i)).card ∧
          ((secondOutN D (cyc i)).card = r → ∀ w ∈ outN D (cyc i), w ∈ C ∨ InTightRing D r w) := by
      intro i
      have hnext1_next1 : next1 (next1 i) = next2 i := by
        apply Fin.ext; dsimp only [next1, next2]; rw [mod_add_mod_left]
      have hnext2_next1 : next2 (next1 i) = next3 i := by
        apply Fin.ext; dsimp only [next1, next2, next3]; rw [mod_add_mod_left]
      have hnext1_next2 : next1 (next2 i) = next3 i := by
        apply Fin.ext; dsimp only [next1, next2, next3]; rw [mod_add_mod_left]
      have hne_mod : ∀ a b : ℕ, a < 4 → b < 4 → a ≠ b →
          (⟨(i.1 + a) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ≠
          ⟨(i.1 + b) % r, Nat.mod_lt _ (by omega)⟩ := fun a b ha hb hab heq =>
        add_mod_ne_add_mod i.2 (by omega) (by omega) hab (congrArg Fin.val heq)
      by_cases hiM : i ∈ M2
      · -- `i ∈ M2`: `r + 1 ≤ |N₂⁺(cyc i)|`!
        have hn2_M1 : next2 i ∉ M2 := fun h => hno_consec i ⟨(mem_filter.mp hiM).2, (mem_filter.mp h).2⟩
        obtain ⟨bi, hbiB, hni_bi, hbi_all⟩ := hM2_miss1 i hiM
        have hbi_N2 : bi ∈ secondOutN D (cyc i) := by
          refine mem_secondOutN.mpr ⟨?_, hni_bi, cyc (next2 i), (mem_filter.mp hiM).2,
            hM1_allB (next2 i) hn2_M1 bi hbiB⟩
          rintro rfl; exact Finset.disjoint_left.mp hdisjHB (hcycH i) hbiB
        have hx3_N2 : cyc (next3 i) ∈ secondOutN D (cyc i) := by
          refine mem_secondOutN.mpr ⟨?_, ?_, cyc (next2 i), (mem_filter.mp hiM).2,
            hnext1_next2 ▸ hcycD (next2 i)⟩
          · intro heq
            have hv : (i.1 + 3) % r = (i.1 + 0) % r := by
              rw [add_zero, Nat.mod_eq_of_lt i.2]; exact congrArg Fin.val (hinj heq)
            exact add_mod_ne_add_mod i.2 (by omega) (by omega) (by omega) hv
          · intro h3
            rcases hchord_only2 i (next3 i) h3 with h31 | h32
            · exact hne_mod 3 1 (by omega) (by omega) (by omega) (by simpa [next1, next3] using h31)
            · exact hne_mod 3 2 (by omega) (by omega) (by omega) (by simpa [next2, next3] using h32)
        obtain ⟨w, hwB, hwne, hw_card⟩ :=
          girth_r_minus_1_exists_avoiding_deg_le_one hr hf hreg hBcard hbiB
        obtain ⟨hwN2, hwDisjH⟩ := h_outw_N2 hnoBH (cyc i) (hcycH i) w hwB (hbi_all w hwB hwne)
        have hbi_not : bi ∉ outN D w \ B := fun h => (mem_sdiff.mp h).2 hbiB
        have hx3_not : cyc (next3 i) ∉ outN D w \ B :=
          fun h => Finset.disjoint_left.mp hwDisjH h (hcycH (next3 i))
        have hne_bi_x3 : bi ≠ cyc (next3 i) := fun h =>
          Finset.disjoint_left.mp hdisjHB (h ▸ hcycH (next3 i)) hbiB
        have hcard := card_le_card (insert_subset hbi_N2 (insert_subset hx3_N2 hwN2))
        rw [card_insert_of_notMem (by simp [hne_bi_x3, hbi_not]),
          card_insert_of_notMem hx3_not] at hcard
        exact ⟨by omega, fun hEq => by omega⟩
      · -- `i ∉ M2`: split on `next1 i ∈ M2` vs `next1 i ∉ M2`!
        have hx2_N2 : cyc (next2 i) ∈ secondOutN D (cyc i) := by
          refine mem_secondOutN.mpr ⟨?_, fun h => hiM (mem_filter.mpr ⟨mem_univ i, h⟩),
            cyc (next1 i), hcycD i, hnext1_next1 ▸ hcycD (next1 i)⟩
          intro heq
          have hv : (i.1 + 2) % r = (i.1 + 0) % r := by
            rw [add_zero, Nat.mod_eq_of_lt i.2]; exact congrArg Fin.val (hinj heq)
          exact add_mod_ne_add_mod i.2 (by omega) (by omega) (by omega) hv
        by_cases hn1_M2 : next1 i ∈ M2
        · -- `i ∈ M1, next1 i ∈ M2`: `{x_{i+2}, x_{i+3}} ⊔ (outN w \ B) ⊆ N₂⁺(cyc i)` gives `≥ r + 1`!
          have hx3_N2 : cyc (next3 i) ∈ secondOutN D (cyc i) := by
            refine mem_secondOutN.mpr ⟨?_, ?_, cyc (next1 i), hcycD i,
              hnext2_next1 ▸ (mem_filter.mp hn1_M2).2⟩
            · intro heq
              have hv : (i.1 + 3) % r = (i.1 + 0) % r := by
                rw [add_zero, Nat.mod_eq_of_lt i.2]; exact congrArg Fin.val (hinj heq)
              exact add_mod_ne_add_mod i.2 (by omega) (by omega) (by omega) hv
            · intro h3
              rcases hchord_only2 i (next3 i) h3 with h31 | h32
              · exact hne_mod 3 1 (by omega) (by omega) (by omega) (by simpa [next1, next3] using h31)
              · exact hiM (mem_filter.mpr ⟨mem_univ i, h32 ▸ h3⟩)
          obtain ⟨b0, hb0B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
          obtain ⟨w, hwB, _, hw_card⟩ :=
            girth_r_minus_1_exists_avoiding_deg_le_one hr hf hreg hBcard hb0B
          obtain ⟨hwN2, hwDisjH⟩ := h_outw_N2 hnoBH (cyc i) (hcycH i) w hwB (hM1_allB i hiM w hwB)
          have hx2_not : cyc (next2 i) ∉ outN D w \ B :=
            fun h => Finset.disjoint_left.mp hwDisjH h (hcycH (next2 i))
          have hx3_not : cyc (next3 i) ∉ outN D w \ B :=
            fun h => Finset.disjoint_left.mp hwDisjH h (hcycH (next3 i))
          have hne_23 : cyc (next2 i) ≠ cyc (next3 i) := fun h =>
            hne_mod 2 3 (by omega) (by omega) (by omega) (by simpa [next2, next3] using hinj h)
          have hcard := card_le_card (insert_subset hx2_N2 (insert_subset hx3_N2 hwN2))
          rw [card_insert_of_notMem (by simp [hne_23, hx2_not]),
            card_insert_of_notMem hx3_not] at hcard
          exact ⟨by omega, fun hEq => by omega⟩
        · -- `i ∈ M1, next1 i ∈ M1`: apply `girth_r_minus_1_tail_tightRing`!
          obtain ⟨hge, hcloseB⟩ := girth_r_minus_1_tail_tightRing hr hf hreg hBcard
            (hM1_out i hiM) hx2_N2
            (fun w hw => hnoBH w hw (cyc i) (hcycH i))
            (fun w hw => hnoBH w hw (cyc (next1 i)) (hcycH (next1 i)))
            (fun w hw => hnoBH w hw (cyc (next2 i)) (hcycH (next2 i)))
          refine ⟨hge, fun hEq w hwO => ?_⟩
          rw [hM1_out i hiM] at hwO
          rcases mem_insert.mp hwO with rfl | hwB
          · exact Or.inl (mem_image.mpr ⟨next1 i, mem_univ _, rfl⟩)
          · exact Or.inr (hcloseB hEq w hwB)
    refine ⟨C, hCeq.le, by rw [hCeq, hHcard]; omega, ?_, ?_, ?_⟩
    · intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (hstep_i i).1
    · intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact ⟨cyc (next1 i), mem_inter.mpr ⟨mem_outN.mpr (hcycD i), mem_image.mpr ⟨next1 i, mem_univ _, rfl⟩⟩⟩
    · intro x hx hEq w hwO; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (hstep_i i).2 hEq w hwO
  · -- **CASE B: `H` has NO `r`-cycle!** Extract chordless `(r - 1)`-cycle `C` and outside vertex `y ∈ H \ C`!
    have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨L, cyc, hLge, hLle, hinj, hcycH, hcycD, hchord⟩ :=
      exists_min_cycle_in_noSink hf hHne hnosink
    have hL_eq : L = r - 1 := by
      by_contra hne
      have hLr : L = r := by omega
      subst hLr
      exact hasCr ⟨cyc, hinj, hcycH, hcycD⟩
    subst hL_eq
    let C : Finset V := univ.image cyc
    have hCsub : C ⊆ H := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hcycH i
    have hCcard : C.card = r - 1 := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hdiff_card : (H \ C).card = 1 := by rw [card_sdiff_of_subset hCsub, hHcard, hCcard]; omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hyH : y ∈ H := (mem_sdiff.mp (hy_eq.symm ▸ mem_singleton_self y)).1
    have hynotC : y ∉ C := (mem_sdiff.mp (hy_eq.symm ▸ mem_singleton_self y)).2
    have hHsplit : H = insert y C := by
      ext z; constructor
      · intro hzH
        by_cases hzC : z ∈ C
        · exact mem_insert_of_mem hzC
        · have : z ∈ H \ C := mem_sdiff.mpr ⟨hzH, hzC⟩
          rw [hy_eq, mem_singleton] at this; exact this ▸ mem_insert_self y C
      · intro hz; rcases mem_insert.mp hz with rfl | hzC
        · exact hyH
        · exact hCsub hzC
    let next1 : Fin (r - 1) → Fin (r - 1) := fun i => ⟨(i.1 + 1) % (r - 1), Nat.mod_lt _ (by omega)⟩
    let next2 : Fin (r - 1) → Fin (r - 1) := fun i => ⟨(i.1 + 2) % (r - 1), Nat.mod_lt _ (by omega)⟩
    have hC_chordless : ∀ i j : Fin (r - 1), D (cyc i) (cyc j) → j = next1 i := by
      intro i j hij
      rcases hchord i j hij with hge | hnext
      · have hmod_lt : (i.1 + (r - 1) - j.1) % (r - 1) < r - 1 := Nat.mod_lt _ (by omega)
        have hmod_eq : (i.1 + (r - 1) - j.1) % (r - 1) = (r - 1) - 1 := by omega
        exact Fin.ext ((mod_sub_eq_iff i.2 j.2 (by omega) (by omega)).mp hmod_eq)
      · exact Fin.ext hnext
    have hnext1_next1 : ∀ i, next1 (next1 i) = next2 i := fun i => by
      apply Fin.ext; dsimp only [next1, next2]; rw [mod_add_mod_left]
    have hne_02 : ∀ i, cyc (next2 i) ≠ cyc i := fun i heq => by
      have hv : (i.1 + 2) % (r - 1) = (i.1 + 0) % (r - 1) := by
        rw [add_zero, Nat.mod_eq_of_lt i.2]; exact congrArg Fin.val (hinj heq)
      exact add_mod_ne_add_mod i.2 (by omega) (by omega) (by omega) hv
    have hC_succ : ∀ x ∈ C, (outN D x ∩ C).Nonempty := fun x hx => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact ⟨cyc (next1 i), mem_inter.mpr ⟨mem_outN.mpr (hcycD i), mem_image.mpr ⟨next1 i, mem_univ _, rfl⟩⟩⟩
    obtain ⟨z0, hz0⟩ := hnosink y hyH
    have hyz0 : D y z0 := mem_outN.mp (mem_inter.mp hz0).1
    have hz0C : z0 ∈ C := by
      rcases mem_insert.mp (hHsplit ▸ (mem_inter.mp hz0).2) with hzy | hc
      · exact absurd (hzy ▸ hyz0) (isQFree_irrefl (by omega) hf2 y)
      · exact hc
    obtain ⟨b0, _, rfl⟩ := mem_image.mp hz0C
    by_cases hC_to_y : ∃ a : Fin (r - 1), D (cyc a) y
    · -- **CASE B2: `∃ a, D (cyc a) y`!** Unique `a0` with `x_{a0} → y → x_{a0+2}`!
      have hstep_walk : ∀ (a t : ℕ), hasWalk D t (cyc ⟨a % (r - 1), Nat.mod_lt _ (by omega)⟩)
          (cyc ⟨(a + t) % (r - 1), Nat.mod_lt _ (by omega)⟩) := by
        intro a t
        induction t generalizing a with
        | zero => simp [hasWalk]
        | succ t ih =>
            refine ⟨cyc ⟨(a + 1) % (r - 1), Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
            · have hst := hcycD ⟨a % (r - 1), Nat.mod_lt _ (by omega)⟩
              have hmod : (a % (r - 1) + 1) % (r - 1) = (a + 1) % (r - 1) :=
                mod_add_mod_left a 1 (r - 1)
              simpa [hmod] using hst
            · have h1 := ih (a + 1)
              have h2 : a + 1 + t = a + (t + 1) := by omega
              simpa [h2] using h1
      have huniq_ab : ∀ a b : Fin (r - 1), D (cyc a) y → D y (cyc b) → b = next2 a := by
        intro a b hay hyb
        have hba_ne1 : b ≠ next1 a := by
          intro h1
          let cycR : Fin r → V := fun k =>
            if hk : k.1 = 0 then y
            else cyc ⟨(a.1 + k.1) % (r - 1), Nat.mod_lt _ (by omega)⟩
          have hinjR : Function.Injective cycR := by
            intro k1 k2 heq
            dsimp only [cycR] at heq
            by_cases hk1 : k1.1 = 0 <;> by_cases hk2 : k2.1 = 0
            · exact Fin.ext (by omega)
            · simp only [hk1, hk2, ↓reduceDIte] at heq
              exact absurd (heq ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩) hynotC
            · simp only [hk1, hk2, ↓reduceDIte] at heq
              exact absurd (heq.symm ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩) hynotC
            · simp only [hk1, hk2, ↓reduceDIte] at heq
              have hv : (a.1 + k1.1) % (r - 1) = (a.1 + k2.1) % (r - 1) := congrArg Fin.val (hinj heq)
              have hval : k1.1 - 1 = k2.1 - 1 := by
                have hshift : ((k1.1 - 1) + (a.1 + 1)) % (r - 1) = ((k2.1 - 1) + (a.1 + 1)) % (r - 1) := by
                  have h1' : k1.1 - 1 + (a.1 + 1) = a.1 + k1.1 := by omega
                  have h2' : k2.1 - 1 + (a.1 + 1) = a.1 + k2.1 := by omega
                  rw [h1', h2', hv]
                exact add_const_mod_inj (by omega) (by omega) (by omega : a.1 + 1 ≤ r - 1) hshift
              exact Fin.ext (by omega)
          refine hasCr ⟨cycR, hinjR, fun k => ?_, fun k => ?_⟩
          · dsimp only [cycR]; split_ifs <;> [exact hyH; exact hcycH _]
          · dsimp only [cycR]
            by_cases hk0 : k.1 = 0
            · have h01 : (0 + 1) % r = 1 := Nat.mod_eq_of_lt (by omega)
              have h1ne0 : (0 + 1) % r ≠ 0 := by omega
              simp only [hk0, h1ne0, ↓reduceDIte]
              have hmod1 : (⟨(a.1 + (0 + 1) % r) % (r - 1), Nat.mod_lt _ (by omega)⟩ : Fin (r - 1)) = next1 a := by
                apply Fin.ext; dsimp only [next1]; rw [h01]
              rw [hmod1, ← h1]; exact hyb
            · by_cases hklast : k.1 = r - 1
              · have hnext0 : (k.1 + 1) % r = 0 := by
                  have : k.1 + 1 = r := by omega
                  rw [this, Nat.mod_self]
                simp only [hk0, hnext0, ↓reduceDIte]
                have haeq : (⟨(a.1 + k.1) % (r - 1), Nat.mod_lt _ (by omega)⟩ : Fin (r - 1)) = a := by
                  apply Fin.ext; change (a.1 + k.1) % (r - 1) = a.1
                  rw [hklast, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
                rwa [haeq]
              · have hnext_mid : (k.1 + 1) % r = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
                simp only [hk0, hnext_mid, show k.1 + 1 ≠ 0 by omega, ↓reduceDIte]
                have hst := hcycD ⟨(a.1 + k.1) % (r - 1), Nat.mod_lt _ (by omega)⟩
                have hmod : ((a.1 + k.1) % (r - 1) + 1) % (r - 1) = (a.1 + (k.1 + 1)) % (r - 1) := by
                  rw [mod_add_mod_left, add_assoc]
                simpa [hmod] using hst
        let d : ℕ := (a.1 + (r - 1) - b.1) % (r - 1)
        have hd_ge : r - 1 ≤ 2 + d := by
          by_contra hshort
          have hw := hstep_walk b.1 d
          have hbmod : (⟨b.1 % (r - 1), Nat.mod_lt _ (by omega)⟩ : Fin (r - 1)) = b :=
            Fin.ext (Nat.mod_eq_of_lt b.2)
          have hend : (⟨(b.1 + d) % (r - 1), Nat.mod_lt _ (by omega)⟩ : Fin (r - 1)) = a := by
            apply Fin.ext; dsimp only [d]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h1 : b.1 + (a.1 + (r - 1) - b.1) = a.1 + (r - 1) := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
          rw [hbmod, hend] at hw
          exact hf (d + 2) (by omega) (by omega) (cyc a) ⟨y, hay, cyc b, hyb, hw⟩
        have hd_ne : d ≠ (r - 1) - 1 := fun heq =>
          hba_ne1 (Fin.ext ((mod_sub_eq_iff a.2 b.2 (by omega) (by omega)).mp heq))
        have hd_lt : d < r - 1 := Nat.mod_lt _ (by omega)
        have hd_eq : d = (r - 1) - 2 := by omega
        exact Fin.ext ((mod_sub_eq_iff a.2 b.2 (by omega) (by omega)).mp hd_eq)
      obtain ⟨a0, ha0y⟩ := hC_to_y
      have hb0_eq : b0 = next2 a0 := huniq_ab a0 b0 ha0y hyz0
      have huniq_a : ∀ a : Fin (r - 1), D (cyc a) y → a = a0 := fun a hay => by
        have h1 : b0 = next2 a := huniq_ab a b0 hay hyz0
        exact Fin.ext (add_const_mod_inj a.2 a0.2 (by omega : 2 ≤ r - 1)
          (congrArg Fin.val (h1.symm.trans hb0_eq)))
      have hy_deg : (outN D y ∩ H).card = 1 := by
        have hset : outN D y ∩ H = {cyc b0} := by
          ext z; simp only [mem_inter, mem_outN, mem_singleton]
          constructor
          · rintro ⟨hyz, hzH⟩
            rcases mem_insert.mp (hHsplit ▸ hzH) with hzy | hzC
            · exact absurd (hzy ▸ hyz) (isQFree_irrefl (by omega) hf2 y)
            · obtain ⟨b, _, rfl⟩ := mem_image.mp hzC
              exact congrArg cyc ((huniq_ab a0 b ha0y hyz).trans hb0_eq.symm)
          · rintro rfl; exact ⟨hyz0, hcycH b0⟩
        rw [hset, card_singleton]
      have hy_allB : ∀ w ∈ B, D y w := by
        intro w hwB
        have hsd := card_sdiff_add_card_inter (outN D y) H
        rw [hreg y, hy_deg] at hsd
        have heqB : outN D y \ H = B :=
          Finset.eq_of_subset_of_card_le (hout_sub_B y hyH) (by omega)
        exact mem_outN.mp (mem_sdiff.mp (heqB.symm ▸ hwB)).1
      have hci_out : ∀ i : Fin (r - 1), i ≠ a0 → outN D (cyc i) = insert (cyc (next1 i)) B := by
        intro i hia
        have hset : outN D (cyc i) ∩ H = {cyc (next1 i)} := by
          ext z; simp only [mem_inter, mem_outN, mem_singleton]
          constructor
          · rintro ⟨hiz, hzH⟩
            rcases mem_insert.mp (hHsplit ▸ hzH) with hzy | hzC
            · exact absurd (huniq_a i (hzy ▸ hiz)) hia
            · obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
              exact congrArg cyc (hC_chordless i j hiz)
          · rintro rfl; exact ⟨hcycD i, hcycH _⟩
        have hsd := card_sdiff_add_card_inter (outN D (cyc i)) H
        rw [hreg (cyc i), hset, card_singleton] at hsd
        have heqB : outN D (cyc i) \ H = B :=
          Finset.eq_of_subset_of_card_le (hout_sub_B (cyc i) (hcycH i)) (by omega)
        ext z; rw [mem_insert]; constructor
        · intro hzO
          by_cases hzH : z ∈ H
          · left; have : z ∈ outN D (cyc i) ∩ H := mem_inter.mpr ⟨hzO, hzH⟩
            rw [hset, mem_singleton] at this; exact this
          · exact Or.inr (heqB ▸ mem_sdiff.mpr ⟨hzO, hzH⟩)
        · intro hz; rcases hz with rfl | hzB
          · exact mem_outN.mpr (hcycD i)
          · exact (mem_sdiff.mp (heqB.symm ▸ hzB)).1
      have ha0_miss : ∃ ba ∈ B, ¬ D (cyc a0) ba ∧ ∀ w ∈ B, w ≠ ba → D (cyc a0) w := by
        have hset : outN D (cyc a0) ∩ H = {cyc (next1 a0), y} := by
          ext z; simp only [mem_inter, mem_outN, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hiz, hzH⟩
            rcases mem_insert.mp (hHsplit ▸ hzH) with hzy | hzC
            · exact Or.inr hzy
            · obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
              exact Or.inl (congrArg cyc (hC_chordless a0 j hiz))
          · rintro (rfl | rfl)
            · exact ⟨hcycD a0, hcycH _⟩
            · exact ⟨ha0y, hyH⟩
        have hne : cyc (next1 a0) ≠ y := fun h => hynotC (h ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)
        have hsub := hout_sub_B (cyc a0) (hcycH a0)
        have hsd := card_sdiff_add_card_inter (outN D (cyc a0)) H
        rw [hreg (cyc a0), hset, card_pair hne] at hsd
        have hdiff_card : (B \ (outN D (cyc a0) \ H)).card = 1 := by
          rw [card_sdiff_of_subset hsub, hBcard]; omega
        obtain ⟨ba, hba_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hba_in : ba ∈ B \ (outN D (cyc a0) \ H) := hba_eq.symm ▸ mem_singleton_self ba
        have hbaB : ba ∈ B := (mem_sdiff.mp hba_in).1
        have hno : ¬ D (cyc a0) ba := fun h =>
          (mem_sdiff.mp hba_in).2 (mem_sdiff.mpr ⟨mem_outN.mpr h, fun hH => Finset.disjoint_left.mp hdisjHB hH hbaB⟩)
        refine ⟨ba, hbaB, hno, fun w hwB hne' => ?_⟩
        by_contra hnw
        have hw_in : w ∈ B \ (outN D (cyc a0) \ H) :=
          mem_sdiff.mpr ⟨hwB, fun h => hnw (mem_outN.mp (mem_sdiff.mp h).1)⟩
        rw [hba_eq, mem_singleton] at hw_in; exact hne' hw_in
      obtain ⟨ba, hbaB, hno_a0_ba, hba_all⟩ := ha0_miss
      -- **No back-arcs `B → H`** (`x_{a0} → y → ba` forbids `ba → x_{a0}` by `3`-freeness!)
      have hnoBH : ∀ w ∈ B, ∀ z ∈ H, ¬ D w z := by
        intro w hwB z hzH hwz
        rcases mem_insert.mp (hHsplit ▸ hzH) with hzy | hzC
        · exact isQFree_asymm (le_refl 2) hf2 (hy_allB w hwB) (hzy ▸ hwz)
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hzC
          by_cases hia : i = a0
          · subst hia
            by_cases hwb : w = ba
            · exact isQFree_no_tri hf3 ha0y (hy_allB w hwB) hwz
            · exact isQFree_asymm (le_refl 2) hf2 (hba_all w hwB hwb) hwz
          · exact isQFree_asymm (le_refl 2) hf2
              (mem_outN.mp ((hci_out i hia).symm ▸ mem_insert_of_mem hwB)) hwz
      -- Verify every `cyc i ∈ C`:
      let prev_a0 : Fin (r - 1) := ⟨(a0.1 + (r - 1) - 1) % (r - 1), Nat.mod_lt _ (by omega)⟩
      have hnext1_prev : next1 prev_a0 = a0 := by
        apply Fin.ext; dsimp only [next1, prev_a0]
        rw [mod_add_mod_left]
        have h1 : a0.1 + (r - 1) - 1 + 1 = a0.1 + (r - 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt a0.2]
      have hstep_i : ∀ i : Fin (r - 1),
          r ≤ (secondOutN D (cyc i)).card ∧
            ((secondOutN D (cyc i)).card = r → ∀ w ∈ outN D (cyc i), w ∈ C ∨ InTightRing D r w) := by
        intro i
        have hx2_N2 : cyc (next2 i) ∈ secondOutN D (cyc i) := by
          refine mem_secondOutN.mpr ⟨hne_02 i, ?_, cyc (next1 i), hcycD i, hnext1_next1 i ▸ hcycD (next1 i)⟩
          intro h2
          exact add_mod_ne_add_mod i.2 (by omega : 2 < r - 1) (by omega : 1 < r - 1) (by omega)
            (congrArg Fin.val (hC_chordless i (next2 i) h2))
        by_cases hia : i = a0
        · -- `i = a0`: `{x_{a0+2}, ba} ⊔ (outN w \ B) ⊆ N₂⁺(x_{a0})` gives `≥ r + 1`!
          subst hia
          have hba_N2 : ba ∈ secondOutN D (cyc i) := by
            refine mem_secondOutN.mpr ⟨?_, hno_a0_ba, y, ha0y, hy_allB ba hbaB⟩
            rintro rfl; exact Finset.disjoint_left.mp hdisjHB (hcycH i) hbaB
          obtain ⟨w, hwB, hwne, hw_card⟩ :=
            girth_r_minus_1_exists_avoiding_deg_le_one hr hf hreg hBcard hbaB
          obtain ⟨hwN2, hwDisjH⟩ := h_outw_N2 hnoBH (cyc i) (hcycH i) w hwB (hba_all w hwB hwne)
          have hba_not : ba ∉ outN D w \ B := fun h => (mem_sdiff.mp h).2 hbaB
          have hx2_not : cyc (next2 i) ∉ outN D w \ B :=
            fun h => Finset.disjoint_left.mp hwDisjH h (hcycH (next2 i))
          have hne_ba_x2 : ba ≠ cyc (next2 i) := fun h =>
            Finset.disjoint_left.mp hdisjHB (h ▸ hcycH (next2 i)) hbaB
          have hcard := card_le_card (insert_subset hba_N2 (insert_subset hx2_N2 hwN2))
          rw [card_insert_of_notMem (by simp [hne_ba_x2, hba_not]),
            card_insert_of_notMem hx2_not] at hcard
          exact ⟨by omega, fun hEq => by omega⟩
        · by_cases hip : i = prev_a0
          · -- `i = prev_a0`: `{x_{a0+1}, y} ⊔ (outN w \ B) ⊆ N₂⁺(x_{prev_a0})` gives `≥ r + 1`!
            have hy_N2 : y ∈ secondOutN D (cyc i) := by
              refine mem_secondOutN.mpr ⟨fun h => hynotC (h ▸ mem_image.mpr ⟨i, mem_univ _, rfl⟩),
                fun h => hia (huniq_a i h), cyc a0, hip ▸ hnext1_prev ▸ hcycD prev_a0, ha0y⟩
            obtain ⟨b1, hb1B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
            obtain ⟨w, hwB, _, hw_card⟩ :=
              girth_r_minus_1_exists_avoiding_deg_le_one hr hf hreg hBcard hb1B
            have hiw : D (cyc i) w := mem_outN.mp ((hci_out i hia).symm ▸ mem_insert_of_mem hwB)
            obtain ⟨hwN2, hwDisjH⟩ := h_outw_N2 hnoBH (cyc i) (hcycH i) w hwB hiw
            have hy_not : y ∉ outN D w \ B := fun h => Finset.disjoint_left.mp hwDisjH h hyH
            have hx2_not : cyc (next2 i) ∉ outN D w \ B :=
              fun h => Finset.disjoint_left.mp hwDisjH h (hcycH (next2 i))
            have hne_y_x2 : y ≠ cyc (next2 i) := fun h => hynotC (h ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)
            have hcard := card_le_card (insert_subset hy_N2 (insert_subset hx2_N2 hwN2))
            rw [card_insert_of_notMem (by simp [hne_y_x2, hy_not]),
              card_insert_of_notMem hx2_not] at hcard
            exact ⟨by omega, fun hEq => by omega⟩
          · -- `i ∉ {a0, prev_a0}`: apply `girth_r_minus_1_tail_tightRing`!
            obtain ⟨hge, hcloseB⟩ := girth_r_minus_1_tail_tightRing hr hf hreg hBcard
              (hci_out i hia) hx2_N2
              (fun w hw => hnoBH w hw (cyc i) (hcycH i))
              (fun w hw => hnoBH w hw (cyc (next1 i)) (hcycH (next1 i)))
              (fun w hw => hnoBH w hw (cyc (next2 i)) (hcycH (next2 i)))
            refine ⟨hge, fun hEq w hwO => ?_⟩
            rw [hci_out i hia] at hwO
            rcases mem_insert.mp hwO with rfl | hwB
            · exact Or.inl (mem_image.mpr ⟨next1 i, mem_univ _, rfl⟩)
            · exact Or.inr (hcloseB hEq w hwB)
      refine ⟨C, hCsub, by omega, ?_, hC_succ, ?_⟩
      · intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (hstep_i i).1
      · intro x hx hEq w hwO; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (hstep_i i).2 hEq w hwO
    · -- **CASE B1: NO arc from `C` to `y`!** Then `(C, B)` IS ITSELF A TIGHT `(r - 1)`-RING!
      push Not at hC_to_y
      have hC_out : ∀ i : Fin (r - 1), outN D (cyc i) = insert (cyc (next1 i)) B := by
        intro i
        have hset : outN D (cyc i) ∩ H = {cyc (next1 i)} := by
          ext z; simp only [mem_inter, mem_outN, mem_singleton]
          constructor
          · rintro ⟨hiz, hzH⟩
            rcases mem_insert.mp (hHsplit ▸ hzH) with hzy | hzC
            · exact absurd (hzy ▸ hiz) (hC_to_y i)
            · obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
              exact congrArg cyc (hC_chordless i j hiz)
          · rintro rfl; exact ⟨hcycD i, hcycH _⟩
        have hsd := card_sdiff_add_card_inter (outN D (cyc i)) H
        rw [hreg (cyc i), hset, card_singleton] at hsd
        have heqB : outN D (cyc i) \ H = B :=
          Finset.eq_of_subset_of_card_le (hout_sub_B (cyc i) (hcycH i)) (by omega)
        ext z; rw [mem_insert]; constructor
        · intro hzO
          by_cases hzH : z ∈ H
          · left; have : z ∈ outN D (cyc i) ∩ H := mem_inter.mpr ⟨hzO, hzH⟩
            rw [hset, mem_singleton] at this; exact this
          · exact Or.inr (heqB ▸ mem_sdiff.mpr ⟨hzO, hzH⟩)
        · intro hz; rcases hz with rfl | hzB
          · exact mem_outN.mpr (hcycD i)
          · exact (mem_sdiff.mp (heqB.symm ▸ hzB)).1
      have hringCB : IsTightRing D r C B :=
        ⟨hCcard, hBcard, Disjoint.mono_left hCsub hdisjHB, cyc, hinj, rfl, hC_out⟩
      refine ⟨C, hCsub, by omega, ?_, hC_succ, ?_⟩
      · intro x hx
        exact (girth_r_minus_1_tightRing_self_closure hr hf hreg ⟨C, B, hringCB, hx⟩).1
      · intro x hx hEq w hwO
        exact Or.inr ((girth_r_minus_1_tightRing_self_closure hr hf hreg ⟨C, B, hringCB, hx⟩).2.2 hEq w hwO)

/-- **FLAGSHIP ALL-`r` NON-REGULAR GIRTH `≥ r - 1` (`r ≥ 5`) WEIGHTED `MF-(1/(r - 1))`
(`thm:nonreg-girth-r-minus-1`(i), ZERO IN-REGULARITY REQUIRED!):**
For every `r ≥ 5`, every finite (possibly non-regular!) `r`-out-regular digraph `D` of directed
girth at least `r - 1` with stationary distribution `α`, and every vertex subset `U ⊆ V`:
`∑ u ∈ U, α u * (r - |N₂⁺(u)|) ≤ (1 / (r - 1)) * ∑ u ∈ U, α u * |outN D u \ U|`. -/
theorem weighted_mf_of_nonreg_girth_ge_sub_one {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 5 ≤ r) {α : V → ℝ} (hf : IsQFree D (r - 2)) (hreg : IsOutRegular D r)
    (hst : IsStationary D r α) (U : Finset V) :
    (∑ u ∈ U, α u * ((r : ℝ) - ((secondOutN D u).card : ℝ))) ≤
      ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) * ∑ u ∈ U, α u * ((outN D u \ U).card : ℝ) := by
  classical
  have hmin : ∀ u : V, r - 1 ≤ (secondOutN D u).card :=
    fun u => girth_r_minus_1_min_secondOutN (by omega) hf hreg u
  let Vbad : Finset V := univ.filter fun u => (secondOutN D u).card = r - 1
  let Tplus : Finset V := univ.filter fun v => r + 1 ≤ (secondOutN D v).card
  let K : Finset V := univ.filter fun v => InTightRing D r v
  -- Choose `C u` for every `u ∈ Vbad`:
  have hC_ex : ∀ u : V, ∃ C : Finset V,
      u ∈ Vbad → C ⊆ outN D u ∧ r - 1 ≤ C.card ∧
        (∀ x ∈ C, r ≤ (secondOutN D x).card) ∧
        (∀ x ∈ C, (outN D x ∩ C).Nonempty) ∧
        (∀ x ∈ C, (secondOutN D x).card = r → ∀ w ∈ outN D x, w ∈ C ∨ InTightRing D r w) := by
    intro u
    by_cases hu : u ∈ Vbad
    · obtain ⟨C, h1, h2, h3, h4, h5⟩ := girth_r_minus_1_nonreg_vbad_cycle hr hf hreg (mem_filter.mp hu).2
      exact ⟨C, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨∅, fun h => absurd h hu⟩
  choose C hC using hC_ex
  let W : Finset V := K ∪ Vbad.biUnion C
  -- Key properties of `W`:
  have hW_ge_r : ∀ v ∈ W, r ≤ (secondOutN D v).card := by
    intro v hvW
    rcases mem_union.mp hvW with hvK | hvU
    · exact (girth_r_minus_1_tightRing_self_closure hr hf hreg (mem_filter.mp hvK).2).1
    · obtain ⟨u, huB, hvC⟩ := mem_biUnion.mp hvU
      exact (hC u huB).2.2.1 v hvC
  have hW_disj_bad : ∀ v ∈ W, v ∉ Vbad := fun v hvW hvB => by
    have h1 := hW_ge_r v hvW; have h2 := (mem_filter.mp hvB).2; omega
  have hC_sub_W : ∀ u ∈ Vbad, C u ⊆ W := fun u huB x hx =>
    mem_union_right _ (mem_biUnion.mpr ⟨u, huB, hx⟩)
  have hW_closed_zero : ∀ v ∈ W, v ∉ Tplus → outN D v ⊆ W := by
    intro v hvW hvNT w hwO
    have hvEq : (secondOutN D v).card = r := by
      have h1 := hW_ge_r v hvW
      have h2 : ¬ (r + 1 ≤ (secondOutN D v).card) := fun h => hvNT (mem_filter.mpr ⟨mem_univ v, h⟩)
      omega
    rcases mem_union.mp hvW with hvK | hvU
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ w,
        (girth_r_minus_1_tightRing_self_closure hr hf hreg (mem_filter.mp hvK).2).2.2 hvEq w hwO⟩)
    · obtain ⟨u, huB, hvC⟩ := mem_biUnion.mp hvU
      rcases (hC u huB).2.2.2.2 v hvC hvEq w hwO with hwC | hwK
      · exact hC_sub_W u huB hwC
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ w, hwK⟩)
  have hW_succ_ex : ∀ v : V, ∃ s : V, v ∈ W → s ∈ outN D v ∧ s ∈ W := by
    intro v
    by_cases hvW : v ∈ W
    · rcases mem_union.mp hvW with hvK | hvU
      · obtain ⟨s, hsO, hsK⟩ := (girth_r_minus_1_tightRing_self_closure hr hf hreg (mem_filter.mp hvK).2).2.1
        exact ⟨s, fun _ => ⟨hsO, mem_union_left _ (mem_filter.mpr ⟨mem_univ s, hsK⟩)⟩⟩
      · obtain ⟨u, huB, hvC⟩ := mem_biUnion.mp hvU
        obtain ⟨s, hs⟩ := (hC u huB).2.2.2.1 v hvC
        exact ⟨s, fun _ => ⟨(mem_inter.mp hs).1, hC_sub_W u huB (mem_inter.mp hs).2⟩⟩
    · exact ⟨v, fun h => absurd h hvW⟩
  choose σ hσ using hW_succ_ex
  -- Define the explicit 4-case weighted flow `f a b ∈ {0, α a / (r - 1)}`!
  have hrm1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  let c : ℝ := (1 : ℝ) / ((r - 1 : ℕ) : ℝ)
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  let f : V → V → ℝ := fun a b =>
    if a ∈ Vbad ∧ b ∈ C a then c * α a
    else if a ∈ W ∧ a ∉ Tplus ∧ D a b then c * α a
    else if a ∈ W ∧ a ∈ Tplus ∧ b = σ a then c * α a
    else 0
  have hf_nn : ∀ a b, 0 ≤ f a b := fun a b => by
    dsimp only [f]; split_ifs <;> [exact mul_nonneg hc_nn (hst.1 a);
      exact mul_nonneg hc_nn (hst.1 a); exact mul_nonneg hc_nn (hst.1 a); exact le_refl 0]
  have hf_le : ∀ a b, f a b ≤ if D a b then c * α a else 0 := by
    intro a b; dsimp only [f]
    by_cases hD : D a b
    · simp only [hD, ↓reduceIte]
      split_ifs <;> [exact le_refl _; exact le_refl _; exact le_refl _; exact mul_nonneg hc_nn (hst.1 a)]
    · simp only [hD, ↓reduceIte]
      split_ifs with h1 h2 h3
      · exact absurd (mem_outN.mp ((hC a h1.1).1 h1.2)) hD
      · exact h2.2.2.elim
      · exact absurd (h3.2.2.symm ▸ mem_outN.mp (hσ a h3.1).1) hD
      · exact le_refl 0
  have hf_head_W : ∀ a b, b ∉ W → f a b = 0 := by
    intro a b hbNW; dsimp only [f]
    split_ifs with h1 h2 h3
    · exact absurd (hC_sub_W a h1.1 h1.2) hbNW
    · exact absurd (hW_closed_zero a h2.1 h2.2.1 (mem_outN.mpr h2.2.2)) hbNW
    · exact absurd (h3.2.2 ▸ (hσ a h3.1).2) hbNW
    · rfl
  -- Stationarity inflow upper bound on `W`: `∑ a, f a v ≤ c * (r * α v)`!
  have hin_bound : ∀ v : V, (∑ a, f a v) ≤ c * ((r : ℝ) * α v) := by
    intro v
    calc
      ∑ a, f a v ≤ ∑ a, (if D a v then c * α a else 0) := sum_le_sum fun a _ => hf_le a v
      _ = ∑ a ∈ inN D v, c * α a := by
        rw [← sum_filter]; rfl
      _ = c * ∑ a ∈ inN D v, α a := by rw [mul_sum]
      _ = c * ((r : ℝ) * α v) := by rw [hst.2.2 v]
  -- Pointwise balance on all 4 parts of `V`: `α v * (r - |N₂⁺(v)|) ≤ (∑ b, f v b) - (∑ a, f a v)`!
  have hbal : ∀ v : V,
      α v * ((r : ℝ) - ((secondOutN D v).card : ℝ)) ≤ (∑ b, f v b) - (∑ a, f a v) := by
    intro v
    by_cases hvB : v ∈ Vbad
    · have hvNW : v ∉ W := fun h => hW_disj_bad v h hvB
      have hin0 : (∑ a, f a v) = 0 := sum_eq_zero fun a _ => hf_head_W a v hvNW
      have hout : (∑ b, f v b) = ((C v).card : ℝ) * (c * α v) := by
        have hpt : ∀ b, f v b = if b ∈ C v then c * α v else 0 := fun b => by
          dsimp only [f]; by_cases hbC : b ∈ C v
          · simp only [hvB, hbC, and_self, ↓reduceIte]
          · simp only [hvB, hbC, and_false, hvNW, false_and, ↓reduceIte]
        rw [sum_congr rfl fun b _ => hpt b, ← sum_filter, sum_const, nsmul_eq_mul]
        have hfilt : (univ.filter fun b => b ∈ C v) = C v := by ext b; simp
        rw [hfilt]
      have hout_ge : α v ≤ ∑ b, f v b := by
        rw [hout]
        have hCge : ((r - 1 : ℕ) : ℝ) ≤ ((C v).card : ℝ) := by exact_mod_cast (hC v hvB).2.1
        have h1 : (1 : ℝ) ≤ ((C v).card : ℝ) * c := by
          dsimp only [c]
          calc
            (1 : ℝ) = ((r - 1 : ℕ) : ℝ) * ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) := (mul_one_div_cancel hrm1_pos.ne').symm
            _ ≤ ((C v).card : ℝ) * ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hCge (by positivity)
        calc
          α v = 1 * α v := (one_mul _).symm
          _ ≤ (((C v).card : ℝ) * c) * α v := mul_le_mul_of_nonneg_right h1 (hst.1 v)
          _ = ((C v).card : ℝ) * (c * α v) := mul_assoc ..
      have hv_eq : ((secondOutN D v).card : ℝ) = (r : ℝ) - 1 := by
        have h1 := (mem_filter.mp hvB).2
        have h2 : (secondOutN D v).card + 1 = r := by omega
        have h3 : ((secondOutN D v).card : ℝ) + 1 = (r : ℝ) := by exact_mod_cast h2
        linarith
      nlinarith [hst.1 v]
    · by_cases hvW : v ∈ W
      · by_cases hvT : v ∈ Tplus
        · -- `v ∈ W ∩ Tplus`: `out_f v = c * α v`, `in_f v ≤ c * r * α v`, `in - out ≤ α v ≤ α v * (|N₂⁺(v)| - r)`!
          have hout : (∑ b, f v b) = c * α v := by
            have hpt : ∀ b, f v b = if b = σ v then c * α v else 0 := fun b => by
              dsimp only [f]
              simp only [hvB, false_and, hvW, hvT, not_true_eq_false, true_and, ↓reduceIte]
            rw [sum_congr rfl fun b _ => hpt b, sum_ite_eq']
            simp only [mem_univ, ↓reduceIte]
          have hin_le := hin_bound v
          have hrm1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            have h1 : (r - 1) + 1 = r := by omega
            have h2 : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast h1
            linarith
          have hdiff : c * ((r : ℝ) * α v) - c * α v = α v := by
            have h1 : c * ((r : ℝ) * α v) - c * α v = (c * ((r : ℝ) - 1)) * α v := by ring
            rw [h1, ← hrm1_cast]
            dsimp only [c]
            rw [one_div_mul_cancel hrm1_pos.ne', one_mul]
          have hvN2 : (r : ℝ) + 1 ≤ ((secondOutN D v).card : ℝ) := by
            exact_mod_cast (mem_filter.mp hvT).2
          have hmul : α v * ((r : ℝ) - ((secondOutN D v).card : ℝ)) ≤ -α v := by
            nlinarith [hst.1 v]
          linarith
        · -- `v ∈ W \ Tplus`: `out_f v = c * r * α v`, `in_f v ≤ c * r * α v`, `|N₂⁺(v)| = r`!
          have hout : (∑ b, f v b) = c * ((r : ℝ) * α v) := by
            have hpt : ∀ b, f v b = if D v b then c * α v else 0 := fun b => by
              dsimp only [f]
              simp only [hvB, false_and, hvW, hvT, not_false_eq_true, true_and, ↓reduceIte]
            rw [sum_congr rfl fun b _ => hpt b, ← sum_filter, sum_const, nsmul_eq_mul]
            have hfilt : (univ.filter fun b => D v b) = outN D v := by ext b; simp [mem_outN]
            rw [hfilt, hreg v]
            ring
          have hin_le := hin_bound v
          have hvN2 : (r : ℝ) ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast hW_ge_r v hvW
          have hmul : α v * ((r : ℝ) - ((secondOutN D v).card : ℝ)) ≤ 0 := by
            nlinarith [hst.1 v]
          linarith
      · -- `v ∉ Vbad ∪ W`: `out_f v = 0`, `in_f v = 0`, `|N₂⁺(v)| ≥ r`!
        have hin0 : (∑ a, f a v) = 0 := sum_eq_zero fun a _ => hf_head_W a v hvW
        have hout0 : (∑ b, f v b) = 0 := sum_eq_zero fun b _ => by
          dsimp only [f]; simp only [hvB, hvW, false_and, ↓reduceIte]
        have hvN2 : r ≤ (secondOutN D v).card := by
          have h1 := hmin v
          have hne : (secondOutN D v).card ≠ r - 1 := fun heq => hvB (mem_filter.mpr ⟨mem_univ v, heq⟩)
          omega
        have hvN2R : (r : ℝ) ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast hvN2
        nlinarith [hst.1 v]
  -- Sum `hbal` over `U`!
  have hsum := sum_le_sum fun v (_ : v ∈ U) => hbal v
  rw [sum_sub_distrib] at hsum
  have hsp1 : (∑ v ∈ U, ∑ b, f v b) =
      (∑ v ∈ U, ∑ b ∈ U, f v b) + (∑ v ∈ U, ∑ b ∈ univ \ U, f v b) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => ?_
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ U)]
  have hsp2 : (∑ v ∈ U, ∑ a, f a v) =
      (∑ v ∈ U, ∑ a ∈ U, f a v) + (∑ v ∈ U, ∑ a ∈ univ \ U, f a v) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => ?_
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ U)]
  have hcn : (∑ v ∈ U, ∑ b ∈ U, f v b) = (∑ v ∈ U, ∑ a ∈ U, f a v) := sum_comm
  have hnn : 0 ≤ ∑ v ∈ U, ∑ a ∈ univ \ U, f a v :=
    sum_nonneg fun v _ => sum_nonneg fun a _ => hf_nn a v
  have hcut : (∑ v ∈ U, ∑ b ∈ univ \ U, f v b) ≤ c * ∑ v ∈ U, α v * ((outN D v \ U).card : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    calc
      ∑ b ∈ univ \ U, f v b ≤ ∑ b ∈ univ \ U, (if D v b then c * α v else 0) :=
        sum_le_sum fun b _ => hf_le v b
      _ = ((outN D v \ U).card : ℝ) * (c * α v) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hfilt : ((univ \ U).filter fun b => D v b) = outN D v \ U := by
          ext b; simp [mem_sdiff, mem_outN, and_comm]
        rw [hfilt]
      _ = c * (α v * ((outN D v \ U).card : ℝ)) := by ring
  linarith

/-- **Stationary-Weighted `WMF-1` for ALL Non-Regular Girth `≥ r - 1` (`r ≥ 5`) Digraphs:**
`∑ u ∈ U, α u * |outN D u ∩ U| ≤ ∑ u ∈ U, α u * |N₂⁺(u)|` for every `U ⊆ V`. -/
theorem wmf1_of_nonreg_girth_ge_sub_one {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 5 ≤ r) {α : V → ℝ} (hf : IsQFree D (r - 2)) (hreg : IsOutRegular D r)
    (hst : IsStationary D r α) (U : Finset V) :
    (∑ u ∈ U, α u * ((outN D u ∩ U).card : ℝ)) ≤
      ∑ u ∈ U, α u * ((secondOutN D u).card : ℝ) := by
  have hmf := weighted_mf_of_nonreg_girth_ge_sub_one hr hf hreg hst U
  have hrm1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hc_le : (1 : ℝ) / ((r - 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hrm1_pos]; exact_mod_cast (by omega : 1 ≤ r - 1)
  have hnn : 0 ≤ ∑ u ∈ U, α u * ((outN D u \ U).card : ℝ) :=
    sum_nonneg fun u _ => mul_nonneg (hst.1 u) (Nat.cast_nonneg _)
  have h1 : ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) * ∑ u ∈ U, α u * ((outN D u \ U).card : ℝ) ≤
      ∑ u ∈ U, α u * ((outN D u \ U).card : ℝ) := by nlinarith
  have hsplit : (∑ u ∈ U, α u * ((outN D u \ U).card : ℝ)) +
      (∑ u ∈ U, α u * ((outN D u ∩ U).card : ℝ)) = ∑ u ∈ U, α u * (r : ℝ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_add]
    congr 1
    have hnat := card_sdiff_add_card_inter (outN D u) U
    rw [hreg u] at hnat
    exact_mod_cast hnat
  have hsub : (∑ u ∈ U, α u * ((r : ℝ) - ((secondOutN D u).card : ℝ))) =
      (∑ u ∈ U, α u * (r : ℝ)) - (∑ u ∈ U, α u * ((secondOutN D u).card : ℝ)) := by
    simp only [mul_sub, sum_sub_distrib]
  linarith

/-- **`TargetB` (`∑ v, α v * |N₂⁺(v)| ≥ r`) for ALL Non-Regular Girth `≥ r - 1` (`r ≥ 5`) Digraphs
(`thm:nonreg-girth-r-minus-1`(ii)):** -/
theorem targetB_of_nonreg_girth_ge_sub_one {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 5 ≤ r) {α : V → ℝ} (hf : IsQFree D (r - 2)) (hreg : IsOutRegular D r)
    (hst : IsStationary D r α) :
    (r : ℝ) ≤ ∑ v, α v * ((secondOutN D v).card : ℝ) := by
  have hmf := weighted_mf_of_nonreg_girth_ge_sub_one hr hf hreg hst univ
  have hrhs : (∑ u : V, α u * ((outN D u \ univ).card : ℝ)) = 0 := by
    refine sum_eq_zero fun u _ => ?_
    have h0 : outN D u \ univ = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_univ _)
    rw [h0, card_empty, Nat.cast_zero, mul_zero]
  rw [hrhs, mul_zero] at hmf
  have hlhs : (∑ u : V, α u * ((r : ℝ) - ((secondOutN D u).card : ℝ))) =
      (r : ℝ) - ∑ u : V, α u * ((secondOutN D u).card : ℝ) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hst.2.1, one_mul]
  linarith

/-- **`TargetC` for ALL Non-Regular Girth `≥ r - 1` (`r ≥ 5`) Digraphs
(`thm:nonreg-girth-r-minus-1`(ii), NO IN-REGULARITY REQUIRED!):** -/
theorem targetC_of_nonreg_girth_ge_sub_one {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 5 ≤ r) {α : V → ℝ} (hf : IsQFree D (r - 2)) (hreg : IsOutRegular D r)
    (hst : IsStationary D r α) :
    TargetC D r α := by
  have hJ := theoremJ_stationary_inDeg (by omega : 0 < r) hreg hst
  have hB := targetB_of_nonreg_girth_ge_sub_one hr hf hreg hst
  have hsplit : (∑ v, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ))) =
      (∑ v, α v * ((inN D v).card : ℝ)) + (∑ v, α v * ((secondOutN D v).card : ℝ)) := by
    simp only [mul_add, sum_add_distrib]
  unfold TargetC
  linarith

/-- **FLAGSHIP STANDALONE COMPUTER-FREE PROOF OF FULL LITERAL `CH(3)` FOR ALL `r ≤ 5`
(`cor:ch3-r5`, RECOVERING HOÀNG–REED 1987 AT `q = 3` WITH ZERO REGULARITY & ZERO SEARCH!):**
Every finite loopless `3`-free digraph on `n ≤ 3r` vertices with minimum out-degree `r ∈ {1..5}`
contains a directed cycle of length at most `⌈n / r⌉`! -/
theorem literal_CH3_of_r_le_five {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hr5 : r ≤ 5)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (hsize : n ≤ 3 * r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases hr4 : r ≤ 4
  · exact literal_CH3_of_r_le_four hn hr hr4 hloop hdeg hsize
  have hr_eq : r = 5 := by omega
  subst hr_eq
  by_cases h2 : n ≤ 2 * 5
  · exact ch_q_le_two hn hr hloop hdeg h2
  have hq : 3 ≤ CH.ceilDiv n 5 := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have : NeZero n := ⟨hn.ne'⟩
  by_contra hbad
  have hfree : IsQFree (chAdj G n) 3 :=
    fun k hk h => ch_noCycle_to_isQFree hloop hbad k hk (h.trans hq)
  obtain ⟨D', _, hfree', hreg'⟩ :=
    exists_outReg_sub_q3 (chAdj G n) hfree (ch_minOutdeg_to_finset_card hdeg)
  obtain ⟨α, hst⟩ := exists_stationary_of_outReg hreg'
  have hTC : TargetC D' 5 α := targetC_of_nonreg_girth_ge_sub_one (by omega : 5 ≤ 5) hfree' hreg' hst
  have hgt := order_gt_three_mul_of_targetC hfree' hreg' hst.1 hst.2.1 hTC
  rw [Fintype.card_fin] at hgt
  omega

/-! ## Section 5.11: All-`r` Girth `≥ r - 1` (`r ≥ 5`) Closure of Regular `BwdTriOnlyFeasible`
    (`thm:bwd-girth-r-minus-1`, Including ALL `5`-Regular `3`-Free Digraphs!) -/

/-- **FLAGSHIP ALL-`r` GIRTH `≥ r - 1` (`r ≥ 5`) CLOSURE OF REGULAR `BwdTriOnlyFeasible`
(`thm:bwd-girth-r-minus-1`, INCLUDING ALL `5`-REGULAR `3`-FREE DIGRAPHS!):**
For every `r ≥ 5`, every finite `r`-regular digraph `D` of directed girth at least `r - 1`
satisfies `BwdTriOnlyFeasible D (fun _ => 1 / |V|)` unconditionally! -/
theorem bwdTriOnly_of_regular_girth_ge_sub_one [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} (hr : 5 ≤ r) (hf : IsQFree D (r - 2))
    (hreg : IsOutRegular D r) (hin : ∀ v, (inN D v).card = r) :
    BwdTriOnlyFeasible D (fun _ => (1 : ℝ) / (Fintype.card V : ℝ)) := by
  classical
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  have hf_rev : IsQFree (revAdj D) (r - 2) := isQFree_rev hf
  have hout_rev : ∀ v, outN (revAdj D) v = inN D v := fun v => by ext w; simp [mem_outN, mem_inN, revAdj]
  have hin_rev : ∀ v, inN (revAdj D) v = outN D v := fun v => by ext w; simp [mem_outN, mem_inN, revAdj]
  have hreg_rev : IsOutRegular (revAdj D) r := fun v => by rw [hout_rev v]; exact hin v
  have hin_rev_card : ∀ v, (inN (revAdj D) v).card = r := fun v => by rw [hin_rev v]; exact hreg v
  have hmin_rev : ∀ b : V, r - 1 ≤ (secondOutN (revAdj D) b).card :=
    fun b => girth_r_minus_1_min_secondOutN (by omega) hf_rev hreg_rev b
  let Vbadm : Finset V := univ.filter fun b => (secondOutN (revAdj D) b).card = r - 1
  -- Apply `girth_r_minus_1_cycle_surplus` to `revAdj D` to obtain `Cm b ⊆ inN D b` with acyclic `D[inN D x]`!
  have hCm_ex : ∀ b : V, ∃ C : Finset V,
      b ∈ Vbadm → C ⊆ inN D b ∧ r - 1 ≤ C.card ∧
        (∀ x ∈ C, r + 1 ≤ (secondOutN (revAdj D) x).card) ∧
        (∀ x ∈ C, (outN D x ∩ C).Nonempty) ∧
        (∀ x ∈ C, ∀ W ⊆ inN D x, W.Nonempty → ∃ y ∈ W, inN D y ∩ W = ∅) := by
    intro b
    by_cases hb : b ∈ Vbadm
    · obtain ⟨C, h1, h2, h3, h4, h5⟩ :=
        girth_r_minus_1_cycle_surplus hr hf_rev hreg_rev hin_rev_card (mem_filter.mp hb).2
      rw [hout_rev b] at h1
      refine ⟨C, fun _ => ⟨h1, h2, h3, ?_, ?_⟩⟩
      · intro x hx; have := h4 x hx; rwa [hin_rev x] at this
      · intro x hx W hW hWne
        obtain ⟨y, hyW, hy0⟩ := h5 x hx W (by rwa [hout_rev x]) hWne
        rw [hout_rev y] at hy0
        exact ⟨y, hyW, hy0⟩
    · exact ⟨∅, fun h => absurd h hb⟩
  choose Cm hCm using hCm_ex
  -- Reduce to exact `HALL-BWD` via `bwdTriOnly_of_hallBwd`!
  refine bwdTriOnly_of_hallBwd (fun _ => by positivity) fun S hSarc => ?_
  let Y : V → Finset V := fun c => (S.filter fun p => p.2 = c).image Prod.fst
  let Z : V → Finset V := fun c => (Y c ∪ (Y c).biUnion (inN D)) ∩ inN D c
  let N2S : Finset (V × V) := univ.filter fun q =>
    q.2 ∈ secondOutN D q.1 ∧
    ((∃ v, (q.1, v) ∈ S ∧ D v q.2) ∨ (∃ u, D q.1 u ∧ (u, q.2) ∈ S))
  let N2c : V → Finset V := fun c => (N2S.filter fun q => q.2 = c).image Prod.fst
  let T : Finset V := univ.filter fun c => (Y c).card = r
  let P : Finset V := univ.filter fun c => 1 ≤ (Y c).card ∧ (Y c).card ≤ r - 1
  let E : Finset V := univ.filter fun c => (Y c).card = 0
  let loc : V → ℤ := fun x => (((Y x).biUnion (inN D) \ Y x).card : ℤ) - ((Y x).card : ℤ)
  let Fnew : V → Finset V := fun c => (inN D c).biUnion Y \ inN D c
  have hYsub : ∀ c, Y c ⊆ inN D c := fun c u hu => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    obtain ⟨hpS, hp2⟩ := mem_filter.mp hp
    exact mem_inN.mpr (hp2 ▸ hSarc p hpS)
  have hYle : ∀ c, (Y c).card ≤ r := fun c => by rw [← hin c]; exact card_le_card (hYsub c)
  have hY_iff : ∀ c u, u ∈ Y c ↔ (u, c) ∈ S := fun c u => by
    simp only [Y, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hS, rfl⟩, rfl⟩; exact hS
    · intro hS; exact ⟨(u, c), ⟨hS, rfl⟩, rfl⟩
  have hSsum : S.card = ∑ c, (Y c).card := by
    have hpart : ∀ c, (Y c).card = (S.filter fun p => p.2 = c).card := fun c =>
      card_image_of_injOn fun p1 hp1 p2 hp2 heq =>
        Prod.ext heq ((mem_filter.mp hp1).2.trans (mem_filter.mp hp2).2.symm)
    simp_rw [hpart]
    exact Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := S) (t := univ) (fun _ _ => mem_univ _)
  have hN2sum : N2S.card = ∑ c, (N2c c).card := by
    have hpart : ∀ c, (N2c c).card = (N2S.filter fun q => q.2 = c).card := fun c =>
      card_image_of_injOn fun q1 hq1 q2 hq2 heq =>
        Prod.ext heq ((mem_filter.mp hq1).2.trans (mem_filter.mp hq2).2.symm)
    simp_rw [hpart]
    exact Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := N2S) (t := univ) (fun _ _ => mem_univ _)
  have hdTP : Disjoint T P := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2; omega
  have hdTE : Disjoint T E := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2; omega
  have hdPE : Disjoint P E := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2; omega
  have hdTPE : Disjoint (T ∪ P) E := Finset.disjoint_union_left.mpr ⟨hdTE, hdPE⟩
  have hcov : (T ∪ P) ∪ E = univ := by
    ext c; simp only [mem_union, mem_univ, iff_true, T, P, E, mem_filter, true_and]
    have := hYle c; omega
  have hPE_eq : univ \ T = P ∪ E := by
    ext c; simp only [mem_sdiff, mem_univ, true_and, mem_union, T, P, E, mem_filter]
    have := hYle c; omega
  -- **Master inequality (`eq:bwd-delta`):**
  have hdelta :
      (∑ b ∈ T, (((secondOutN (revAdj D) b).card : ℤ) - (r : ℤ))) +
      (∑ x ∈ P, loc x) + (∑ c ∈ E, ((Fnew c).card : ℤ)) ≤
      ((∑ c, (Z c).card : ℕ) : ℤ) + (N2S.card : ℤ) - 2 * (S.card : ℤ) := by
    have hpt : ∀ c : V,
        (if c ∈ T then (((secondOutN (revAdj D) c).card : ℤ) - (r : ℤ))
         else if c ∈ P then loc c else ((Fnew c).card : ℤ)) ≤
        ((Z c).card : ℤ) + ((N2c c).card : ℤ) - 2 * ((Y c).card : ℤ) := by
      intro c
      by_cases hcT : c ∈ T
      · simp only [hcT, ↓reduceIte]
        have hYc_eq : Y c = inN D c :=
          Finset.eq_of_subset_of_card_le (hYsub c) (by rw [hin c, (mem_filter.mp hcT).2])
        have hZc_eq : Z c = inN D c := by
          ext a; simp only [Z, mem_inter, mem_union, hYc_eq]
          exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
        have hN2m_sub : secondOutN (revAdj D) c ⊆ N2c c := by
          intro a ha
          obtain ⟨hne, hno, u, hcu, hua⟩ := mem_secondOutN.mp ha
          have huY : (u, c) ∈ S := (hY_iff c u).mp (hYc_eq.symm ▸ mem_inN.mpr hcu)
          refine mem_image.mpr ⟨(a, c), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩, rfl⟩
          · exact mem_secondOutN.mpr ⟨hne.symm, hno, u, hua, hcu⟩
          · exact Or.inr ⟨u, hua, huY⟩
        have h1 := card_le_card hN2m_sub
        rw [hZc_eq, hYc_eq, hin c]; omega
      · by_cases hcP : c ∈ P
        · simp only [hcT, hcP, ↓reduceIte]
          let Uc : Finset V := (Y c).biUnion (inN D) \ inN D c
          have hUc_sub : Uc ⊆ N2c c := by
            intro a ha
            obtain ⟨haBi, hanot⟩ := mem_sdiff.mp ha
            obtain ⟨u, huY, hau⟩ := mem_biUnion.mp haBi
            have hucS : (u, c) ∈ S := (hY_iff c u).mp huY
            have huc : D u c := hSarc (u, c) hucS
            have hau' : D a u := mem_inN.mp hau
            refine mem_image.mpr ⟨(a, c), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩, rfl⟩
            · refine mem_secondOutN.mpr ⟨?_, fun hac => hanot (mem_inN.mpr hac), u, hau', huc⟩
              intro heq; dsimp only at heq; exact isQFree_asymm (le_refl 2) hf2 hau' (heq ▸ huc)
            · exact Or.inr ⟨u, hau', hucS⟩
          have hdisjZU : Disjoint (Z c) Uc := by
            rw [Finset.disjoint_left]; intro a h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
          have hunion : Z c ∪ Uc = Y c ∪ ((Y c).biUnion (inN D) \ Y c) := by
            ext a; simp only [Z, Uc, mem_union, mem_inter, mem_sdiff]
            constructor
            · rintro (⟨h1 | h2, _⟩ | ⟨h2, _⟩)
              · exact Or.inl h1
              · by_cases haY : a ∈ Y c
                · exact Or.inl haY
                · exact Or.inr ⟨h2, haY⟩
              · by_cases haY : a ∈ Y c
                · exact Or.inl haY
                · exact Or.inr ⟨h2, haY⟩
            · rintro (haY | ⟨h2, _⟩)
              · exact Or.inl ⟨Or.inl haY, hYsub c haY⟩
              · by_cases hac : a ∈ inN D c
                · exact Or.inl ⟨Or.inr h2, hac⟩
                · exact Or.inr ⟨h2, hac⟩
          have hcard_eq : (Z c).card + Uc.card = (Y c).card + ((Y c).biUnion (inN D) \ Y c).card := by
            rw [← card_union_of_disjoint hdisjZU, hunion, card_union_of_disjoint disjoint_sdiff]
          have h1 := card_le_card hUc_sub
          dsimp only [loc]; omega
        · simp only [hcT, hcP, ↓reduceIte]
          have hY0 : (Y c).card = 0 := by
            have := hYle c
            have h1 : (Y c).card ≠ r := fun h => hcT (mem_filter.mpr ⟨mem_univ c, h⟩)
            have h2 : ¬ (1 ≤ (Y c).card ∧ (Y c).card ≤ r - 1) := fun h => hcP (mem_filter.mpr ⟨mem_univ c, h⟩)
            omega
          have hFsub : Fnew c ⊆ N2c c := by
            intro a ha
            obtain ⟨haBi, hanot⟩ := mem_sdiff.mp ha
            obtain ⟨v, hvc, havY⟩ := mem_biUnion.mp haBi
            have havS : (a, v) ∈ S := (hY_iff v a).mp havY
            have hav : D a v := hSarc (a, v) havS
            have hvc' : D v c := mem_inN.mp hvc
            refine mem_image.mpr ⟨(a, c), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩, rfl⟩
            · refine mem_secondOutN.mpr ⟨?_, fun hac => hanot (mem_inN.mpr hac), v, hav, hvc'⟩
              intro heq; dsimp only at heq; exact isQFree_asymm (le_refl 2) hf2 hav (heq ▸ hvc')
            · exact Or.inl ⟨v, havS, hvc'⟩
          have h1 := card_le_card hFsub
          rw [hY0]; omega
    have hsum := sum_le_sum fun c (_ : c ∈ univ) => hpt c
    have hRHS : (∑ c, (((Z c).card : ℤ) + ((N2c c).card : ℤ) - 2 * ((Y c).card : ℤ))) =
        ((∑ c, (Z c).card : ℕ) : ℤ) + (N2S.card : ℤ) - 2 * (S.card : ℤ) := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]; rw [hSsum, hN2sum]; push_cast; rfl
    have hLHS :
        (∑ c : V, if c ∈ T then (((secondOutN (revAdj D) c).card : ℤ) - (r : ℤ))
         else if c ∈ P then loc c else ((Fnew c).card : ℤ)) =
        (∑ b ∈ T, (((secondOutN (revAdj D) b).card : ℤ) - (r : ℤ))) +
        (∑ x ∈ P, loc x) + (∑ c ∈ E, ((Fnew c).card : ℤ)) := by
      conv_lhs => rw [← hcov]
      rw [sum_union hdTPE, sum_union hdTP]
      congr 1
      · congr 1
        · exact sum_congr rfl fun c hc => by simp only [hc, ↓reduceIte]
        · exact sum_congr rfl fun c hc => by
            have hNT : c ∉ T := Finset.disjoint_right.mp hdTP hc
            simp only [hNT, hc, ↓reduceIte]
      · exact sum_congr rfl fun c hc => by
          have hNT : c ∉ T := Finset.disjoint_right.mp hdTE hc
          have hNP : c ∉ P := Finset.disjoint_right.mp hdPE hc
          simp only [hNT, hNP, ↓reduceIte]
    linarith
  -- **Step 1 (Integer flow bound on `T` + Partition of `P` + No-`P0` lemma):**
  let debt : V → ℕ := fun x => ((outN D x ∩ T).filter fun b => b ∈ Vbadm ∧ x ∈ Cm b).card
  have hdebt_le_outT : ∀ x, debt x ≤ (outN D x ∩ T).card := fun x => card_le_card (filter_subset _ _)
  have hdebt_le_rm1 : ∀ x, debt x ≤ r - 1 := by
    intro x
    by_cases h0 : debt x = 0
    · omega
    · obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < debt x)
      obtain ⟨hb0B, hxC0⟩ := (mem_filter.mp hb0).2
      obtain ⟨xsucc, hxsucc⟩ := (hCm b0 hb0B).2.2.2.1 x hxC0
      have hxsucc_out : xsucc ∈ outN D x := (mem_inter.mp hxsucc).1
      have hxsucc_notB : xsucc ∉ Vbadm := fun hb => by
        have h1 := (hCm b0 hb0B).2.2.1 xsucc (mem_inter.mp hxsucc).2
        have h2 := (mem_filter.mp hb).2; omega
      have hsub : ((outN D x ∩ T).filter fun b => b ∈ Vbadm ∧ x ∈ Cm b) ⊆ (outN D x).erase xsucc := by
        intro b hb
        refine mem_erase.mpr ⟨fun heq => hxsucc_notB (heq ▸ (mem_filter.mp hb).2.1),
          (mem_inter.mp (mem_filter.mp hb).1).1⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem hxsucc_out, hreg x] at hle
      exact hle
  have hT_debt :
      ((r - 1 : ℕ) : ℤ) * (∑ b ∈ T, ((r : ℤ) - ((secondOutN (revAdj D) b).card : ℤ))) ≤
        ∑ x ∈ P ∪ E, (debt x : ℤ) := by
    let g : V → V → ℤ := fun x b => if b ∈ Vbadm ∧ x ∈ Cm b then 1 else 0
    have hpt_g : ∀ v : V,
        ((r - 1 : ℕ) : ℤ) * ((r : ℤ) - ((secondOutN (revAdj D) v).card : ℤ)) ≤
        (∑ x, g x v) - (∑ b, g v b) := by
      intro v
      by_cases hvB : v ∈ Vbadm
      · have hcard : (secondOutN (revAdj D) v).card = r - 1 := (mem_filter.mp hvB).2
        have hin_g : (∑ x, g x v) = ((Cm v).card : ℤ) := by
          have h1 : (∑ x, g x v) = ∑ x, if x ∈ Cm v then (1 : ℤ) else 0 :=
            sum_congr rfl fun x _ => by simp [g, hvB]
          rw [h1, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          have hfilt : (univ.filter fun x => x ∈ Cm v) = Cm v := by ext x; simp
          rw [hfilt]
        have hout_g : (∑ b, g v b) = 0 := sum_eq_zero fun b _ => by
          dsimp only [g]; split_ifs with h
          · have := (hCm b h.1).2.2.1 v h.2; omega
          · rfl
        have hCge := (hCm v hvB).2.1
        rw [hin_g, hout_g, hcard]
        have hdiff : ((r : ℤ) - ((r - 1 : ℕ) : ℤ)) = 1 := by omega
        rw [hdiff, mul_one, sub_zero]; exact_mod_cast hCge
      · have hin_g : (∑ x, g x v) = 0 := sum_eq_zero fun x _ => by simp [g, hvB]
        by_cases hhit : ∃ b ∈ Vbadm, v ∈ Cm b
        · obtain ⟨b0, hb0B, hvC0⟩ := hhit
          have hvN2 : r + 1 ≤ (secondOutN (revAdj D) v).card := (hCm b0 hb0B).2.2.1 v hvC0
          obtain ⟨vsucc, hvsucc⟩ := (hCm b0 hb0B).2.2.2.1 v hvC0
          have hvsucc_out : vsucc ∈ outN D v := (mem_inter.mp hvsucc).1
          have hvsucc_notB : vsucc ∉ Vbadm := fun hb => by
            have h1 := (hCm b0 hb0B).2.2.1 vsucc (mem_inter.mp hvsucc).2
            have h2 := (mem_filter.mp hb).2; omega
          have hsub : (univ.filter fun b => b ∈ Vbadm ∧ v ∈ Cm b) ⊆ (outN D v).erase vsucc := by
            intro b hb
            obtain ⟨hbB, hvC⟩ := (mem_filter.mp hb).2
            refine mem_erase.mpr ⟨fun heq => hvsucc_notB (heq ▸ hbB),
              mem_outN.mpr (mem_inN.mp ((hCm b hbB).1 hvC))⟩
          have hout_le : (∑ b, g v b) ≤ ((r - 1 : ℕ) : ℤ) := by
            have h1 : (∑ b, g v b) = ((univ.filter fun b => b ∈ Vbadm ∧ v ∈ Cm b).card : ℤ) := by
              dsimp only [g]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
            rw [h1]
            have h2 := card_le_card hsub
            rw [card_erase_of_mem hvsucc_out, hreg v] at h2
            exact_mod_cast h2
          have hneg : ((r - 1 : ℕ) : ℤ) * ((r : ℤ) - ((secondOutN (revAdj D) v).card : ℤ)) ≤ -((r - 1 : ℕ) : ℤ) := by
            have : ((r : ℤ) - ((secondOutN (revAdj D) v).card : ℤ)) ≤ -1 := by omega
            nlinarith
          linarith
        · push Not at hhit
          have hout_g : (∑ b, g v b) = 0 := sum_eq_zero fun b _ => by
            dsimp only [g]; split_ifs with h
            · exact absurd h.2 (hhit b h.1)
            · rfl
          have hge : r ≤ (secondOutN (revAdj D) v).card := by
            have h1 := hmin_rev v
            have hne : (secondOutN (revAdj D) v).card ≠ r - 1 :=
              fun heq => hvB (mem_filter.mpr ⟨mem_univ v, heq⟩)
            omega
          have : ((r : ℤ) - ((secondOutN (revAdj D) v).card : ℤ)) ≤ 0 := by omega
          nlinarith
    have hsum_g := sum_le_sum fun v (_ : v ∈ T) => hpt_g v
    rw [← mul_sum] at hsum_g
    have hRsub : (∑ v ∈ T, ((∑ x, g x v) - (∑ b, g v b))) =
        (∑ v ∈ T, ∑ x, g x v) - (∑ v ∈ T, ∑ b, g v b) := by rw [sum_sub_distrib]
    rw [hRsub] at hsum_g
    have hsp1 : (∑ v ∈ T, ∑ x, g x v) = (∑ v ∈ T, ∑ x ∈ T, g x v) + (∑ v ∈ T, ∑ x ∈ univ \ T, g x v) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => ?_
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ T)]
    have hsp2 : (∑ v ∈ T, ∑ b, g v b) = (∑ v ∈ T, ∑ b ∈ T, g v b) + (∑ v ∈ T, ∑ b ∈ univ \ T, g v b) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => ?_
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ T)]
    have hcn : (∑ v ∈ T, ∑ x ∈ T, g x v) = (∑ v ∈ T, ∑ b ∈ T, g v b) := sum_comm
    have hnn : 0 ≤ ∑ v ∈ T, ∑ b ∈ univ \ T, g v b :=
      sum_nonneg fun v _ => sum_nonneg fun b _ => by dsimp only [g]; split_ifs <;> norm_num
    have hcut_eq : (∑ v ∈ T, ∑ x ∈ univ \ T, g x v) = ∑ x ∈ P ∪ E, (debt x : ℤ) := by
      rw [sum_comm, hPE_eq]
      refine sum_congr rfl fun x _ => ?_
      dsimp only [g, debt]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext b; simp only [mem_filter, mem_inter, mem_outN]
      constructor
      · rintro ⟨hbT, hbB, hxC⟩; exact ⟨⟨mem_inN.mp ((hCm b hbB).1 hxC), hbT⟩, hbB, hxC⟩
      · rintro ⟨⟨_, hbT⟩, hbB, hxC⟩; exact ⟨hbT, hbB, hxC⟩
    linarith
  -- Properties of `loc` on `P`:
  have hloc_of_src : ∀ x ∈ P, (∃ y ∈ Y x, inN D y ∩ Y x = ∅) →
      (r : ℤ) - ((Y x).card : ℤ) ≤ loc x := by
    intro x _ ⟨y, hyY, h0⟩
    have hsub : inN D y ⊆ (Y x).biUnion (inN D) \ Y x := fun a ha => by
      refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨y, hyY, ha⟩, fun haY => ?_⟩
      have : a ∈ inN D y ∩ Y x := mem_inter.mpr ⟨ha, haY⟩
      rw [h0] at this; exact Finset.notMem_empty a this
    have hle := card_le_card hsub
    rw [hin y] at hle
    dsimp only [loc]; omega
  have hloc_ge0 : ∀ x ∈ P, 0 ≤ loc x := by
    intro x hxP
    obtain ⟨hY1, hYr⟩ := (mem_filter.mp hxP).2
    by_cases hsrc : ∃ y ∈ Y x, inN D y ∩ Y x = ∅
    · have := hloc_of_src x hxP hsrc; omega
    · push Not at hsrc
      have hYne : (Y x).Nonempty := Finset.card_pos.mp (by omega)
      have hnosink_rev : ∀ y ∈ Y x, (outN (revAdj D) y ∩ Y x).Nonempty := fun y hy => by
        rw [hout_rev y]; exact hsrc y hy
      obtain ⟨L, cyc, hLge, hLle, hinj, hcycY, hcycD, hchord⟩ :=
        exists_min_cycle_in_noSink hf_rev hYne hnosink_rev
      have hLeq : L = r - 1 := by omega
      have hYcard : (Y x).card = r - 1 := by omega
      subst hLeq
      have hYeq : univ.image cyc = Y x :=
        Finset.eq_of_subset_of_card_le
          (fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hcycY i)
          (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hYcard])
      let i0 : Fin (r - 1) := ⟨0, by omega⟩
      let next0 : Fin (r - 1) := ⟨(i0.1 + 1) % (r - 1), Nat.mod_lt _ (by omega)⟩
      have hinter1 : inN D (cyc i0) ∩ Y x = {cyc next0} := by
        ext z; simp only [mem_inter, mem_inN, mem_singleton]
        constructor
        · rintro ⟨hzi, hzY⟩
          rw [← hYeq] at hzY; obtain ⟨j, _, rfl⟩ := mem_image.mp hzY
          rcases hchord i0 j hzi with hge | hnext
          · have hmod_lt : (i0.1 + (r - 1) - j.1) % (r - 1) < r - 1 := Nat.mod_lt _ (by omega)
            have hmod_eq : (i0.1 + (r - 1) - j.1) % (r - 1) = (r - 1) - 1 := by omega
            exact congrArg cyc (Fin.ext ((mod_sub_eq_iff i0.2 j.2 (by omega) (by omega)).mp hmod_eq))
          · exact congrArg cyc (Fin.ext hnext)
        · rintro rfl; exact ⟨hcycD i0, hcycY _⟩
      have hsub : inN D (cyc i0) \ Y x ⊆ (Y x).biUnion (inN D) \ Y x := fun a ha =>
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨cyc i0, hcycY i0, (mem_sdiff.mp ha).1⟩, (mem_sdiff.mp ha).2⟩
      have hsd := card_sdiff_add_card_inter (inN D (cyc i0)) (Y x)
      rw [hin (cyc i0), hinter1, card_singleton] at hsd
      have hle := card_le_card hsub
      dsimp only [loc]; omega
  have hloc_small : ∀ x ∈ P, (Y x).card ≤ r - 2 → 2 ≤ loc x := by
    intro x hxP hle
    obtain ⟨hY1, _⟩ := (mem_filter.mp hxP).2
    obtain ⟨y, hyY, h0⟩ := exists_sink_of_isQFree_card_le hf_rev (S := Y x) (Finset.card_pos.mp (by omega)) hle
    rw [hout_rev y] at h0
    have := hloc_of_src x hxP ⟨y, hyY, h0⟩; omega
  let P0 : Finset V := P.filter fun x => loc x = 0
  let P1 : Finset V := P.filter fun x => loc x = 1
  let Prich : Finset V := P.filter fun x => (Y x).card = 1
  let Pmid : Finset V := P.filter fun x => 2 ≤ loc x ∧ (Y x).card ≠ 1
  have hPrich_loc : ∀ x ∈ Prich, ((r - 1 : ℕ) : ℤ) ≤ loc x := by
    intro x hx
    have hxP : x ∈ P := (mem_filter.mp hx).1
    have hY1 : (Y x).card = 1 := (mem_filter.mp hx).2
    obtain ⟨y, hyY, h0⟩ := exists_sink_of_isQFree_card_le hf_rev (S := Y x) (Finset.card_pos.mp (by omega)) (by omega)
    rw [hout_rev y] at h0
    have := hloc_of_src x hxP ⟨y, hyY, h0⟩; omega
  have hP0_card : ∀ x ∈ P0, (Y x).card = r - 1 := fun x hx => by
    have hxP := (mem_filter.mp hx).1; have hloc0 := (mem_filter.mp hx).2
    have hle := (mem_filter.mp hxP).2.2
    by_contra hne; have := hloc_small x hxP (by omega); omega
  have hP1_card : ∀ x ∈ P1, (Y x).card = r - 1 := fun x hx => by
    have hxP := (mem_filter.mp hx).1; have hloc1 := (mem_filter.mp hx).2
    have hle := (mem_filter.mp hxP).2.2
    by_contra hne; have := hloc_small x hxP (by omega); omega
  have hP0_nosrc : ∀ x ∈ P0, ∀ y ∈ Y x, (inN D y ∩ Y x).Nonempty := by
    intro x hx y hy
    by_contra hemp
    have h0 : inN D y ∩ Y x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hxP := (mem_filter.mp hx).1; have hloc0 := (mem_filter.mp hx).2
    have := hloc_of_src x hxP ⟨y, hy, h0⟩
    have := (mem_filter.mp hxP).2.2; omega
  -- **No-`P0` Lemma (`debt x = 0` for all `x ∈ P0`!):**
  have hdebt_P0 : ∀ x ∈ P0, debt x = 0 := by
    intro x hxP0
    by_contra hne
    obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < debt x)
    obtain ⟨hb0B, hxC0⟩ := (mem_filter.mp hb0).2
    have hYcard := hP0_card x hxP0
    obtain ⟨y, hyY, hy0⟩ := (hCm b0 hb0B).2.2.2.2 x hxC0 (Y x) (hYsub x) (Finset.card_pos.mp (by omega))
    obtain ⟨z, hz⟩ := hP0_nosrc x hxP0 y hyY
    rw [hy0] at hz; exact Finset.notMem_empty z hz
  -- **Step 2 (Eulerian cut-balance on `E` and `Phi` accounting on `P`):**
  let Phi : V → ℤ := fun x => ((r - 1 : ℕ) : ℤ) * loc x - (debt x : ℤ) - ((outN D x ∩ E).card : ℤ)
  let P1s : Finset V := P1.filter fun x => Phi x < 0
  have hP1s_sub_P1 : P1s ⊆ P1 := filter_subset _ _
  have hdebt_E_le_r : ∀ x : V, (debt x : ℤ) + ((outN D x ∩ E).card : ℤ) ≤ (r : ℤ) := by
    intro x
    have h1 := hdebt_le_outT x
    have hd : Disjoint (outN D x ∩ T) (outN D x ∩ E) :=
      Disjoint.mono inter_subset_right inter_subset_right hdTE
    have h2 : (outN D x ∩ T).card + (outN D x ∩ E).card ≤ r := by
      rw [← card_union_of_disjoint hd, ← hreg x]
      exact card_le_card (union_subset inter_subset_left inter_subset_left)
    omega
  have hcx_ex : ∀ x : V, ∃ c : V, x ∈ P1s → c ∈ outN D x ∩ E := by
    intro x
    by_cases hx : x ∈ P1s
    · have hlt : Phi x < 0 := (mem_filter.mp hx).2
      have hloc1 : loc x = 1 := (mem_filter.mp (hP1s_sub_P1 hx)).2
      have hdle : debt x ≤ r - 1 := hdebt_le_rm1 x
      have hpos : 0 < (outN D x ∩ E).card := by dsimp only [Phi] at hlt; rw [hloc1, mul_one] at hlt; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
      exact ⟨c, fun _ => hc⟩
    · exact ⟨Classical.arbitrary V, fun h => absurd h hx⟩
  choose cx hcx using hcx_ex
  -- Eulerian cut-balance on `E`:
  have hE_cut :
      (∑ x ∈ E, ((outN D x ∩ T).card : ℤ)) + (∑ x ∈ P, ((inN D x ∩ E).card : ℤ)) =
      (∑ c ∈ E, ((inN D c ∩ T).card : ℤ)) + (∑ x ∈ P, ((outN D x ∩ E).card : ℤ)) := by
    have hbalE : (∑ x ∈ E, ((outN D x \ E).card : ℤ)) = ∑ c ∈ E, ((inN D c \ E).card : ℤ) := by
      have h1 : (∑ x ∈ E, ((outN D x \ E).card : ℤ)) + (∑ x ∈ E, ((outN D x ∩ E).card : ℤ)) =
          ∑ _x ∈ E, (r : ℤ) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
        have h := card_sdiff_add_card_inter (outN D x) E; rw [hreg x] at h; exact_mod_cast h
      have h2 : (∑ c ∈ E, ((inN D c \ E).card : ℤ)) + (∑ c ∈ E, ((inN D c ∩ E).card : ℤ)) =
          ∑ _c ∈ E, (r : ℤ) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun c _ => ?_
        have h := card_sdiff_add_card_inter (inN D c) E; rw [hin c] at h; exact_mod_cast h
      have h3 : (∑ x ∈ E, ((outN D x ∩ E).card : ℤ)) = ∑ c ∈ E, ((inN D c ∩ E).card : ℤ) := by
        have hA : (∑ x ∈ E, ((outN D x ∩ E).card : ℤ)) = ∑ x ∈ E, ∑ c ∈ E, if D x c then (1 : ℤ) else 0 := by
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext c; simp [mem_inter, mem_outN, and_comm]
        have hB : (∑ c ∈ E, ((inN D c ∩ E).card : ℤ)) = ∑ c ∈ E, ∑ x ∈ E, if D x c then (1 : ℤ) else 0 := by
          refine sum_congr rfl fun c _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext x; simp [mem_inter, mem_inN, and_comm]
        rw [hA, hB, sum_comm]
      linarith
    have hsplit_out : ∀ x ∈ E, ((outN D x \ E).card : ℤ) =
        ((outN D x ∩ T).card : ℤ) + ((outN D x ∩ P).card : ℤ) := fun x _ => by
      have heq : outN D x \ E = (outN D x ∩ T) ∪ (outN D x ∩ P) := by
        ext z; simp only [mem_sdiff, mem_union, mem_inter]
        have hz : z ∈ (T ∪ P) ∪ E := hcov.symm ▸ mem_univ z
        constructor
        · rintro ⟨hzO, hzNE⟩
          rcases mem_union.mp hz with hTP | hE
          · rcases mem_union.mp hTP with hT | hP
            · exact Or.inl ⟨hzO, hT⟩
            · exact Or.inr ⟨hzO, hP⟩
          · exact absurd hE hzNE
        · rintro (⟨hzO, hT⟩ | ⟨hzO, hP⟩)
          · exact ⟨hzO, Finset.disjoint_left.mp hdTE hT⟩
          · exact ⟨hzO, Finset.disjoint_left.mp hdPE hP⟩
      have hd : Disjoint (outN D x ∩ T) (outN D x ∩ P) :=
        Disjoint.mono inter_subset_right inter_subset_right hdTP
      rw [heq, card_union_of_disjoint hd]; push_cast; rfl
    have hsplit_in : ∀ c ∈ E, ((inN D c \ E).card : ℤ) =
        ((inN D c ∩ T).card : ℤ) + ((inN D c ∩ P).card : ℤ) := fun c _ => by
      have heq : inN D c \ E = (inN D c ∩ T) ∪ (inN D c ∩ P) := by
        ext z; simp only [mem_sdiff, mem_union, mem_inter]
        have hz : z ∈ (T ∪ P) ∪ E := hcov.symm ▸ mem_univ z
        constructor
        · rintro ⟨hzI, hzNE⟩
          rcases mem_union.mp hz with hTP | hE
          · rcases mem_union.mp hTP with hT | hP
            · exact Or.inl ⟨hzI, hT⟩
            · exact Or.inr ⟨hzI, hP⟩
          · exact absurd hE hzNE
        · rintro (⟨hzI, hT⟩ | ⟨hzI, hP⟩)
          · exact ⟨hzI, Finset.disjoint_left.mp hdTE hT⟩
          · exact ⟨hzI, Finset.disjoint_left.mp hdPE hP⟩
      have hd : Disjoint (inN D c ∩ T) (inN D c ∩ P) :=
        Disjoint.mono inter_subset_right inter_subset_right hdTP
      rw [heq, card_union_of_disjoint hd]; push_cast; rfl
    have hswap1 : (∑ x ∈ E, ((outN D x ∩ P).card : ℤ)) = ∑ x ∈ P, ((inN D x ∩ E).card : ℤ) := by
      have hA : (∑ x ∈ E, ((outN D x ∩ P).card : ℤ)) = ∑ x ∈ E, ∑ y ∈ P, if D x y then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext y; simp [mem_inter, mem_outN, and_comm]
      have hB : (∑ y ∈ P, ((inN D y ∩ E).card : ℤ)) = ∑ y ∈ P, ∑ x ∈ E, if D x y then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext x; simp [mem_inter, mem_inN, and_comm]
      rw [hA, hB, sum_comm]
    have hswap2 : (∑ c ∈ E, ((inN D c ∩ P).card : ℤ)) = ∑ x ∈ P, ((outN D x ∩ E).card : ℤ) := by
      have hA : (∑ c ∈ E, ((inN D c ∩ P).card : ℤ)) = ∑ c ∈ E, ∑ x ∈ P, if D x c then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun c _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext x; simp [mem_inter, mem_inN, and_comm]
      have hB : (∑ x ∈ P, ((outN D x ∩ E).card : ℤ)) = ∑ x ∈ P, ∑ c ∈ E, if D x c then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext c; simp [mem_inter, mem_outN, and_comm]
      rw [hA, hB, sum_comm]
    rw [sum_congr rfl hsplit_out, sum_add_distrib, sum_congr rfl hsplit_in, sum_add_distrib] at hbalE
    linarith
  -- Disjointness & cover of `P = ((P0 ∪ P1) ∪ Prich) ∪ Pmid`:
  have hdP01 : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hdP0r : Disjoint P0 Prich := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (mem_filter.mp h1).2; have := hPrich_loc x h2; omega
  have hdP1r : Disjoint P1 Prich := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (mem_filter.mp h1).2; have := hPrich_loc x h2; omega
  have hdP01r : Disjoint (P0 ∪ P1) Prich := Finset.disjoint_union_left.mpr ⟨hdP0r, hdP1r⟩
  have hdP01rm : Disjoint ((P0 ∪ P1) ∪ Prich) Pmid := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨hloc2, hYne1⟩ := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h01 | hr'
    · rcases mem_union.mp h01 with h0 | h1'
      · have := (mem_filter.mp h0).2; omega
      · have := (mem_filter.mp h1').2; omega
    · exact hYne1 (mem_filter.mp hr').2
  have hPcov : ((P0 ∪ P1) ∪ Prich) ∪ Pmid = P := by
    ext x; simp only [mem_union, P0, P1, Prich, Pmid, mem_filter]
    constructor
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hxP
      have hge0 := hloc_ge0 x hxP
      by_cases h0 : loc x = 0
      · exact Or.inl (Or.inl (Or.inl ⟨hxP, h0⟩))
      · by_cases h1 : loc x = 1
        · exact Or.inl (Or.inl (Or.inr ⟨hxP, h1⟩))
        · by_cases hr1 : (Y x).card = 1
          · exact Or.inl (Or.inr ⟨hxP, hr1⟩)
          · exact Or.inr ⟨hxP, by omega, hr1⟩
  have hPhi_sum :
      (∑ x ∈ Prich, ((outN D x ∩ (P0 ∪ P1s)).card : ℤ)) -
      (∑ x ∈ P0, ((outN D x ∩ E).card : ℤ)) - (P1s.card : ℤ) ≤ ∑ x ∈ P, Phi x := by
    rw [← hPcov, sum_union hdP01rm, sum_union hdP01r, sum_union hdP01]
    have hPmid_nn : 0 ≤ ∑ x ∈ Pmid, Phi x := sum_nonneg fun x hx => by
      have hloc2 : 2 ≤ loc x := (mem_filter.mp hx).2.1
      have hle := hdebt_E_le_r x
      have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      dsimp only [Phi]; rw [hr1]; nlinarith
    have hPrich_ge : (∑ x ∈ Prich, ((outN D x ∩ (P0 ∪ P1s)).card : ℤ)) ≤ ∑ x ∈ Prich, Phi x :=
      sum_le_sum fun x hx => by
        have hlocr := hPrich_loc x hx
        have hle := hdebt_E_le_r x
        have hout_le : (outN D x ∩ (P0 ∪ P1s)).card ≤ r := by rw [← hreg x]; exact card_le_card inter_subset_left
        have hsq : (r : ℤ) + (r : ℤ) ≤ ((r - 1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) := by
          have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
          rw [hr1]; nlinarith
        dsimp only [Phi]; nlinarith
    have hP1_ge : -(P1s.card : ℤ) ≤ ∑ x ∈ P1, Phi x := by
      have hsp : P1 = P1s ∪ (P1 \ P1s) := (union_sdiff_of_subset hP1s_sub_P1).symm
      rw [hsp, sum_union disjoint_sdiff]
      have hnn : 0 ≤ ∑ x ∈ P1 \ P1s, Phi x := sum_nonneg fun x hx => by
        have hnot : x ∉ P1s := (mem_sdiff.mp hx).2
        have hx1 : x ∈ P1 := (mem_sdiff.mp hx).1
        by_contra hlt; exact hnot (mem_filter.mpr ⟨hx1, by omega⟩)
      have hs_ge : -(P1s.card : ℤ) ≤ ∑ x ∈ P1s, Phi x := by
        calc
          -(P1s.card : ℤ) = ∑ _x ∈ P1s, (-1 : ℤ) := by rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ x ∈ P1s, Phi x := sum_le_sum fun x hx => by
            have hloc1 : loc x = 1 := (mem_filter.mp (hP1s_sub_P1 hx)).2
            have hle := hdebt_E_le_r x
            dsimp only [Phi]; rw [hloc1, mul_one]; omega
      linarith
    have hP0_eq : (∑ x ∈ P0, Phi x) = -(∑ x ∈ P0, ((outN D x ∩ E).card : ℤ)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x hx => by
        dsimp only [Phi]; rw [(mem_filter.mp hx).2, hdebt_P0 x hx]; ring
    linarith
  -- Define `Achg c` for `c ∈ E`!
  let Achg : V → ℕ := fun c =>
    (inN D c ∩ T).card + (inN D c ∩ P0).card + (P1s.filter fun x => cx x = c).card
  have hAchg_sum : (∑ c ∈ E, (Achg c : ℤ)) =
      (∑ c ∈ E, ((inN D c ∩ T).card : ℤ)) +
      (∑ x ∈ P0, ((outN D x ∩ E).card : ℤ)) + (P1s.card : ℤ) := by
    have h1 : (∑ c ∈ E, (Achg c : ℤ)) =
        (∑ c ∈ E, ((inN D c ∩ T).card : ℤ)) +
        (∑ c ∈ E, ((inN D c ∩ P0).card : ℤ)) +
        (∑ c ∈ E, ((P1s.filter fun x => cx x = c).card : ℤ)) := by
      simp only [Achg, Nat.cast_add, sum_add_distrib]
    have h2 : (∑ c ∈ E, ((inN D c ∩ P0).card : ℤ)) = ∑ x ∈ P0, ((outN D x ∩ E).card : ℤ) := by
      have hA : (∑ c ∈ E, ((inN D c ∩ P0).card : ℤ)) = ∑ c ∈ E, ∑ x ∈ P0, if D x c then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun c _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext x; simp [mem_inter, mem_inN, and_comm]
      have hB : (∑ x ∈ P0, ((outN D x ∩ E).card : ℤ)) = ∑ x ∈ P0, ∑ c ∈ E, if D x c then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext c; simp [mem_inter, mem_outN, and_comm]
      rw [hA, hB, sum_comm]
    have h3 : (∑ c ∈ E, ((P1s.filter fun x => cx x = c).card : ℤ)) = (P1s.card : ℤ) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := cx) (s := P1s) (t := E)
        (fun x hx => (mem_inter.mp (hcx x hx)).2)
      exact_mod_cast hfib.symm
    linarith
  have hEP_in_ge :
      (∑ x ∈ P0 ∪ P1s, ((inN D x ∩ (E ∪ Prich)).card : ℤ)) ≤
      (∑ x ∈ P, ((inN D x ∩ E).card : ℤ)) +
      (∑ x ∈ Prich, ((outN D x ∩ (P0 ∪ P1s)).card : ℤ)) := by
    have hdEr : Disjoint E Prich := Disjoint.mono_right (filter_subset _ _) hdPE.symm
    have hsp : ∀ x ∈ P0 ∪ P1s, ((inN D x ∩ (E ∪ Prich)).card : ℤ) =
        ((inN D x ∩ E).card : ℤ) + ((inN D x ∩ Prich).card : ℤ) := fun x _ => by
      rw [inter_union_distrib_left, card_union_of_disjoint
        (Disjoint.mono inter_subset_right inter_subset_right hdEr)]
      push_cast; rfl
    rw [sum_congr rfl hsp, sum_add_distrib]
    have hsubP : P0 ∪ P1s ⊆ P := union_subset (filter_subset _ _) (hP1s_sub_P1.trans (filter_subset _ _))
    have h1 : (∑ x ∈ P0 ∪ P1s, ((inN D x ∩ E).card : ℤ)) ≤ ∑ x ∈ P, ((inN D x ∩ E).card : ℤ) :=
      sum_le_sum_of_subset_of_nonneg hsubP fun _ _ _ => Nat.cast_nonneg _
    have h2 : (∑ x ∈ P0 ∪ P1s, ((inN D x ∩ Prich).card : ℤ)) =
        ∑ y ∈ Prich, ((outN D y ∩ (P0 ∪ P1s)).card : ℤ) := by
      have hA : (∑ x ∈ P0 ∪ P1s, ((inN D x ∩ Prich).card : ℤ)) =
          ∑ x ∈ P0 ∪ P1s, ∑ y ∈ Prich, if D y x then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext y; simp [mem_inter, mem_inN, and_comm]
      have hB : (∑ y ∈ Prich, ((outN D y ∩ (P0 ∪ P1s)).card : ℤ)) =
          ∑ y ∈ Prich, ∑ x ∈ P0 ∪ P1s, if D y x then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext x; simp [mem_inter, mem_outN, and_comm]
      rw [hA, hB, sum_comm]
    linarith
  -- Combine into `eq:bwd-final`!
  have hfinal_int :
      ((r - 1 : ℕ) : ℤ) * (∑ c ∈ E, ((Fnew c).card : ℤ)) +
      (∑ x ∈ P0 ∪ P1s, ((inN D x ∩ (E ∪ Prich)).card : ℤ)) -
      (∑ c ∈ E, (Achg c : ℤ)) ≤
      ((r - 1 : ℕ) : ℤ) * (((∑ c, (Z c).card : ℕ) : ℤ) + (N2S.card : ℤ) - 2 * (S.card : ℤ)) := by
    have hdelta_mul := mul_le_mul_of_nonneg_left hdelta (show (0 : ℤ) ≤ ((r - 1 : ℕ) : ℤ) by omega)
    have hT_neg : ((r - 1 : ℕ) : ℤ) * (∑ b ∈ T, (((secondOutN (revAdj D) b).card : ℤ) - (r : ℤ))) =
        -(((r - 1 : ℕ) : ℤ) * (∑ b ∈ T, ((r : ℤ) - ((secondOutN (revAdj D) b).card : ℤ)))) := by
      rw [← mul_neg, ← sum_neg_distrib]; congr 1; refine sum_congr rfl fun _ _ => by ring
    have hdebt_PE : (∑ x ∈ P ∪ E, (debt x : ℤ)) ≤
        (∑ x ∈ P, (debt x : ℤ)) + (∑ x ∈ E, ((outN D x ∩ T).card : ℤ)) := by
      rw [sum_union hdPE]
      have hE_d : (∑ x ∈ E, (debt x : ℤ)) ≤ ∑ x ∈ E, ((outN D x ∩ T).card : ℤ) :=
        sum_le_sum fun x _ => by exact_mod_cast hdebt_le_outT x
      linarith
    have hPhi_def : (∑ x ∈ P, Phi x) =
        ((r - 1 : ℕ) : ℤ) * (∑ x ∈ P, loc x) - (∑ x ∈ P, (debt x : ℤ)) - (∑ x ∈ P, ((outN D x ∩ E).card : ℤ)) := by
      simp only [Phi, sum_sub_distrib, ← mul_sum]
    linarith
  -- **Step 3 (Closing `E = E0 ⊔ E1 ⊔ E2`!):**
  let E0 : Finset V := E.filter fun c => (Fnew c).card = 0
  let E1 : Finset V := E.filter fun c => (Fnew c).card = 1
  let E2 : Finset V := E.filter fun c => 2 ≤ (Fnew c).card
  have hAchg_le_r : ∀ c ∈ E, Achg c ≤ r := by
    intro c _
    let A1 : Finset V := inN D c ∩ T
    let A2 : Finset V := inN D c ∩ P0
    let A3 : Finset V := P1s.filter fun x => cx x = c
    have hA3_sub : A3 ⊆ inN D c ∩ P1 := fun x hx => by
      obtain ⟨hx1s, hxeq⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨mem_inN.mpr (mem_outN.mp (hxeq ▸ (mem_inter.mp (hcx x hx1s)).1)), hP1s_sub_P1 hx1s⟩
    have hd12 : Disjoint A1 A2 :=
      Disjoint.mono inter_subset_right (inter_subset_right.trans (filter_subset _ _)) hdTP
    have hd13 : Disjoint A1 A3 :=
      Disjoint.mono inter_subset_right (hA3_sub.trans (inter_subset_right.trans (filter_subset _ _))) hdTP
    have hd23 : Disjoint A2 A3 :=
      Disjoint.mono inter_subset_right (hA3_sub.trans inter_subset_right) hdP01
    have hsub : (A1 ∪ A2) ∪ A3 ⊆ inN D c :=
      union_subset (union_subset inter_subset_left inter_subset_left) (hA3_sub.trans inter_subset_left)
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12, hin c] at hcard
    exact hcard
  have hE2_ok : (∑ c ∈ E2, (Achg c : ℤ)) ≤ ((r - 1 : ℕ) : ℤ) * ∑ c ∈ E2, ((Fnew c).card : ℤ) := by
    rw [mul_sum]
    refine sum_le_sum fun c hc => ?_
    have hle := hAchg_le_r c (mem_filter.mp hc).1
    have hge2 := (mem_filter.mp hc).2
    have h1 : (r : ℤ) ≤ ((r - 1 : ℕ) : ℤ) * 2 := by omega
    have h2 : ((r - 1 : ℕ) : ℤ) * 2 ≤ ((r - 1 : ℕ) : ℤ) * ((Fnew c).card : ℤ) := by
      have : (2 : ℤ) ≤ ((Fnew c).card : ℤ) := by exact_mod_cast hge2
      nlinarith
    omega
  have hE1_ok : (∑ c ∈ E1, (Achg c : ℤ)) ≤ ((r - 1 : ℕ) : ℤ) * ∑ c ∈ E1, ((Fnew c).card : ℤ) := by
    rw [mul_sum]
    refine sum_le_sum fun c hc => ?_
    have hcE := (mem_filter.mp hc).1
    have hF1 : (Fnew c).card = 1 := (mem_filter.mp hc).2
    have hle_rm1 : Achg c ≤ r - 1 := by
      have hle := hAchg_le_r c hcE
      by_contra hgt
      have heq_r : Achg c = r := by omega
      -- All `r` in-neighbors of `c` lie in `T ∪ P0 ∪ P1s`, so every `v ∈ inN D c` has `|Y v| ≥ r - 1`!
      let A1 : Finset V := inN D c ∩ T
      let A2 : Finset V := inN D c ∩ P0
      let A3 : Finset V := P1s.filter fun x => cx x = c
      have hA3_sub : A3 ⊆ inN D c ∩ P1 := fun x hx => by
        obtain ⟨hx1s, hxeq⟩ := mem_filter.mp hx
        exact mem_inter.mpr ⟨mem_inN.mpr (mem_outN.mp (hxeq ▸ (mem_inter.mp (hcx x hx1s)).1)), hP1s_sub_P1 hx1s⟩
      have hd12 : Disjoint A1 A2 :=
        Disjoint.mono inter_subset_right (inter_subset_right.trans (filter_subset _ _)) hdTP
      have hd13 : Disjoint A1 A3 :=
        Disjoint.mono inter_subset_right (hA3_sub.trans (inter_subset_right.trans (filter_subset _ _))) hdTP
      have hd23 : Disjoint A2 A3 :=
        Disjoint.mono inter_subset_right (hA3_sub.trans inter_subset_right) hdP01
      have hsub : (A1 ∪ A2) ∪ A3 ⊆ inN D c :=
        union_subset (union_subset inter_subset_left inter_subset_left) (hA3_sub.trans inter_subset_left)
      have hcard_eq : ((A1 ∪ A2) ∪ A3).card = (inN D c).card := by
        rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12, hin c]
        exact heq_r
      have hall : (A1 ∪ A2) ∪ A3 = inN D c := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      obtain ⟨vStar, hvStar_in, hvStar_deg⟩ := girth_r_minus_1_exists_deg_le_one (by omega) hf_rev hreg_rev c
      rw [hout_rev c] at hvStar_in
      rw [hout_rev vStar, hout_rev c] at hvStar_deg
      have hv_Yge : r - 1 ≤ (Y vStar).card := by
        rw [← hall] at hvStar_in
        rcases mem_union.mp hvStar_in with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · have := (mem_filter.mp (mem_inter.mp h1).2).2; omega
          · have := hP0_card vStar (mem_inter.mp h2).2; omega
        · have := hP1_card vStar (mem_inter.mp (hA3_sub h3)).2; omega
      have hsubF : Y vStar \ inN D c ⊆ Fnew c := fun a ha =>
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨vStar, hvStar_in, (mem_sdiff.mp ha).1⟩, (mem_sdiff.mp ha).2⟩
      have hsd := card_sdiff_add_card_inter (Y vStar) (inN D c)
      have hinter_le : (Y vStar ∩ inN D c).card ≤ 1 :=
        (card_le_card (inter_subset_inter_right (hYsub vStar))).trans hvStar_deg
      have hFle := card_le_card hsubF
      omega
    rw [hF1, Nat.cast_one, mul_one]
    exact_mod_cast hle_rm1
  have hE0_ok : (∑ c ∈ E0, (Achg c : ℤ)) ≤ ∑ x ∈ P0 ∪ P1s, ((inN D x ∩ (E ∪ Prich)).card : ℤ) := by
    have hE0_noT : ∀ c ∈ E0, (inN D c ∩ T).card = 0 := by
      intro c hc
      have hF0 : Fnew c = ∅ := Finset.card_eq_zero.mp (mem_filter.mp hc).2
      refine Finset.card_eq_zero.mpr ?_
      ext v; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hvc hvT
      have hYv_sub : Y v ⊆ inN D c := fun a ha => by
        by_contra hanot
        have : a ∈ Fnew c := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨v, hvc, ha⟩, hanot⟩
        rw [hF0] at this; exact Finset.notMem_empty a this
      have hYv_eq : Y v = inN D c :=
        Finset.eq_of_subset_of_card_le hYv_sub (by rw [hin c, (mem_filter.mp hvT).2])
      have hv_in : v ∈ inN D v := hYsub v (hYv_eq.symm ▸ hvc)
      exact isQFree_irrefl (by omega) hf2 v (mem_inN.mp hv_in)
    -- Helper: if `c ∈ E0`, `v ∈ inN D c`, `(Y v).card = r - 1`, then `inN D c = insert v (Y v)`,
    -- and if `D[Y v]` has NO source then `Y v ⊆ E ∪ Prich`!
    have hE0_insert : ∀ c ∈ E0, ∀ v ∈ inN D c, (Y v).card = r - 1 → inN D c = insert v (Y v) := by
      intro c hc v hvc hYv_card
      have hF0 : Fnew c = ∅ := Finset.card_eq_zero.mp (mem_filter.mp hc).2
      have hYv_sub : Y v ⊆ inN D c := fun a ha => by
        by_contra hanot
        have : a ∈ Fnew c := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨v, hvc, ha⟩, hanot⟩
        rw [hF0] at this; exact Finset.notMem_empty a this
      have hv_notY : v ∉ Y v := fun hvY => isQFree_irrefl (by omega) hf2 v (mem_inN.mp (hYsub v hvY))
      have hsub : insert v (Y v) ⊆ inN D c := insert_subset hvc hYv_sub
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hv_notY, hYv_card, hin c]; omega)).symm
    have hE0_cyc_sub : ∀ c ∈ E0, ∀ v ∈ inN D c, (Y v).card = r - 1 →
        (∀ y ∈ Y v, (inN D y ∩ Y v).Nonempty) → Y v ⊆ E ∪ Prich := by
      intro c hc v hvc hYv_card hnosrc u huY
      have hF0 : Fnew c = ∅ := Finset.card_eq_zero.mp (mem_filter.mp hc).2
      have hinc : inN D c = insert v (Y v) := hE0_insert c hc v hvc hYv_card
      have hYne : (Y v).Nonempty := Finset.card_pos.mp (by omega)
      have hnosink_rev : ∀ y ∈ Y v, (outN (revAdj D) y ∩ Y v).Nonempty := fun y hy => by
        rw [hout_rev y]; exact hnosrc y hy
      obtain ⟨L, cyc, hLge, hLle, hinj, hcycY, hcycD, hchord⟩ :=
        exists_min_cycle_in_noSink hf_rev hYne hnosink_rev
      have hLeq : L = r - 1 := by omega
      subst hLeq
      have hYeq : univ.image cyc = Y v :=
        Finset.eq_of_subset_of_card_le
          (fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hcycY i)
          (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hYv_card])
      rw [← hYeq] at huY; obtain ⟨i, _, rfl⟩ := mem_image.mp huY
      let next_i : Fin (r - 1) := ⟨(i.1 + 1) % (r - 1), Nat.mod_lt _ (by omega)⟩
      have hYu_sub : Y (cyc i) ⊆ {cyc next_i} := by
        intro a haY
        have ha_in_u : a ∈ inN D (cyc i) := hYsub (cyc i) haY
        have ha_in_c : a ∈ inN D c := by
          by_contra hanot
          have huc : cyc i ∈ inN D c := hinc.symm ▸ mem_insert_of_mem (hcycY i)
          have : a ∈ Fnew c := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨cyc i, huc, haY⟩, hanot⟩
          rw [hF0] at this; exact Finset.notMem_empty a this
        rw [hinc] at ha_in_c
        rcases mem_insert.mp ha_in_c with hav | haYv
        · rw [hav] at ha_in_u
          exact absurd (mem_inN.mp ha_in_u) (isQFree_asymm (le_refl 2) hf2 (mem_inN.mp (hYsub v (hcycY i))))
        · rw [← hYeq] at haYv; obtain ⟨j, _, rfl⟩ := mem_image.mp haYv
          rw [mem_singleton]
          have hji : revAdj D (cyc i) (cyc j) := show D (cyc j) (cyc i) from mem_inN.mp ha_in_u
          rcases hchord i j hji with hge | hnext
          · have hmod_lt : (i.1 + (r - 1) - j.1) % (r - 1) < r - 1 := Nat.mod_lt _ (by omega)
            have hmod_eq : (i.1 + (r - 1) - j.1) % (r - 1) = (r - 1) - 1 := by omega
            exact congrArg cyc (Fin.ext ((mod_sub_eq_iff i.2 j.2 (by omega) (by omega)).mp hmod_eq))
          · exact congrArg cyc (Fin.ext hnext)
      have hcard_le1 : (Y (cyc i)).card ≤ 1 := (card_le_card hYu_sub).trans (by simp)
      by_cases h0 : (Y (cyc i)).card = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h0⟩)
      · have h1 : (Y (cyc i)).card = 1 := by omega
        exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩, h1⟩)
    -- Rewrite LHS `∑ c ∈ E0, Achg c` grouped by tail `v ∈ P0` and `v ∈ P1s`!
    have hLHS_E0 : (∑ c ∈ E0, (Achg c : ℤ)) =
        (∑ v ∈ P0, ((outN D v ∩ E0).card : ℤ)) + (∑ v ∈ P1s, if cx v ∈ E0 then (1 : ℤ) else 0) := by
      have h1 : (∑ c ∈ E0, (Achg c : ℤ)) =
          (∑ c ∈ E0, ((inN D c ∩ P0).card : ℤ)) +
          (∑ c ∈ E0, ((P1s.filter fun x => cx x = c).card : ℤ)) := by
        have hpt : ∀ c ∈ E0, (Achg c : ℤ) =
            ((inN D c ∩ P0).card : ℤ) + ((P1s.filter fun x => cx x = c).card : ℤ) := fun c hc => by
          dsimp only [Achg]; rw [hE0_noT c hc, zero_add]; push_cast; rfl
        rw [sum_congr rfl hpt, sum_add_distrib]
      have h2 : (∑ c ∈ E0, ((inN D c ∩ P0).card : ℤ)) = ∑ v ∈ P0, ((outN D v ∩ E0).card : ℤ) := by
        have hA : (∑ c ∈ E0, ((inN D c ∩ P0).card : ℤ)) = ∑ c ∈ E0, ∑ v ∈ P0, if D v c then (1 : ℤ) else 0 := by
          refine sum_congr rfl fun c _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext v; simp [mem_inter, mem_inN, and_comm]
        have hB : (∑ v ∈ P0, ((outN D v ∩ E0).card : ℤ)) = ∑ v ∈ P0, ∑ c ∈ E0, if D v c then (1 : ℤ) else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext c; simp [mem_inter, mem_outN, and_comm]
        rw [hA, hB, sum_comm]
      have h3 : (∑ c ∈ E0, ((P1s.filter fun x => cx x = c).card : ℤ)) =
          ∑ v ∈ P1s, if cx v ∈ E0 then (1 : ℤ) else 0 := by
        have hA : (∑ c ∈ E0, ((P1s.filter fun x => cx x = c).card : ℤ)) =
            ∑ c ∈ E0, ∑ v ∈ P1s, if cx v = c then (1 : ℤ) else 0 := by
          refine sum_congr rfl fun c _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        rw [hA, sum_comm]
        refine sum_congr rfl fun v _ => ?_
        by_cases hm : cx v ∈ E0
        · simp only [hm, ↓reduceIte, sum_ite_eq, ↓reduceIte]
        · simp only [hm, ↓reduceIte]
          exact sum_eq_zero fun c hc => by simp only [show cx v ≠ c from fun h => hm (h ▸ hc), ↓reduceIte]
      linarith
    have hP0_bound : (∑ v ∈ P0, ((outN D v ∩ E0).card : ℤ)) ≤
        ∑ v ∈ P0, ((inN D v ∩ (E ∪ Prich)).card : ℤ) := by
      refine sum_le_sum fun v hv => ?_
      by_cases hne : (outN D v ∩ E0).Nonempty
      · obtain ⟨c0, hc0⟩ := hne
        have hc0E0 : c0 ∈ E0 := (mem_inter.mp hc0).2
        have hvc0 : v ∈ inN D c0 := mem_inN.mpr (mem_outN.mp (mem_inter.mp hc0).1)
        have hYv_card := hP0_card v hv
        have hYv_sub_EP : Y v ⊆ inN D v ∩ (E ∪ Prich) := fun u hu =>
          mem_inter.mpr ⟨hYsub v hu, hE0_cyc_sub c0 hc0E0 v hvc0 hYv_card (hP0_nosrc v hv) hu⟩
        have hRHS_ge : r - 1 ≤ (inN D v ∩ (E ∪ Prich)).card := by
          rw [← hYv_card]; exact card_le_card hYv_sub_EP
        -- Pick any `u ∈ Y v` and any `u' ∈ Y v` with `D u u'` (exists since `D[Y v]` is a cycle with no sinks?
        -- Even simpler: pick `u ∈ Y v` with `u ∈ inN D u' ∩ Y v`! Exists because `Y v` is nonempty and every
        -- `u' ∈ Y v` has an in-neighbor `u ∈ Y v`!)
        obtain ⟨u', hu'Y⟩ := Finset.card_pos.mp (by omega : 0 < (Y v).card)
        obtain ⟨u, hu⟩ := hP0_nosrc v hv u' hu'Y
        have huY : u ∈ Y v := (mem_inter.mp hu).2
        have huu' : D u u' := mem_inN.mp (mem_inter.mp hu).1
        have hsub_out : insert v (insert u' (outN D v ∩ E0)) ⊆ outN D u := by
          refine insert_subset (mem_outN.mpr (mem_inN.mp (hYsub v huY)))
            (insert_subset (mem_outN.mpr huu') fun c hc => ?_)
          have hcE0 := (mem_inter.mp hc).2
          have hvc := mem_inN.mpr (mem_outN.mp (mem_inter.mp hc).1)
          have hinc := hE0_insert c hcE0 v hvc hYv_card
          exact mem_outN.mpr (mem_inN.mp (hinc.symm ▸ mem_insert_of_mem huY))
        have hv_ne_u' : v ≠ u' := fun h => by
          have h' : D u' v := mem_inN.mp (hYsub v hu'Y)
          rw [h] at h'
          exact isQFree_irrefl (by omega) hf2 u' h'
        have hv_not : v ∉ outN D v ∩ E0 := fun h => isQFree_irrefl (by omega) hf2 v (mem_outN.mp (mem_inter.mp h).1)
        have hu'_not : u' ∉ outN D v ∩ E0 := fun h =>
          isQFree_asymm (le_refl 2) hf2 (mem_inN.mp (hYsub v hu'Y)) (mem_outN.mp (mem_inter.mp h).1)
        have hcard := card_le_card hsub_out
        rw [card_insert_of_notMem (by simp [hv_ne_u', hv_not]), card_insert_of_notMem hu'_not, hreg u] at hcard
        exact_mod_cast (by omega : (outN D v ∩ E0).card ≤ (inN D v ∩ (E ∪ Prich)).card)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.cast_nonneg _
    have hP1s_bound : (∑ v ∈ P1s, if cx v ∈ E0 then (1 : ℤ) else 0) ≤
        ∑ v ∈ P1s, ((inN D v ∩ (E ∪ Prich)).card : ℤ) := by
      refine sum_le_sum fun v hv => ?_
      split_ifs with hE0
      · have hvc : v ∈ inN D (cx v) := mem_inN.mpr (mem_outN.mp (mem_inter.mp (hcx v hv)).1)
        have hYv_card := hP1_card v (hP1s_sub_P1 hv)
        have hinc := hE0_insert (cx v) hE0 v hvc hYv_card
        have hF0 : Fnew (cx v) = ∅ := Finset.card_eq_zero.mp (mem_filter.mp hE0).2
        by_cases hsrc : ∃ uStar ∈ Y v, inN D uStar ∩ Y v = ∅
        · obtain ⟨uStar, huStarY, hu0⟩ := hsrc
          have hYu0 : Y uStar = ∅ := by
            ext a; simp only [Finset.notMem_empty, iff_false]
            intro haY
            have ha_in_u : a ∈ inN D uStar := hYsub uStar haY
            have ha_in_c : a ∈ inN D (cx v) := by
              by_contra hanot
              have huc : uStar ∈ inN D (cx v) := hinc.symm ▸ mem_insert_of_mem huStarY
              have : a ∈ Fnew (cx v) := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨uStar, huc, haY⟩, hanot⟩
              rw [hF0] at this; exact Finset.notMem_empty a this
            rw [hinc] at ha_in_c
            rcases mem_insert.mp ha_in_c with hav | haYv
            · rw [hav] at ha_in_u
              exact isQFree_asymm (le_refl 2) hf2 (mem_inN.mp (hYsub v huStarY)) (mem_inN.mp ha_in_u)
            · have : a ∈ inN D uStar ∩ Y v := mem_inter.mpr ⟨ha_in_u, haYv⟩
              rw [hu0] at this; exact Finset.notMem_empty a this
          have huE : uStar ∈ E := mem_filter.mpr ⟨mem_univ _, Finset.card_eq_zero.mpr hYu0⟩
          have hmem : uStar ∈ inN D v ∩ (E ∪ Prich) := mem_inter.mpr ⟨hYsub v huStarY, mem_union_left _ huE⟩
          have hpos : 0 < (inN D v ∩ (E ∪ Prich)).card := Finset.card_pos.mpr ⟨uStar, hmem⟩
          exact_mod_cast (by omega : 1 ≤ (inN D v ∩ (E ∪ Prich)).card)
        · push Not at hsrc
          have hsub_EP := hE0_cyc_sub (cx v) hE0 v hvc hYv_card hsrc
          obtain ⟨u, huY⟩ := Finset.card_pos.mp (by omega : 0 < (Y v).card)
          have hmem : u ∈ inN D v ∩ (E ∪ Prich) := mem_inter.mpr ⟨hYsub v huY, hsub_EP huY⟩
          have hpos : 0 < (inN D v ∩ (E ∪ Prich)).card := Finset.card_pos.mpr ⟨u, hmem⟩
          exact_mod_cast (by omega : 1 ≤ (inN D v ∩ (E ∪ Prich)).card)
      · exact Nat.cast_nonneg _
    have hdP0_P1s : Disjoint P0 P1s := Disjoint.mono_right hP1s_sub_P1 hdP01
    rw [hLHS_E0, sum_union hdP0_P1s]
    linarith
  -- Partition `E = (E0 ∪ E1) ∪ E2` and combine!
  have hdE01 : Disjoint E0 E1 := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hdE012 : Disjoint (E0 ∪ E1) E2 := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h0 | h1'
    · have := (mem_filter.mp h0).2; omega
    · have := (mem_filter.mp h1').2; omega
  have hEcov : (E0 ∪ E1) ∪ E2 = E := by
    ext c; simp only [mem_union, E0, E1, E2, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hcE
      by_cases h0 : (Fnew c).card = 0
      · exact Or.inl (Or.inl ⟨hcE, h0⟩)
      · by_cases h1 : (Fnew c).card = 1
        · exact Or.inl (Or.inr ⟨hcE, h1⟩)
        · exact Or.inr ⟨hcE, by omega⟩
  have hF0_sum : (∑ c ∈ E0, ((Fnew c).card : ℤ)) = 0 :=
    sum_eq_zero fun c hc => by rw [(mem_filter.mp hc).2]; rfl
  have hE_all_nonneg :
      (0 : ℤ) ≤ ((r - 1 : ℕ) : ℤ) * (∑ c ∈ E, ((Fnew c).card : ℤ)) +
        (∑ x ∈ P0 ∪ P1s, ((inN D x ∩ (E ∪ Prich)).card : ℤ)) - (∑ c ∈ E, (Achg c : ℤ)) := by
    have hF_split : (∑ c ∈ E, ((Fnew c).card : ℤ)) =
        (∑ c ∈ E1, ((Fnew c).card : ℤ)) + (∑ c ∈ E2, ((Fnew c).card : ℤ)) := by
      rw [← hEcov, sum_union hdE012, sum_union hdE01, hF0_sum, zero_add]
    have hA_split : (∑ c ∈ E, (Achg c : ℤ)) =
        (∑ c ∈ E0, (Achg c : ℤ)) + (∑ c ∈ E1, (Achg c : ℤ)) + (∑ c ∈ E2, (Achg c : ℤ)) := by
      rw [← hEcov, sum_union hdE012, sum_union hdE01]
    rw [hF_split, hA_split]
    linarith only [hE0_ok, hE1_ok, hE2_ok]
  have hrm1_posZ : (0 : ℤ) < ((r - 1 : ℕ) : ℤ) := by omega
  have hint_nonneg : (0 : ℤ) ≤ ((∑ c, (Z c).card : ℕ) : ℤ) + (N2S.card : ℤ) - 2 * (S.card : ℤ) :=
    nonneg_of_mul_nonneg_right (hE_all_nonneg.trans hfinal_int) hrm1_posZ
  -- Multiply integer inequality by `1 / |V|` to close `HALL-BWD`!
  have hreal : (2 * (S.card : ℝ)) ≤
      (∑ c, (((Z c).card) : ℝ)) + (N2S.card : ℝ) := by
    have hz : (2 * (S.card : ℤ)) ≤ ((∑ c, (Z c).card : ℕ) : ℤ) + (N2S.card : ℤ) := by omega
    have hr' : (2 * (S.card : ℝ)) ≤ (((∑ c, (Z c).card : ℕ) : ℝ)) + (N2S.card : ℝ) := by exact_mod_cast hz
    simpa [Nat.cast_sum] using hr'
  have hmul := mul_le_mul_of_nonneg_right hreal (show 0 ≤ (1 : ℝ) / (Fintype.card V : ℝ) by positivity)
  have hL : 2 * (∑ _p ∈ S, (1 : ℝ) / (Fintype.card V : ℝ)) =
      (2 * (S.card : ℝ)) * ((1 : ℝ) / (Fintype.card V : ℝ)) := by
    rw [sum_const, nsmul_eq_mul]; ring
  have hR : (∑ c, ((Z c).card : ℝ) * ((1 : ℝ) / (Fintype.card V : ℝ))) +
      (∑ _q ∈ N2S, (1 : ℝ) / (Fintype.card V : ℝ)) =
      ((∑ c, ((Z c).card : ℝ)) + (N2S.card : ℝ)) * ((1 : ℝ) / (Fintype.card V : ℝ)) := by
    rw [← sum_mul, sum_const, nsmul_eq_mul, add_mul]
  dsimp only [Z, N2S] at hmul hR
  linarith

end GirthRMinusOne

/-! ## Section 5.12: Unified `WMF-c` / Bounded-Potential Engine (`thm:wmf-master`)
    and Non-Regular `r = 6` `3`-Free Structure (`thm:r6-vbad-indep`) -/

section WMFMasterAndR6

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `TargetB`: stationary-weighted average second out-neighborhood is at least `r`.
Implies `TargetC` via Theorem J and hence full literal `CH(3)`. -/
def TargetB (D : V → V → Prop) [DecidableRel D] (r : ℕ) (α : V → ℝ) : Prop :=
  (r : ℝ) ≤ ∑ v, α v * ((secondOutN D v).card : ℝ)

/-- Stationary-weighted capacity-`c` Gale relay (`WMF-c`):
for every `U ⊆ V`, `∑ u ∈ U, α u * (r - |N₂⁺(u)|) ≤ c * ∑ u ∈ U, α u * |outN D u \ U|`. -/
def WMFc (D : V → V → Prop) [DecidableRel D] (r : ℕ) (c : ℝ) (α : V → ℝ) : Prop :=
  ∀ U : Finset V,
    ∑ u ∈ U, α u * ((r : ℝ) - ((secondOutN D u).card : ℝ)) ≤
      c * ∑ u ∈ U, α u * ((outN D u \ U).card : ℝ)

/-- Unified stationary-weighted unit-capacity relay (`WMF-1`):
for every `U ⊆ V`, `∑ u ∈ U, α u * |outN D u ∩ U| ≤ ∑ u ∈ U, α u * |N₂⁺(u)|`.
At `U = univ` this IS `TargetB` (`⇒ TargetC ⇒ CH(3)`); on `r`-regular digraphs this IS `MF-1`. -/
def WMF1 (D : V → V → Prop) [DecidableRel D] (α : V → ℝ) : Prop :=
  ∀ U : Finset V,
    (∑ u ∈ U, α u * ((outN D u ∩ U).card : ℝ)) ≤
      ∑ u ∈ U, α u * ((secondOutN D u).card : ℝ)

/-- **Universal 3-Line Bounded-Potential Criterion (`thm:wmf-master`(ii)):**
If there exist `M ≥ 0` and a bounded nonnegative potential `p : V → [0, M]` such that
`p v - (1 / r) * ∑ w ∈ outN D v, p w ≤ |N₂⁺(v)| - r` for all `v`, then `WMF-(M / r)` holds
for EVERY stationary distribution `α`. -/
theorem wmf_of_bounded_potential {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) {α : V → ℝ} (hst : IsStationary D r α)
    {M : ℝ} (p : V → ℝ) (hp_lo : ∀ v, 0 ≤ p v) (hp_hi : ∀ v, p v ≤ M)
    (hp_ineq : ∀ v, p v - (∑ w ∈ outN D v, p w) / (r : ℝ) ≤
      ((secondOutN D v).card : ℝ) - (r : ℝ)) :
    WMFc D r (M / (r : ℝ)) α := by
  intro U
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hpt : ∀ u ∈ U,
      α u * ((r : ℝ) - ((secondOutN D u).card : ℝ)) ≤
      α u * ((∑ w ∈ outN D u, p w) / (r : ℝ) - p u) := fun u _ =>
    mul_le_mul_of_nonneg_left (by linarith [hp_ineq u]) (hst.1 u)
  have hsum := sum_le_sum hpt
  have hrhs_split :
      (∑ u ∈ U, α u * ((∑ w ∈ outN D u, p w) / (r : ℝ) - p u)) =
      (∑ u ∈ U, α u * (∑ w ∈ outN D u ∩ U, p w)) / (r : ℝ) +
      (∑ u ∈ U, α u * (∑ w ∈ outN D u \ U, p w)) / (r : ℝ) -
      ∑ u ∈ U, α u * p u := by
    have h1 : ∀ u ∈ U, α u * ((∑ w ∈ outN D u, p w) / (r : ℝ) - p u) =
        (α u * (∑ w ∈ outN D u ∩ U, p w)) / (r : ℝ) +
        (α u * (∑ w ∈ outN D u \ U, p w)) / (r : ℝ) - α u * p u := fun u _ => by
      have hsp := sum_sdiff_add_inter (outN D u) U p
      rw [← hsp]; ring
    rw [sum_congr rfl h1, sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div]
  have h_in_le : (∑ u ∈ U, α u * (∑ w ∈ outN D u ∩ U, p w)) / (r : ℝ) ≤
      ∑ u ∈ U, α u * p u := by
    rw [div_le_iff₀ hr_pos]
    have hswap : (∑ u ∈ U, α u * (∑ w ∈ outN D u ∩ U, p w)) =
        ∑ w ∈ U, p w * (∑ u ∈ inN D w ∩ U, α u) := by
      have hA : (∑ u ∈ U, α u * (∑ w ∈ outN D u ∩ U, p w)) =
          ∑ u ∈ U, ∑ w ∈ U, if D u w then α u * p w else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum, ← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext w; simp [mem_filter, mem_inter, mem_outN, and_comm]
      have hB : (∑ w ∈ U, p w * (∑ u ∈ inN D w ∩ U, α u)) =
          ∑ w ∈ U, ∑ u ∈ U, if D u w then α u * p w else 0 := by
        refine sum_congr rfl fun w _ => ?_
        rw [mul_sum, ← sum_filter]
        refine sum_congr ?_ fun u _ => by ring
        ext u; simp [mem_filter, mem_inter, mem_inN, and_comm]
      rw [hA, hB, sum_comm]
    rw [hswap, sum_mul]
    refine sum_le_sum fun w _ => ?_
    have hstat_le : (∑ u ∈ inN D w ∩ U, α u) ≤ (r : ℝ) * α w := by
      rw [← hst.2.2 w]
      exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun u _ _ => hst.1 u
    have hmul := mul_le_mul_of_nonneg_left hstat_le (hp_lo w)
    linarith
  have h_out_le : (∑ u ∈ U, α u * (∑ w ∈ outN D u \ U, p w)) / (r : ℝ) ≤
      (M / (r : ℝ)) * ∑ u ∈ U, α u * ((outN D u \ U).card : ℝ) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hr_pos.le
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    have hle : (∑ w ∈ outN D u \ U, p w) ≤ ((outN D u \ U).card : ℝ) * M := by
      calc (∑ w ∈ outN D u \ U, p w)
          ≤ ∑ _w ∈ outN D u \ U, M := sum_le_sum fun w _ => hp_hi w
        _ = ((outN D u \ U).card : ℝ) * M := by rw [sum_const, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hle (hst.1 u)
    linarith
  linarith

/-- Any bounded nonnegative potential certifies `TargetB` directly (`U = univ`). -/
theorem targetB_of_bounded_potential {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) {α : V → ℝ} (hst : IsStationary D r α)
    {M : ℝ} (p : V → ℝ) (hp_lo : ∀ v, 0 ≤ p v) (hp_hi : ∀ v, p v ≤ M)
    (hp_ineq : ∀ v, p v - (∑ w ∈ outN D v, p w) / (r : ℝ) ≤
      ((secondOutN D v).card : ℝ) - (r : ℝ)) :
    TargetB D r α := by
  have h := wmf_of_bounded_potential hr hst p hp_lo hp_hi hp_ineq univ
  have hrhs : (∑ u : V, α u * ((outN D u \ univ).card : ℝ)) = 0 :=
    sum_eq_zero fun u _ => by simp
  have hlhs : (∑ u : V, α u * ((r : ℝ) - ((secondOutN D u).card : ℝ))) =
      (r : ℝ) - ∑ u : V, α u * ((secondOutN D u).card : ℝ) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hst.2.1, one_mul]
  rw [hlhs, hrhs, mul_zero] at h
  unfold TargetB
  linarith

/-- Any bounded nonnegative potential with `M ≤ r` certifies `WMF-1` unconditionally. -/
theorem wmf1_of_bounded_potential {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) {α : V → ℝ} (hreg : IsOutRegular D r) (hst : IsStationary D r α)
    {M : ℝ} (hMr : M ≤ (r : ℝ)) (p : V → ℝ) (hp_lo : ∀ v, 0 ≤ p v) (hp_hi : ∀ v, p v ≤ M)
    (hp_ineq : ∀ v, p v - (∑ w ∈ outN D v, p w) / (r : ℝ) ≤
      ((secondOutN D v).card : ℝ) - (r : ℝ)) :
    WMF1 D α := by
  intro U
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h := wmf_of_bounded_potential hr hst p hp_lo hp_hi hp_ineq U
  have hc_le : M / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hMr
  have hnn : 0 ≤ ∑ u ∈ U, α u * ((outN D u \ U).card : ℝ) :=
    sum_nonneg fun u _ => mul_nonneg (hst.1 u) (Nat.cast_nonneg _)
  have h1 : (M / (r : ℝ)) * ∑ u ∈ U, α u * ((outN D u \ U).card : ℝ) ≤
      ∑ u ∈ U, α u * ((outN D u \ U).card : ℝ) := by nlinarith
  have hsplit : (∑ u ∈ U, α u * ((outN D u \ U).card : ℝ)) +
      (∑ u ∈ U, α u * ((outN D u ∩ U).card : ℝ)) = ∑ u ∈ U, α u * (r : ℝ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_add]; congr 1
    have hnat := card_sdiff_add_card_inter (outN D u) U
    rw [hreg u] at hnat
    exact_mod_cast hnat
  have hsub : (∑ u ∈ U, α u * ((r : ℝ) - ((secondOutN D u).card : ℝ))) =
      (∑ u ∈ U, α u * (r : ℝ)) - (∑ u ∈ U, α u * ((secondOutN D u).card : ℝ)) := by
    simp only [mul_sub, sum_sub_distrib]
  linarith

/-- Any bounded nonnegative potential certifies `TargetC` via Theorem J. -/
theorem targetC_of_bounded_potential {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) (hreg : IsOutRegular D r) {α : V → ℝ} (hst : IsStationary D r α)
    {M : ℝ} (p : V → ℝ) (hp_lo : ∀ v, 0 ≤ p v) (hp_hi : ∀ v, p v ≤ M)
    (hp_ineq : ∀ v, p v - (∑ w ∈ outN D v, p w) / (r : ℝ) ≤
      ((secondOutN D v).card : ℝ) - (r : ℝ)) :
    TargetC D r α := by
  have hJ := theoremJ_stationary_inDeg hr hreg hst
  have hB := targetB_of_bounded_potential hr hst p hp_lo hp_hi hp_ineq
  unfold TargetC TargetB at *
  have hsp : (∑ v, α v * (((inN D v).card : ℝ) + ((secondOutN D v).card : ℝ))) =
      (∑ v, α v * ((inN D v).card : ℝ)) + (∑ v, α v * ((secondOutN D v).card : ℝ)) := by
    simp only [mul_add, sum_add_distrib]
  linarith

/-- **3-Line Bounded-Potential Closure of Thomassé Conjecture 6.35 (`thm:wmf-master`(ii) Farkas corollary):**
On ANY finite `r`-out-regular digraph (`r ≥ 1`), any bounded nonnegative potential `p : V → [0, M]`
satisfies `(M / r) * ∑ v, max 0 (d⁻(v) - r) + ∑ v, (|N₂⁺(v)| - r) ≥ 0`!
In particular, whenever `M ≤ r`, Thomassé's functional `∑ v, |d⁺(v) - d⁻(v)| + |N₂(D)| - |A| - |{v : d⁺(v) > d⁻(v)}|`
(here `∑ v, max 0 (d⁻(v) - r) + ∑ v, (|N₂⁺(v)| - r)`) is unconditionally nonnegative! -/
theorem thomasse635_of_bounded_potential {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 0 < r) {M : ℝ} (p : V → ℝ) (hp_lo : ∀ v, 0 ≤ p v) (hp_hi : ∀ v, p v ≤ M)
    (hp_ineq : ∀ v, p v - (∑ w ∈ outN D v, p w) / (r : ℝ) ≤
      ((secondOutN D v).card : ℝ) - (r : ℝ)) :
    (0 : ℝ) ≤ (M / (r : ℝ)) * (∑ v, max (0 : ℝ) (((inN D v).card : ℝ) - (r : ℝ))) +
      ∑ v, (((secondOutN D v).card : ℝ) - (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsum := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => hp_ineq v
  have hswap : (∑ v : V, ∑ w ∈ outN D v, p w) = ∑ w : V, ((inN D w).card : ℝ) * p w := by
    have hA : (∑ v : V, ∑ w ∈ outN D v, p w) = ∑ v : V, ∑ w : V, if D v w then p w else 0 :=
      sum_congr rfl fun v _ => by rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl; ext w; simp [mem_outN]
    have hB : (∑ w : V, ((inN D w).card : ℝ) * p w) = ∑ w : V, ∑ v : V, if D v w then p w else 0 :=
      sum_congr rfl fun w _ => by
        rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
    rw [hA, hB, sum_comm]
  have hdiff : (∑ v : V, (p v - (∑ w ∈ outN D v, p w) / (r : ℝ))) =
      -((∑ w : V, (((inN D w).card : ℝ) - (r : ℝ)) * p w) / (r : ℝ)) := by
    rw [sum_sub_distrib, ← sum_div, hswap]
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have h1 : (∑ w : V, (((inN D w).card : ℝ) - (r : ℝ)) * p w) =
        (∑ w : V, ((inN D w).card : ℝ) * p w) - (r : ℝ) * (∑ w : V, p w) := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    rw [h1]; field_simp [hr_ne]; ring
  have hpos_bnd : (∑ w : V, (((inN D w).card : ℝ) - (r : ℝ)) * p w) ≤
      M * ∑ w : V, max (0 : ℝ) (((inN D w).card : ℝ) - (r : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun w _ => ?_
    have hle1 : (((inN D w).card : ℝ) - (r : ℝ)) * p w ≤
        max (0 : ℝ) (((inN D w).card : ℝ) - (r : ℝ)) * p w :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (hp_lo w)
    have hle2 : max (0 : ℝ) (((inN D w).card : ℝ) - (r : ℝ)) * p w ≤
        max (0 : ℝ) (((inN D w).card : ℝ) - (r : ℝ)) * M :=
      mul_le_mul_of_nonneg_left (hp_hi w) (le_max_left _ _)
    linarith
  have hdiv := div_le_div_of_nonneg_right hpos_bnd hr_pos.le
  rw [mul_div_right_comm] at hdiv
  linarith

/-- **One-Shot Bounded-Potential Bridge to Full Literal `CH(3)`:**
If every `r`-out-regular `3`-free digraph on `Fin n` admits a bounded nonnegative potential `p`,
then every loopless digraph on `n ≤ 3r` vertices with minimum out-degree `≥ r` contains a
directed cycle of length at most `⌈n / r⌉`! -/
theorem literal_CH3_of_bounded_potential {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (hsize : n ≤ 3 * r)
    (hpot : ∀ (D' : Fin n → Fin n → Prop) [DecidableRel D'],
      IsQFree D' 3 → IsOutRegular D' r →
      ∃ (M : ℝ) (p : Fin n → ℝ), (∀ v, 0 ≤ p v) ∧ (∀ v, p v ≤ M) ∧
        ∀ v, p v - (∑ w ∈ outN D' v, p w) / (r : ℝ) ≤
          ((secondOutN D' v).card : ℝ) - (r : ℝ)) :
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
  obtain ⟨M, p, hp_lo, hp_hi, hp_ineq⟩ := hpot D' hfree' hreg'
  have hTC : TargetC D' r α := targetC_of_bounded_potential hr hreg' hst p hp_lo hp_hi hp_ineq
  have hgt := order_gt_three_mul_of_targetC hfree' hreg' hst.1 hst.2.1 hTC
  rw [Fintype.card_fin] at hgt
  omega

/-- **Non-Regular Acyclic/Sparse Closure of `WMF-1` (`thm:wmf-master`(iii)(a)):**
On any finite `r`-out-regular oriented digraph with stationary distribution `α`,
`WMF-1` holds on any `U ⊆ V` where every `u ∈ U` has `D[outN D u ∩ U]` acyclic (has a sink). -/
theorem wmf1_of_acyclic_outN_subset {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hf : IsQFree D 2) (hreg : IsOutRegular D r) {α : V → ℝ} (hnn : ∀ v, 0 ≤ α v)
    (U : Finset V)
    (hacyc : ∀ u ∈ U, (outN D u ∩ U).Nonempty →
      ∃ y ∈ outN D u ∩ U, outN D y ∩ (outN D u ∩ U) = ∅) :
    (∑ u ∈ U, α u * ((outN D u ∩ U).card : ℝ)) ≤
      ∑ u ∈ U, α u * ((secondOutN D u).card : ℝ) := by
  refine sum_le_sum fun u hu => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hnn u)
  by_cases hne : (outN D u ∩ U).Nonempty
  · obtain ⟨y, hy, hsink⟩ := hacyc u hu hne
    have hpt := pointwise_subset_secondOutN hf hreg U u hy
    rw [hsink, card_empty, add_zero] at hpt
    exact_mod_cast hpt
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- **Non-Regular Minimal-Subset Peeling for `WMF-1` (`thm:wmf-master`(iii)(b)):**
Every inclusion-minimal `U ⊆ V` violating `WMF-1` satisfies `α v > 0` for all `v ∈ U`,
and at `uMax ∈ argmax_{v ∈ U} α v`, `|N₂⁺(uMax)| + 2 ≤ |U|`. -/
theorem wmf1_minimal_subset_peeling {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hf : IsQFree D 2) {α : V → ℝ} (hst : IsStationary D r α)
    (U : Finset V)
    (hfail : (∑ u ∈ U, α u * ((secondOutN D u).card : ℝ)) <
      ∑ u ∈ U, α u * ((outN D u ∩ U).card : ℝ))
    (hmin : ∀ W ⊂ U,
      (∑ u ∈ W, α u * ((outN D u ∩ W).card : ℝ)) ≤
        ∑ u ∈ W, α u * ((secondOutN D u).card : ℝ)) :
    (∀ v ∈ U, 0 < α v) ∧
      ∃ uMax ∈ U, (secondOutN D uMax).card + 2 ≤ U.card := by
  have hU_ne : U.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hfail
    simp at hfail
  have hpeel : ∀ v ∈ U,
      α v * ((secondOutN D v).card : ℝ) <
      α v * ((outN D v ∩ U).card : ℝ) + ∑ u ∈ inN D v ∩ U, α u := by
    intro v hv
    let W := U.erase v
    have hWss : W ⊂ U := Finset.erase_ssubset hv
    have hWok := hmin W hWss
    have hlhs_sp : (∑ u ∈ U, α u * ((secondOutN D u).card : ℝ)) =
        α v * ((secondOutN D v).card : ℝ) + ∑ u ∈ W, α u * ((secondOutN D u).card : ℝ) := by
      rw [← add_sum_erase U (fun u => α u * ((secondOutN D u).card : ℝ)) hv]
    have hrhs_sp : (∑ u ∈ U, α u * ((outN D u ∩ U).card : ℝ)) =
        α v * ((outN D v ∩ U).card : ℝ) +
        (∑ u ∈ W, α u * ((outN D u ∩ W).card : ℝ)) +
        ∑ u ∈ inN D v ∩ U, α u := by
      rw [← add_sum_erase U (fun u => α u * ((outN D u ∩ U).card : ℝ)) hv]
      have hdiff : (∑ u ∈ W, α u * ((outN D u ∩ U).card : ℝ)) =
          (∑ u ∈ W, α u * ((outN D u ∩ W).card : ℝ)) + ∑ u ∈ inN D v ∩ U, α u := by
        have hstep : ∀ u ∈ W, α u * ((outN D u ∩ U).card : ℝ) =
            α u * ((outN D u ∩ W).card : ℝ) + if D u v then α u else 0 := fun u hu => by
          have huv_ne : u ≠ v := (mem_erase.mp hu).1
          by_cases hduv : D u v
          · have hset : outN D u ∩ U = insert v (outN D u ∩ W) := by
              ext x; simp only [mem_inter, mem_outN, mem_insert, W, mem_erase]
              constructor
              · rintro ⟨hux, hxU⟩
                by_cases hxv : x = v
                · exact Or.inl hxv
                · exact Or.inr ⟨hux, hxv, hxU⟩
              · rintro (rfl | ⟨hux, _, hxU⟩)
                · exact ⟨hduv, hv⟩
                · exact ⟨hux, hxU⟩
            have hvnot : v ∉ outN D u ∩ W := fun h => (mem_erase.mp (mem_inter.mp h).2).1 rfl
            rw [hset, card_insert_of_notMem hvnot, Nat.cast_add, Nat.cast_one]
            simp only [hduv, ↓reduceIte]; ring
          · have hset : outN D u ∩ U = outN D u ∩ W := by
              ext x; simp only [mem_inter, mem_outN, W, mem_erase]
              constructor
              · rintro ⟨hux, hxU⟩
                exact ⟨hux, fun hxv => hduv (hxv ▸ hux), hxU⟩
              · rintro ⟨hux, _, hxU⟩; exact ⟨hux, hxU⟩
            rw [hset]; simp only [hduv, ↓reduceIte, add_zero]
        rw [sum_congr rfl hstep, sum_add_distrib]
        congr 1
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext u; simp only [mem_filter, W, mem_erase, mem_inter, mem_inN]
        constructor
        · rintro ⟨⟨_, huU⟩, hduv⟩; exact ⟨hduv, huU⟩
        · rintro ⟨hduv, huU⟩
          exact ⟨⟨fun heq => isQFree_irrefl (by omega) hf v (heq ▸ hduv), huU⟩, hduv⟩
      linarith
    linarith
  have hpos : ∀ v ∈ U, 0 < α v := by
    intro v hv
    rcases (hst.1 v).lt_or_eq with hlt | heq0
    · exact hlt
    · exfalso
      have hsum0 : (∑ u ∈ inN D v, α u) = 0 := by rw [hst.2.2 v, ← heq0, mul_zero]
      have hβ0 : (∑ u ∈ inN D v ∩ U, α u) = 0 := by
        have hle : (∑ u ∈ inN D v ∩ U, α u) ≤ ∑ u ∈ inN D v, α u :=
          sum_le_sum_of_subset_of_nonneg inter_subset_left fun u _ _ => hst.1 u
        have hge : 0 ≤ ∑ u ∈ inN D v ∩ U, α u := sum_nonneg fun u _ => hst.1 u
        linarith
      have hp := hpeel v hv
      rw [← heq0, zero_mul, zero_mul, hβ0, add_zero] at hp
      exact lt_irrefl 0 hp
  refine ⟨hpos, ?_⟩
  obtain ⟨uMax, huMax, hmax⟩ := U.exists_max_image α hU_ne
  refine ⟨uMax, huMax, ?_⟩
  have hβ_le : (∑ u ∈ inN D uMax ∩ U, α u) ≤ α uMax * ((inN D uMax ∩ U).card : ℝ) := by
    calc (∑ u ∈ inN D uMax ∩ U, α u)
        ≤ ∑ _u ∈ inN D uMax ∩ U, α uMax := sum_le_sum fun u hu => hmax u (mem_inter.mp hu).2
      _ = ((inN D uMax ∩ U).card : ℝ) * α uMax := by rw [sum_const, nsmul_eq_mul]
      _ = α uMax * ((inN D uMax ∩ U).card : ℝ) := mul_comm _ _
  have hp := hpeel uMax huMax
  have hα_pos := hpos uMax huMax
  have hdeg_lt : ((secondOutN D uMax).card : ℝ) <
      ((outN D uMax ∩ U).card : ℝ) + ((inN D uMax ∩ U).card : ℝ) := by
    nlinarith
  have hdeg_nat : (secondOutN D uMax).card < (outN D uMax ∩ U).card + (inN D uMax ∩ U).card := by
    exact_mod_cast hdeg_lt
  have hdisj : Disjoint (outN D uMax ∩ U) (inN D uMax ∩ U) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact isQFree_asymm (le_refl 2) hf (mem_outN.mp (mem_inter.mp hx1).1) (mem_inN.mp (mem_inter.mp hx2).1)
  have hsub : (outN D uMax ∩ U) ∪ (inN D uMax ∩ U) ⊆ U.erase uMax := by
    intro x hx
    rcases mem_union.mp hx with h1 | h2
    · exact mem_erase.mpr ⟨fun heq => by rw [heq] at h1; exact isQFree_irrefl (by omega) hf uMax (mem_outN.mp (mem_inter.mp h1).1),
        (mem_inter.mp h1).2⟩
    · exact mem_erase.mpr ⟨fun heq => by rw [heq] at h2; exact isQFree_irrefl (by omega) hf uMax (mem_inN.mp (mem_inter.mp h2).1),
        (mem_inter.mp h2).2⟩
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_erase_of_mem huMax] at hle
  omega

/-! ### Private Structural Helpers for Small `3`-Free Induced Subdigraphs (`|S| ≤ 5`) -/

private lemma oriented_edges_le_choose_two {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) (S : Finset V) :
    2 * (∑ x ∈ S, (outN D x ∩ S).card) ≤ S.card * (S.card - 1) := by
  have h1 : (∑ x ∈ S, (outN D x ∩ S).card) = ∑ x ∈ S, ∑ y ∈ S, if D x y then 1 else 0 := by
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext y; simp [mem_inter, mem_outN, and_comm]
  have h2 : (∑ x ∈ S, (outN D x ∩ S).card) = ∑ x ∈ S, ∑ y ∈ S, if D y x then 1 else 0 := by
    rw [h1, sum_comm]
  have hadd : 2 * (∑ x ∈ S, (outN D x ∩ S).card) =
      ∑ x ∈ S, ∑ y ∈ S, ((if D x y then 1 else 0) + (if D y x then 1 else 0)) := by
    have htwo : 2 * (∑ x ∈ S, (outN D x ∩ S).card) =
        (∑ x ∈ S, ∑ y ∈ S, if D x y then 1 else 0) + (∑ x ∈ S, ∑ y ∈ S, if D y x then 1 else 0) := by
      rw [two_mul]; exact congrArg₂ (· + ·) h1 h2
    rw [htwo, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => (sum_add_distrib).symm
  rw [hadd]
  have hle : (∑ x ∈ S, ∑ y ∈ S, ((if D x y then 1 else 0) + (if D y x then 1 else 0))) ≤
      ∑ x ∈ S, ∑ y ∈ S, (if x = y then 0 else 1) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy
      have hirr := isQFree_irrefl (by omega) hf2 x
      simp [hirr]
    · simp only [hxy, ↓reduceIte]
      by_cases h1 : D x y
      · have h2 : ¬ D y x := isQFree_asymm (le_refl 2) hf2 h1
        simp [h1, h2]
      · split_ifs <;> omega
  have hrhs : (∑ x ∈ S, ∑ y ∈ S, (if x = y then 0 else 1)) = S.card * (S.card - 1) := by
    have hinner : ∀ x ∈ S, (∑ y ∈ S, (if x = y then 0 else 1)) = S.card - 1 := fun x hx => by
      rw [← add_sum_erase S (fun y => if x = y then 0 else 1) hx]
      simp only [↓reduceIte, zero_add]
      have h1 : ∀ y ∈ S.erase x, (if x = y then 0 else 1) = 1 := fun y hy => by
        have hne : x ≠ y := Ne.symm (mem_erase.mp hy).1
        simp only [hne, ↓reduceIte]
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hx]
    rw [sum_congr rfl hinner, sum_const, smul_eq_mul]
  omega

private lemma threeFree_card_le_three_exists_sink {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) {S : Finset V} (hne : S.Nonempty) (hle : S.card ≤ 3) :
    ∃ x ∈ S, outN D x ∩ S = ∅ := by
  by_contra h
  push Not at h
  obtain ⟨L, _, hLge, hLle, _, _, _, _⟩ := exists_min_cycle_in_noSink hf hne h
  omega

private lemma threeFree_card_four_noSink_edges {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) {S : Finset V} (hcard : S.card = 4)
    (hns : ∀ x ∈ S, (outN D x ∩ S).Nonempty) :
    (∑ x ∈ S, (outN D x ∩ S).card) = 4 := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨L, cyc, hLge, hLle, hinj, hcycS, hcycD, _⟩ := exists_min_cycle_in_noSink hf hne hns
  have hLeq : L = 4 := by omega
  subst hLeq
  have hSeq : univ.image cyc = S :=
    Finset.eq_of_subset_of_card_le
      (fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hcycS i)
      (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hcard])
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  have hdeg1 : ∀ i : Fin 4, (outN D (cyc i) ∩ S).card = 1 := by
    intro i
    let nxt : Fin 4 := ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
    have hsub : outN D (cyc i) ∩ S = {cyc nxt} := by
      ext z; simp only [mem_inter, mem_outN, mem_singleton]
      constructor
      · rintro ⟨hiz, hzS⟩
        rw [← hSeq] at hzS; obtain ⟨j, _, rfl⟩ := mem_image.mp hzS
        have hne0 : j ≠ i := fun heq => isQFree_irrefl (by omega) hf2 (cyc i) (heq ▸ hiz)
        let p3 : Fin 4 := ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by omega)⟩
        let p2 : Fin 4 := ⟨(i.1 + 2) % 4, Nat.mod_lt _ (by omega)⟩
        have hp3_next : (p3.1 + 1) % 4 = i.1 := by dsimp only [p3]; omega
        have hp2_next : (p2.1 + 1) % 4 = p3.1 := by dsimp only [p2, p3]; omega
        have hne3 : j ≠ p3 := fun heq => by
          have hd1 := hcycD p3
          have heq1 : (⟨(p3.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = i := Fin.ext hp3_next
          rw [heq1] at hd1
          exact isQFree_asymm (le_refl 2) hf2 (heq ▸ hiz) hd1
        have hne2 : j ≠ p2 := fun heq => by
          have hd2 := hcycD p2
          have hd3 := hcycD p3
          have heq2 : (⟨(p2.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = p3 := Fin.ext hp2_next
          have heq3 : (⟨(p3.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = i := Fin.ext hp3_next
          rw [heq2] at hd2; rw [heq3] at hd3
          exact isQFree_no_tri hf (heq ▸ hiz) hd2 hd3
        have hjval : j.1 = nxt.1 := by
          have h1 : j.1 ≠ i.1 := fun h => hne0 (Fin.ext h)
          have h2 : j.1 ≠ p2.1 := fun h => hne2 (Fin.ext h)
          have h3 : j.1 ≠ p3.1 := fun h => hne3 (Fin.ext h)
          dsimp only [nxt, p2, p3] at *; omega
        exact congrArg cyc (Fin.ext hjval)
      · rintro rfl; exact ⟨hcycD i, hcycS nxt⟩
    rw [hsub, card_singleton]
  have hSsum : (∑ x ∈ S, (outN D x ∩ S).card) = ∑ i : Fin 4, (outN D (cyc i) ∩ S).card := by
    rw [sum_congr hSeq.symm fun _ _ => rfl, sum_image (fun a _ b _ h => hinj h)]
  rw [hSsum, sum_congr rfl fun i _ => hdeg1 i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

private lemma threeFree_card_three_edges_three {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) {S : Finset V} (hcard : S.card = 3)
    (he : (∑ x ∈ S, (outN D x ∩ S).card) = 3) :
    ∃ w1 w2 w3 : V, S = {w1, w2, w3} ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
      D w1 w2 ∧ D w1 w3 ∧ D w2 w3 ∧
      (outN D w3 ∩ S).card = 0 ∧ (outN D w2 ∩ S).card = 1 ∧ (outN D w1 ∩ S).card = 2 := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  obtain ⟨w3, hw3S, hw30⟩ := threeFree_card_le_three_exists_sink hf (Finset.card_pos.mp (by rw [hcard]; omega)) (by rw [hcard])
  let S2 := S.erase w3
  have hS2_card : S2.card = 2 := by rw [card_erase_of_mem hw3S, hcard]
  obtain ⟨w2, hw2S2, hw20⟩ := threeFree_card_le_three_exists_sink hf (Finset.card_pos.mp (by rw [hS2_card]; omega)) (by rw [hS2_card]; omega)
  let S1 := S2.erase w2
  have hS1_card : S1.card = 1 := by rw [card_erase_of_mem hw2S2, hS2_card]
  obtain ⟨w1, hS1_eq⟩ := Finset.card_eq_one.mp hS1_card
  have hw1S1 : w1 ∈ S1 := hS1_eq ▸ mem_singleton_self w1
  have hw2S : w2 ∈ S := (mem_erase.mp hw2S2).2
  have hw2_ne3 : w2 ≠ w3 := (mem_erase.mp hw2S2).1
  have hw1_ne2 : w1 ≠ w2 := (mem_erase.mp hw1S1).1
  have hw1S2 : w1 ∈ S2 := (mem_erase.mp hw1S1).2
  have hw1_ne3 : w1 ≠ w3 := (mem_erase.mp hw1S2).1
  have hw1S : w1 ∈ S := (mem_erase.mp hw1S2).2
  have hSeq : S = {w1, w2, w3} := by
    ext z; simp only [mem_insert, mem_singleton]
    constructor
    · intro hz
      by_cases h3 : z = w3
      · exact Or.inr (Or.inr h3)
      · by_cases h2 : z = w2
        · exact Or.inr (Or.inl h2)
        · have hz1 : z ∈ S1 := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h3, hz⟩⟩
          rw [hS1_eq, mem_singleton] at hz1; exact Or.inl hz1
    · rintro (rfl | rfl | rfl) <;> assumption
  have hd3 : (outN D w3 ∩ S).card = 0 := by rw [hw30, card_empty]
  have hd2_le : (outN D w2 ∩ S).card ≤ 1 := by
    have hsub : outN D w2 ∩ S ⊆ {w3} := fun z hz => by
      by_contra hne3
      have hzS2 : z ∈ S2 := mem_erase.mpr ⟨mt mem_singleton.mpr hne3, (mem_inter.mp hz).2⟩
      have : z ∈ outN D w2 ∩ S2 := mem_inter.mpr ⟨(mem_inter.mp hz).1, hzS2⟩
      rw [hw20] at this; exact Finset.notMem_empty z this
    exact (card_le_card hsub).trans (by simp)
  have hd1_le : (outN D w1 ∩ S).card ≤ 2 := by
    have hsub : outN D w1 ∩ S ⊆ {w2, w3} := fun z hz => by
      have hzS := (mem_inter.mp hz).2
      rw [hSeq] at hzS; simp only [mem_insert, mem_singleton] at hzS ⊢
      rcases hzS with hzw1 | h2 | h3
      · rw [hzw1] at hz
        exact absurd (mem_outN.mp (mem_inter.mp hz).1) (isQFree_irrefl (by omega) hf2 w1)
      · exact Or.inl h2
      · exact Or.inr h3
    exact (card_le_card hsub).trans (card_le_two)
  have hsum_eq : (∑ x ∈ S, (outN D x ∩ S).card) =
      (outN D w1 ∩ S).card + (outN D w2 ∩ S).card + (outN D w3 ∩ S).card := by
    rw [hSeq, sum_insert (by simp [hw1_ne2, hw1_ne3]), sum_insert (by simp [hw2_ne3]), sum_singleton]
    omega
  have hd1 : (outN D w1 ∩ S).card = 2 := by omega
  have hd2 : (outN D w2 ∩ S).card = 1 := by omega
  have h23 : D w2 w3 := by
    have hsub : outN D w2 ∩ S ⊆ {w3} := fun z hz => by
      by_contra hne3
      have hzS2 : z ∈ S2 := mem_erase.mpr ⟨mt mem_singleton.mpr hne3, (mem_inter.mp hz).2⟩
      have : z ∈ outN D w2 ∩ S2 := mem_inter.mpr ⟨(mem_inter.mp hz).1, hzS2⟩
      rw [hw20] at this; exact Finset.notMem_empty z this
    have heq : outN D w2 ∩ S = {w3} := Finset.eq_of_subset_of_card_le hsub (by rw [hd2, card_singleton])
    exact mem_outN.mp (mem_inter.mp (heq.symm ▸ mem_singleton_self w3)).1
  have h1_eq : outN D w1 ∩ S = {w2, w3} := by
    have hsub : outN D w1 ∩ S ⊆ {w2, w3} := fun z hz => by
      have hzS := (mem_inter.mp hz).2
      rw [hSeq] at hzS; simp only [mem_insert, mem_singleton] at hzS ⊢
      rcases hzS with hzw1 | h2 | h3
      · rw [hzw1] at hz
        exact absurd (mem_outN.mp (mem_inter.mp hz).1) (isQFree_irrefl (by omega) hf2 w1)
      · exact Or.inl h2
      · exact Or.inr h3
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hd1, card_pair hw2_ne3])
  have h12 : D w1 w2 := mem_outN.mp (mem_inter.mp (h1_eq.symm ▸ mem_insert_self w2 {w3})).1
  have h13 : D w1 w3 := mem_outN.mp (mem_inter.mp (h1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self w3))).1
  exact ⟨w1, w2, w3, hSeq, hw1_ne2, hw1_ne3, hw2_ne3, h12, h13, h23, hd3, hd2, hd1⟩

private lemma threeFree_card_four_edges_six {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) {S : Finset V} (hcard : S.card = 4)
    (he : (∑ x ∈ S, (outN D x ∩ S).card) = 6) :
    ∃ z1 z2 z3 z4 : V, S = {z1, z2, z3, z4} ∧
      z1 ≠ z2 ∧ z1 ≠ z3 ∧ z1 ≠ z4 ∧ z2 ≠ z3 ∧ z2 ≠ z4 ∧ z3 ≠ z4 ∧
      (outN D z4 ∩ S).card = 0 ∧ (outN D z3 ∩ S).card = 1 ∧
      (outN D z2 ∩ S).card = 2 ∧ (outN D z1 ∩ S).card = 3 := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  have hex_sink : ∃ z4 ∈ S, outN D z4 ∩ S = ∅ := by
    by_contra h
    push Not at h
    have h4 := threeFree_card_four_noSink_edges hf hcard h
    omega
  obtain ⟨z4, hz4S, hz40⟩ := hex_sink
  let S3 := S.erase z4
  have hS3_card : S3.card = 3 := by rw [card_erase_of_mem hz4S, hcard]
  have hS3_le : (∑ x ∈ S3, (outN D x ∩ S3).card) ≤ 3 := by
    have h := oriented_edges_le_choose_two hf2 S3; rw [hS3_card] at h; omega
  have hsplit : (∑ x ∈ S, (outN D x ∩ S).card) =
      (∑ x ∈ S3, (outN D x ∩ S3).card) + ∑ x ∈ S3, if D x z4 then 1 else 0 := by
    rw [← add_sum_erase S (fun x => (outN D x ∩ S).card) hz4S, hz40, card_empty, zero_add]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    by_cases hxz : D x z4
    · have hset : outN D x ∩ S = insert z4 (outN D x ∩ S3) := by
        ext y; simp only [mem_inter, mem_outN, mem_insert, S3, mem_erase]
        constructor
        · rintro ⟨hxy, hyS⟩
          by_cases hyz : y = z4
          · exact Or.inl hyz
          · exact Or.inr ⟨hxy, hyz, hyS⟩
        · rintro (rfl | ⟨hxy, _, hyS⟩)
          · exact ⟨hxz, hz4S⟩
          · exact ⟨hxy, hyS⟩
      have hnot : z4 ∉ outN D x ∩ S3 := fun h => (mem_erase.mp (mem_inter.mp h).2).1 rfl
      rw [hset, card_insert_of_notMem hnot]; simp only [hxz, ↓reduceIte]
    · have hset : outN D x ∩ S = outN D x ∩ S3 := by
        ext y; simp only [mem_inter, mem_outN, S3, mem_erase]
        constructor
        · rintro ⟨hxy, hyS⟩; exact ⟨hxy, fun hyz => hxz (hyz ▸ hxy), hyS⟩
        · rintro ⟨hxy, _, hyS⟩; exact ⟨hxy, hyS⟩
      rw [hset]; simp only [hxz, ↓reduceIte, add_zero]
  have hto4_le : (∑ x ∈ S3, if D x z4 then 1 else 0) ≤ 3 := by
    calc (∑ x ∈ S3, if D x z4 then 1 else 0) ≤ ∑ _x ∈ S3, 1 := sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, hS3_card]
  have hS3_eq : (∑ x ∈ S3, (outN D x ∩ S3).card) = 3 := by omega
  have hto4_eq : (∑ x ∈ S3, if D x z4 then 1 else 0) = 3 := by omega
  have hall_to4 : ∀ x ∈ S3, D x z4 := by
    intro x hx
    by_contra hnot
    have hlt : (∑ y ∈ S3, if D y z4 then 1 else 0) < ∑ _y ∈ S3, 1 :=
      sum_lt_sum (fun _ _ => by split_ifs <;> omega) ⟨x, hx, by simp [hnot]⟩
    rw [sum_const, smul_eq_mul, mul_one, hS3_card] at hlt
    omega
  obtain ⟨z1, z2, z3, hS3eq, h12, h13, h23, _, _, _, hd3, hd2, hd1⟩ :=
    threeFree_card_three_edges_three hf hS3_card hS3_eq
  have hz1S3 : z1 ∈ S3 := hS3eq.symm ▸ mem_insert_self z1 _
  have hz2S3 : z2 ∈ S3 := hS3eq.symm ▸ mem_insert_of_mem (mem_insert_self z2 _)
  have hz3S3 : z3 ∈ S3 := hS3eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z3))
  have h14 : z1 ≠ z4 := (mem_erase.mp hz1S3).1
  have h24 : z2 ≠ z4 := (mem_erase.mp hz2S3).1
  have h34 : z3 ≠ z4 := (mem_erase.mp hz3S3).1
  have hSeq : S = {z1, z2, z3, z4} := by
    rw [← insert_erase hz4S, show S.erase z4 = S3 from rfl, hS3eq]
    ext y; simp only [mem_insert, mem_singleton]; tauto
  have hadd1 : ∀ x ∈ S3, (outN D x ∩ S).card = (outN D x ∩ S3).card + 1 := fun x hx => by
    have hset : outN D x ∩ S = insert z4 (outN D x ∩ S3) := by
      ext y; simp only [mem_inter, mem_outN, mem_insert, S3, mem_erase]
      constructor
      · rintro ⟨hxy, hyS⟩
        by_cases hyz : y = z4
        · exact Or.inl hyz
        · exact Or.inr ⟨hxy, hyz, hyS⟩
      · rintro (rfl | ⟨hxy, _, hyS⟩)
        · exact ⟨hall_to4 x hx, hz4S⟩
        · exact ⟨hxy, hyS⟩
    have hnot : z4 ∉ outN D x ∩ S3 := fun h => (mem_erase.mp (mem_inter.mp h).2).1 rfl
    rw [hset, card_insert_of_notMem hnot]
  refine ⟨z1, z2, z3, z4, hSeq, h12, h13, h14, h23, h24, h34,
    by rw [hz40, card_empty], by rw [hadd1 z3 hz3S3, hd3],
    by rw [hadd1 z2 hz2S3, hd2], by rw [hadd1 z1 hz1S3, hd1]⟩

private lemma threeFree_card_five_noSink_props {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) {F : Finset V} (hcard : F.card = 5)
    (hns : ∀ x ∈ F, (outN D x ∩ F).Nonempty) :
    (∑ x ∈ F, (outN D x ∩ F).card) ≤ 8 ∧
    (F.filter fun x => 2 ≤ (outN D x ∩ F).card).card ≤ 2 ∧
    ((∑ x ∈ F, (outN D x ∩ F).card) = 8 →
      ∃ y ∈ F, ∀ x ∈ F, x ≠ y → (outN D x ∩ F).card = 1) := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  by_cases hC5 : ∃ cyc : Fin 5 → V, Function.Injective cyc ∧ (∀ i, cyc i ∈ F) ∧
      (∀ i : Fin 5, D (cyc i) (cyc ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩))
  · obtain ⟨cyc, hinj, hcycF, hcycD⟩ := hC5
    have hFeq : univ.image cyc = F :=
      Finset.eq_of_subset_of_card_le
        (fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hcycF i)
        (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hcard])
    let P : Fin 5 → Prop := fun i => D (cyc i) (cyc ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩)
    have hdeg_i : ∀ i : Fin 5, (outN D (cyc i) ∩ F).card = 1 + if P i then 1 else 0 := by
      intro i
      let p1 : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
      let p2 : Fin 5 := ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩
      let p3 : Fin 5 := ⟨(i.1 + 3) % 5, Nat.mod_lt _ (by omega)⟩
      let p4 : Fin 5 := ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩
      have hp4_1 : (⟨(p4.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i := Fin.ext (by dsimp [p4]; omega)
      have hp3_1 : (⟨(p3.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = p4 := Fin.ext (by dsimp [p3, p4]; omega)
      have hsub : outN D (cyc i) ∩ F ⊆ {cyc p1, cyc p2} := fun z hz => by
        have hzF := (mem_inter.mp hz).2
        rw [← hFeq] at hzF; obtain ⟨j, _, rfl⟩ := mem_image.mp hzF
        have hiz : D (cyc i) (cyc j) := mem_outN.mp (mem_inter.mp hz).1
        have hne0 : j ≠ i := fun h => isQFree_irrefl (by omega) hf2 (cyc i) (h ▸ hiz)
        have hne4 : j ≠ p4 := fun h => by
          have hd := hcycD p4; rw [hp4_1] at hd
          exact isQFree_asymm (le_refl 2) hf2 (h ▸ hiz) hd
        have hne3 : j ≠ p3 := fun h => by
          have hd3 := hcycD p3; rw [hp3_1] at hd3
          have hd4 := hcycD p4; rw [hp4_1] at hd4
          exact isQFree_no_tri hf (h ▸ hiz) hd3 hd4
        have hj : j = p1 ∨ j = p2 := by
          have h0 : j.1 ≠ i.1 := fun h => hne0 (Fin.ext h)
          have h3 : j.1 ≠ p3.1 := fun h => hne3 (Fin.ext h)
          have h4 : j.1 ≠ p4.1 := fun h => hne4 (Fin.ext h)
          by_cases h1 : j.1 = p1.1
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Fin.ext (by dsimp only [p1, p2, p3, p4] at *; omega))
        rcases hj with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
      have hp1_mem : cyc p1 ∈ outN D (cyc i) ∩ F := mem_inter.mpr ⟨mem_outN.mpr (hcycD i), hcycF p1⟩
      have hp12_ne : cyc p1 ≠ cyc p2 := fun h => by
        have hval := congrArg Fin.val (hinj h); dsimp only [p1, p2] at hval; omega
      by_cases hPi : P i
      · have hp2_mem : cyc p2 ∈ outN D (cyc i) ∩ F := mem_inter.mpr ⟨mem_outN.mpr hPi, hcycF p2⟩
        have heq : outN D (cyc i) ∩ F = {cyc p1, cyc p2} :=
          Finset.eq_of_subset_of_card_le hsub
            (card_le_card (insert_subset hp1_mem (singleton_subset_iff.mpr hp2_mem)))
        rw [heq, card_pair hp12_ne]; simp only [hPi, ↓reduceIte]
      · have heq : outN D (cyc i) ∩ F = {cyc p1} := by
          ext z; constructor
          · intro hz
            rcases mem_insert.mp (hsub hz) with rfl | hz2
            · exact mem_singleton_self _
            · rw [mem_singleton.mp hz2] at hz
              exact absurd (mem_outN.mp (mem_inter.mp hz).1) hPi
          · intro hz; rw [mem_singleton.mp hz]; exact hp1_mem
        rw [heq, card_singleton]; simp only [hPi, ↓reduceIte]
    have hno_consec : ∀ i : Fin 5, ¬ (P i ∧ P ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩) := by
      intro i ⟨h1, h2⟩
      let p2 : Fin 5 := ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩
      let p4 : Fin 5 := ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩
      have hp22 : (⟨(p2.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = p4 := Fin.ext (by dsimp [p2, p4]; omega)
      have hp41 : (⟨(p4.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i := Fin.ext (by dsimp [p4]; omega)
      have hd2 : D (cyc p2) (cyc p4) := hp22 ▸ h2
      have hd3 : D (cyc p4) (cyc i) := hp41 ▸ hcycD p4
      exact isQFree_no_tri hf h1 hd2 hd3
    have hP_le : (∑ i : Fin 5, if P i then 1 else 0) ≤ 2 := by
      let b : Fin 5 → ℕ := fun i => if P i then 1 else 0
      have hpair : ∀ i : Fin 5, b i + b ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩ ≤ 1 := fun i => by
        dsimp only [b]; have := hno_consec i; split_ifs <;> tauto
      have h02 : b 0 + b 2 ≤ 1 := hpair 0
      have h24 : b 2 + b 4 ≤ 1 := hpair 2
      have h41 : b 4 + b 1 ≤ 1 := hpair 4
      have h13 : b 1 + b 3 ≤ 1 := hpair 1
      have h30 : b 3 + b 0 ≤ 1 := hpair 3
      have hsum5 : (∑ i : Fin 5, b i) = b 0 + b 1 + b 2 + b 3 + b 4 := Fin.sum_univ_five b
      change ∑ i : Fin 5, b i ≤ 2
      omega
    have hsumF : (∑ x ∈ F, (outN D x ∩ F).card) = 5 + ∑ i : Fin 5, if P i then 1 else 0 := by
      have hFsum : (∑ x ∈ F, (outN D x ∩ F).card) = ∑ i : Fin 5, (outN D (cyc i) ∩ F).card := by
        rw [sum_congr hFeq.symm fun _ _ => rfl, sum_image (fun a _ b _ h => hinj h)]
      have h1 : (∑ i : Fin 5, (outN D (cyc i) ∩ F).card) = ∑ i : Fin 5, (1 + if P i then 1 else 0) :=
        sum_congr rfl fun i _ => hdeg_i i
      rw [hFsum, h1, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hge2 : (F.filter fun x => 2 ≤ (outN D x ∩ F).card).card = ∑ i : Fin 5, if P i then 1 else 0 := by
      have hfilt : (F.filter fun x => 2 ≤ (outN D x ∩ F).card) =
          (univ.filter fun i : Fin 5 => P i).image cyc := by
        ext z; simp only [mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨hzF, h2⟩
          rw [← hFeq] at hzF; obtain ⟨i, _, rfl⟩ := mem_image.mp hzF
          refine ⟨i, ?_, rfl⟩
          rw [hdeg_i i] at h2; by_contra hn; simp only [hn, ↓reduceIte] at h2; omega
        · rintro ⟨i, hPi, rfl⟩
          exact ⟨hcycF i, by rw [hdeg_i i]; simp only [hPi, ↓reduceIte]; omega⟩
      rw [hfilt, card_image_of_injective _ hinj, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact ⟨by omega, by omega, fun h8 => by omega⟩
  · -- No `C_5` in `F`: shortest cycle has length `4`, so `F = insert y (image cyc)` with chordless `C_4`.
    obtain ⟨L, cyc, hLge, hLle, hinj, hcycF, hcycD, _⟩ :=
      exists_min_cycle_in_noSink hf (Finset.card_pos.mp (by omega)) hns
    have hLeq : L = 4 := by
      by_contra hne4
      have hL5 : L = 5 := by omega
      subst hL5
      exact hC5 ⟨cyc, hinj, hcycF, hcycD⟩
    subst hLeq
    let C4 : Finset V := univ.image cyc
    have hC4_card : C4.card = 4 := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hC4_sub : C4 ⊆ F := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hcycF i
    have hsdiff_card : (F \ C4).card = 1 := by rw [card_sdiff_of_subset hC4_sub, hcard, hC4_card]
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hyF : y ∈ F := (mem_sdiff.mp (hy_eq ▸ mem_singleton_self y)).1
    have hy_notC4 : y ∉ C4 := (mem_sdiff.mp (hy_eq ▸ mem_singleton_self y)).2
    have hFeq : insert y C4 = F := by
      ext z; simp only [mem_insert]
      constructor
      · rintro (rfl | hz); exact hyF; exact hC4_sub hz
      · intro hz
        by_cases hC : z ∈ C4
        · exact Or.inr hC
        · left; exact mem_singleton.mp (hy_eq ▸ mem_sdiff.mpr ⟨hz, hC⟩)
    -- `C4` is chordless: `outN D (cyc i) ∩ C4 = {cyc (i+1)}`.
    have hC4_deg1 : ∀ i : Fin 4, (outN D (cyc i) ∩ C4).card = 1 := by
      intro i
      let p1 : Fin 4 := ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
      let p2 : Fin 4 := ⟨(i.1 + 2) % 4, Nat.mod_lt _ (by omega)⟩
      let p3 : Fin 4 := ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by omega)⟩
      have hp3_1 : (⟨(p3.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = i := Fin.ext (by dsimp [p3]; omega)
      have hp2_1 : (⟨(p2.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = p3 := Fin.ext (by dsimp [p2, p3]; omega)
      have hset : outN D (cyc i) ∩ C4 = {cyc p1} := by
        ext z; simp only [mem_inter, mem_outN, mem_singleton]
        constructor
        · rintro ⟨hiz, hzC⟩
          obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
          have hne0 : j ≠ i := fun h => isQFree_irrefl (by omega) hf2 (cyc i) (h ▸ hiz)
          have hne3 : j ≠ p3 := fun h => by
            have hd := hcycD p3; rw [hp3_1] at hd
            exact isQFree_asymm (le_refl 2) hf2 (h ▸ hiz) hd
          have hne2 : j ≠ p2 := fun h => by
            have hd2 := hcycD p2; rw [hp2_1] at hd2
            have hd3 := hcycD p3; rw [hp3_1] at hd3
            exact isQFree_no_tri hf (h ▸ hiz) hd2 hd3
          have hj : j.1 = p1.1 := by
            have h0 : j.1 ≠ i.1 := fun h => hne0 (Fin.ext h)
            have h2 : j.1 ≠ p2.1 := fun h => hne2 (Fin.ext h)
            have h3 : j.1 ≠ p3.1 := fun h => hne3 (Fin.ext h)
            dsimp only [p1, p2, p3] at *; omega
          exact congrArg cyc (Fin.ext hj)
        · rintro rfl; exact ⟨hcycD i, mem_image_of_mem cyc (mem_univ p1)⟩
      rw [hset, card_singleton]
    have hdeg_cyc : ∀ i : Fin 4, (outN D (cyc i) ∩ F).card = 1 + if D (cyc i) y then 1 else 0 := by
      intro i
      rw [← hFeq]
      by_cases hiy : D (cyc i) y
      · have hset : outN D (cyc i) ∩ insert y C4 = insert y (outN D (cyc i) ∩ C4) := by
          ext z; simp only [mem_inter, mem_outN, mem_insert]
          constructor
          · rintro ⟨hiz, rfl | hzC⟩; exact Or.inl rfl; exact Or.inr ⟨hiz, hzC⟩
          · rintro (rfl | ⟨hiz, hzC⟩); exact ⟨hiy, Or.inl rfl⟩; exact ⟨hiz, Or.inr hzC⟩
        have hnot : y ∉ outN D (cyc i) ∩ C4 := fun h => hy_notC4 (mem_inter.mp h).2
        rw [hset, card_insert_of_notMem hnot, hC4_deg1 i]; simp only [hiy, ↓reduceIte]
      · have hset : outN D (cyc i) ∩ insert y C4 = outN D (cyc i) ∩ C4 := by
          ext z; simp only [mem_inter, mem_outN, mem_insert]
          constructor
          · rintro ⟨hiz, rfl | hzC⟩; exact absurd hiz hiy; exact ⟨hiz, hzC⟩
          · rintro ⟨hiz, hzC⟩; exact ⟨hiz, Or.inr hzC⟩
        rw [hset, hC4_deg1 i]; simp only [hiy, ↓reduceIte, add_zero]
    have hy_deg_le : (outN D y ∩ F).card ≤ 4 := by
      have hsub : outN D y ∩ F ⊆ C4 := fun z hz => by
        have hzF := (mem_inter.mp hz).2
        rw [← hFeq] at hzF
        rcases mem_insert.mp hzF with hzy | hzC
        · rw [hzy] at hz
          exact absurd (mem_outN.mp (mem_inter.mp hz).1) (isQFree_irrefl (by omega) hf2 y)
        · exact hzC
      exact (card_le_card hsub).trans hC4_card.le
    by_cases hsrc : ∀ i : Fin 4, ¬ D (cyc i) y
    · -- Subcase B1: `y` has NO in-arcs from `C4`.
      have hall1 : ∀ x ∈ C4, (outN D x ∩ F).card = 1 := fun x hx => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        rw [hdeg_cyc i]; simp only [hsrc i, ↓reduceIte, add_zero]
      have hsumF : (∑ x ∈ F, (outN D x ∩ F).card) = (outN D y ∩ F).card + 4 := by
        have hsp : (∑ x ∈ F, (outN D x ∩ F).card) = (outN D y ∩ F).card + ∑ x ∈ C4, (outN D x ∩ F).card := by
          rw [sum_congr hFeq.symm fun _ _ => rfl, sum_insert hy_notC4]
        rw [hsp, sum_congr rfl hall1, sum_const, smul_eq_mul, mul_one, hC4_card]
      have hge2_sub : (F.filter fun x => 2 ≤ (outN D x ∩ F).card) ⊆ {y} := fun x hx => by
        obtain ⟨hxF, h2⟩ := mem_filter.mp hx
        rw [← hFeq] at hxF
        rcases mem_insert.mp hxF with hxy | hxC
        · exact mem_singleton.mpr hxy
        · have := hall1 x hxC; omega
      refine ⟨by omega, (card_le_card hge2_sub).trans (by simp), fun _ => ⟨y, hyF, fun x hxF hxy => ?_⟩⟩
      rw [← hFeq] at hxF
      rcases mem_insert.mp hxF with hxy' | hxC
      · exact absurd hxy' hxy
      · exact hall1 x hxC
    · -- Subcase B2: `∃ a, D (cyc a) y`. Unique in-arc and unique out-arc `y → cyc (a+2)`!
      push Not at hsrc
      obtain ⟨a, ha_y⟩ := hsrc
      obtain ⟨z0, hz0⟩ := hns y hyF
      have hz0C : z0 ∈ C4 := by
        have hF := (mem_inter.mp hz0).2; rw [← hFeq] at hF
        rcases mem_insert.mp hF with hz0y | hC
        · rw [hz0y] at hz0
          exact absurd (mem_outN.mp (mem_inter.mp hz0).1) (isQFree_irrefl (by omega) hf2 y)
        · exact hC
      obtain ⟨b0, _, rfl⟩ := mem_image.mp hz0C
      have hy_b0 : D y (cyc b0) := mem_outN.mp (mem_inter.mp hz0).1
      -- Helper: for ANY `i, j : Fin 4`, `D (cyc i) y → D y (cyc j) → j.1 = (i.1 + 2) % 4`!
      have hforce : ∀ i j : Fin 4, D (cyc i) y → D y (cyc j) → j.1 = (i.1 + 2) % 4 := by
        intro i j hiy hyj
        have hne0 : j ≠ i := fun h => isQFree_asymm (le_refl 2) hf2 hiy (h ▸ hyj)
        let p1 : Fin 4 := ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
        let p3 : Fin 4 := ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by omega)⟩
        have hp3_1 : (⟨(p3.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = i := Fin.ext (by dsimp [p3]; omega)
        have hne3 : j ≠ p3 := fun h => by
          have hd := hcycD p3; rw [hp3_1] at hd
          exact isQFree_no_tri hf hiy (h ▸ hyj) hd
        have hne1 : j ≠ p1 := fun h => by
          -- Would build a `C_5`: `cyc i → y → cyc p1 → cyc p2 → cyc p3 → cyc i`!
          let p2 : Fin 4 := ⟨(i.1 + 2) % 4, Nat.mod_lt _ (by omega)⟩
          let seq5 : Fin 5 → V := fun k =>
            match k.1 with
            | 0 => cyc i
            | 1 => y
            | 2 => cyc p1
            | 3 => cyc p2
            | _ => cyc p3
          have h5_ne : ∀ r s : Fin 5, r ≠ s → seq5 r ≠ seq5 s := by
            intro r s hrs
            have hC_ne : ∀ u v : Fin 4, u ≠ v → cyc u ≠ cyc v := fun u v h heq => h (hinj heq)
            have hy_ne : ∀ u : Fin 4, y ≠ cyc u := fun u heq => hy_notC4 (heq ▸ mem_image_of_mem cyc (mem_univ u))
            have hp01 : i ≠ p1 := fun h0 => by have := congrArg Fin.val h0; dsimp [p1] at this; omega
            have hp02 : i ≠ p2 := fun h0 => by have := congrArg Fin.val h0; dsimp [p2] at this; omega
            have hp03 : i ≠ p3 := fun h0 => by have := congrArg Fin.val h0; dsimp [p3] at this; omega
            have hp12 : p1 ≠ p2 := fun h0 => by have := congrArg Fin.val h0; dsimp [p1, p2] at this; omega
            have hp13 : p1 ≠ p3 := fun h0 => by have := congrArg Fin.val h0; dsimp [p1, p3] at this; omega
            have hp23 : p2 ≠ p3 := fun h0 => by have := congrArg Fin.val h0; dsimp [p2, p3] at this; omega
            fin_cases r <;> fin_cases s <;> simp only [seq5] at *
            all_goals try exact absurd rfl hrs
            all_goals try exact (hy_ne _).symm
            all_goals try exact hy_ne _
            all_goals try exact hC_ne _ _ hp01
            all_goals try exact (hC_ne _ _ hp01).symm
            all_goals try exact hC_ne _ _ hp02
            all_goals try exact (hC_ne _ _ hp02).symm
            all_goals try exact hC_ne _ _ hp03
            all_goals try exact (hC_ne _ _ hp03).symm
            all_goals try exact hC_ne _ _ hp12
            all_goals try exact (hC_ne _ _ hp12).symm
            all_goals try exact hC_ne _ _ hp13
            all_goals try exact (hC_ne _ _ hp13).symm
            all_goals try exact hC_ne _ _ hp23
            all_goals try exact (hC_ne _ _ hp23).symm
          have hinj5 : Function.Injective seq5 := fun r s h => by
            by_contra hrs; exact h5_ne r s hrs h
          have hmem5 : ∀ k : Fin 5, seq5 k ∈ F := fun k => by
            fin_cases k <;> simp only [seq5] <;> first | exact hcycF _ | exact hyF
          have hD5 : ∀ k : Fin 5, D (seq5 k) (seq5 ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩) := fun k => by
            fin_cases k <;> dsimp only [seq5]
            · exact hiy
            · exact h ▸ hyj
            · have heq : (⟨(p1.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = p2 :=
                Fin.ext (by dsimp [p1, p2]; omega)
              exact heq ▸ hcycD p1
            · have heq : (⟨(p2.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = p3 :=
                Fin.ext (by dsimp [p2, p3]; omega)
              exact heq ▸ hcycD p2
            · exact hp3_1 ▸ hcycD p3
          exact hC5 ⟨seq5, hinj5, hmem5, hD5⟩
        have h0 : j.1 ≠ i.1 := fun h => hne0 (Fin.ext h)
        have h1 : j.1 ≠ p1.1 := fun h => hne1 (Fin.ext h)
        have h3 : j.1 ≠ p3.1 := fun h => hne3 (Fin.ext h)
        dsimp only [p1, p3] at *; omega
      have hb0_eq : b0.1 = (a.1 + 2) % 4 := hforce a b0 ha_y hy_b0
      have hy_out_eq : outN D y ∩ F = {cyc b0} := by
        ext z; simp only [mem_inter, mem_outN, mem_singleton]
        constructor
        · rintro ⟨hyz, hzF⟩
          rw [← hFeq] at hzF
          rcases mem_insert.mp hzF with hzy | hzC
          · rw [hzy] at hyz
            exact absurd hyz (isQFree_irrefl (by omega) hf2 y)
          · obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
            have hj := hforce a j ha_y hyz
            exact congrArg cyc (Fin.ext (by omega))
        · rintro rfl; exact ⟨hy_b0, hcycF b0⟩
      have ha_uniq : ∀ i : Fin 4, D (cyc i) y → i = a := fun i hiy => by
        have h1 := hforce i b0 hiy hy_b0
        exact Fin.ext (by omega)
      have hdeg_cyc' : ∀ i : Fin 4, (outN D (cyc i) ∩ F).card = if i = a then 2 else 1 := fun i => by
        rw [hdeg_cyc i]
        by_cases hia : i = a
        · subst hia; simp only [ha_y, ↓reduceIte]
        · have hnot : ¬ D (cyc i) y := fun h => hia (ha_uniq i h)
          simp only [hnot, hia, ↓reduceIte, add_zero]
      have hsumF : (∑ x ∈ F, (outN D x ∩ F).card) = 6 := by
        have hsp : (∑ x ∈ F, (outN D x ∩ F).card) = (outN D y ∩ F).card + ∑ i : Fin 4, (outN D (cyc i) ∩ F).card := by
          rw [sum_congr hFeq.symm fun _ _ => rfl, sum_insert hy_notC4,
            show C4 = univ.image cyc from rfl, sum_image (fun i _ j _ h => hinj h)]
        have hsumC4 : (∑ i : Fin 4, (outN D (cyc i) ∩ F).card) = 5 := by
          rw [sum_congr rfl fun i _ => hdeg_cyc' i]
          rw [← add_sum_erase univ (fun i : Fin 4 => if i = a then 2 else 1) (mem_univ a)]
          simp only [↓reduceIte]
          have hrest : ∀ i ∈ univ.erase a, (if i = a then 2 else 1) = 1 := fun i hi => by
            have hne := (mem_erase.mp hi).1; simp only [hne, ↓reduceIte]
          rw [sum_congr rfl hrest, sum_const, smul_eq_mul, mul_one,
            card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
        rw [hsp, hy_out_eq, card_singleton, hsumC4]
      have hge2_sub : (F.filter fun x => 2 ≤ (outN D x ∩ F).card) ⊆ {cyc a} := fun x hx => by
        obtain ⟨hxF, h2⟩ := mem_filter.mp hx
        rw [← hFeq] at hxF
        rcases mem_insert.mp hxF with hxy | hxC
        · rw [hxy, hy_out_eq, card_singleton] at h2; omega
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hxC
          rw [hdeg_cyc' i] at h2
          by_cases hia : i = a
          · subst hia; exact mem_singleton_self _
          · simp only [hia, ↓reduceIte] at h2; omega
      exact ⟨by omega, (card_le_card hge2_sub).trans (by simp), fun h8 => by omega⟩

/-- **Non-Regular `r = 6` `3`-Free Minimum Out-Degree (`thm:r6-vbad-indep`(i) core):**
Every `6`-vertex `3`-free induced subdigraph `H` has a vertex of out-degree `≤ 1` inside `H`. -/
theorem r6_exists_deg_le_one {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) {H : Finset V} (hcard : H.card = 6) :
    ∃ x ∈ H, (outN D x ∩ H).card ≤ 1 := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  by_contra h
  push Not at h
  have hge2 : ∀ x ∈ H, 2 ≤ (outN D x ∩ H).card := fun x hx => h x hx
  have hin_le1 : ∀ x ∈ H, (inN D x ∩ H).card ≤ 1 := by
    intro x hx
    let Ox := outN D x ∩ H
    let Ix := inN D x ∩ H
    let N2x := (H \ insert x Ox).filter fun w => ∃ y ∈ Ox, D y w
    have hdisj1 : Disjoint ({x} : Finset V) Ox := by
      rw [disjoint_singleton_left]; intro hxO
      exact isQFree_irrefl (by omega) hf2 x (mem_outN.mp (mem_inter.mp hxO).1)
    have hdisj2 : Disjoint ({x} ∪ Ox) Ix := by
      rw [Finset.disjoint_union_left]
      refine ⟨by rw [disjoint_singleton_left]; intro hI; exact isQFree_irrefl (by omega) hf2 x (mem_inN.mp (mem_inter.mp hI).1),
        by rw [Finset.disjoint_left]; intro w hO hI; exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hO).1) (mem_inN.mp (mem_inter.mp hI).1)⟩
    have hdisj3 : Disjoint (({x} ∪ Ox) ∪ Ix) N2x := by
      rw [Finset.disjoint_left]; intro w hw hN2
      obtain ⟨hw_sd, y, hyO, hyw⟩ := mem_filter.mp hN2
      have hw_not_xO := (mem_sdiff.mp hw_sd).2
      rcases mem_union.mp hw with h1 | hI
      · rcases mem_union.mp h1 with hx' | hO
        · exact hw_not_xO (mem_insert.mpr (Or.inl (mem_singleton.mp hx')))
        · exact hw_not_xO (mem_insert.mpr (Or.inr hO))
      · exact isQFree_no_tri hf (mem_outN.mp (mem_inter.mp hyO).1) hyw (mem_inN.mp (mem_inter.mp hI).1)
    have hsub : (({x} ∪ Ox) ∪ Ix) ∪ N2x ⊆ H :=
      union_subset (union_subset (union_subset (singleton_subset_iff.mpr hx) inter_subset_right) inter_subset_right)
        ((filter_subset _ _).trans sdiff_subset)
    have hpack := card_le_card hsub
    rw [card_union_of_disjoint hdisj3, card_union_of_disjoint hdisj2,
      card_union_of_disjoint hdisj1, card_singleton, hcard] at hpack
    have hOx_ge2 : 2 ≤ Ox.card := hge2 x hx
    have hOx_N2 : 4 ≤ Ox.card + N2x.card := by
      by_cases h4 : 4 ≤ Ox.card
      · omega
      · have hOx_ne : Ox.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨yStar, hyStarO, hsink⟩ := threeFree_card_le_three_exists_sink hf hOx_ne (by omega)
        have hsubN2 : outN D yStar ∩ H ⊆ N2x := fun w hw => by
          have hyw : D yStar w := mem_outN.mp (mem_inter.mp hw).1
          have hwH : w ∈ H := (mem_inter.mp hw).2
          refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwH, ?_⟩, yStar, hyStarO, hyw⟩
          intro hmem
          rcases mem_insert.mp hmem with rfl | hwO
          · exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hyStarO).1) hyw
          · have : w ∈ outN D yStar ∩ Ox := mem_inter.mpr ⟨(mem_inter.mp hw).1, hwO⟩
            rw [hsink] at this; exact Finset.notMem_empty w this
        have hN2_ge2 : 2 ≤ N2x.card := (hge2 yStar (mem_inter.mp hyStarO).2).trans (card_le_card hsubN2)
        omega
    change Ix.card ≤ 1
    omega
  have hsum_out : 12 ≤ ∑ x ∈ H, (outN D x ∩ H).card := by
    calc 12 = ∑ _x ∈ H, 2 := by rw [sum_const, smul_eq_mul, hcard]
      _ ≤ ∑ x ∈ H, (outN D x ∩ H).card := sum_le_sum hge2
  have hsum_in : (∑ x ∈ H, (inN D x ∩ H).card) ≤ 6 := by
    calc (∑ x ∈ H, (inN D x ∩ H).card) ≤ ∑ _x ∈ H, 1 := sum_le_sum hin_le1
      _ = 6 := by rw [sum_const, smul_eq_mul, mul_one, hcard]
  have hsum_eq : (∑ x ∈ H, (outN D x ∩ H).card) = ∑ x ∈ H, (inN D x ∩ H).card := by
    have hA : (∑ x ∈ H, (outN D x ∩ H).card) = ∑ x ∈ H, ∑ y ∈ H, if D x y then 1 else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext y; simp [mem_inter, mem_outN, and_comm]
    have hB : (∑ y ∈ H, (inN D y ∩ H).card) = ∑ y ∈ H, ∑ x ∈ H, if D x y then 1 else 0 := by
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext x; simp [mem_inter, mem_inN, and_comm]
    rw [hA, hB, sum_comm]
  omega

/-- **Non-Regular `r = 6` `3`-Free Minimum Second Neighborhood (`thm:r6-vbad-indep`(i)):**
Every finite `6`-out-regular `3`-free digraph `D` (ZERO in-regularity!) satisfies `|N₂⁺(u)| ≥ 5`
for every vertex `u`. -/
theorem r6_min_secondOutN {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) (u : V) :
    5 ≤ (secondOutN D u).card := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  obtain ⟨yStar, hyStar, hdeg⟩ := r6_exists_deg_le_one hf (hreg u)
  have hsub : outN D yStar \ outN D u ⊆ secondOutN D u := fun w hw => by
    obtain ⟨hyw, hnot⟩ := mem_sdiff.mp hw
    refine mem_secondOutN.mpr ⟨?_, fun h => hnot (mem_outN.mpr h), yStar, mem_outN.mp hyStar, mem_outN.mp hyw⟩
    rintro rfl
    exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hyStar) (mem_outN.mp hyw)
  have hsd := card_sdiff_add_card_inter (outN D yStar) (outN D u)
  rw [hreg yStar] at hsd
  have hle := card_le_card hsub
  omega

/-- **FLAGSHIP NON-REGULAR `r = 6` `3`-FREE INDEPENDENCE OF `V_bad` (`thm:r6-vbad-indep`(ii)):**
For EVERY finite `6`-out-regular `3`-free digraph `D` (ZERO in-regularity assumed!),
`V_bad := {u : |N₂⁺(u)| = 5}` is an INDEPENDENT SET in `D`:
whenever `|N₂⁺(u)| = 5` and `D u v`, we have `|N₂⁺(v)| ≥ 6`. -/
theorem r6_vbad_independent {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {u v : V}
    (hu : (secondOutN D u).card = 5) (huv : D u v) :
    6 ≤ (secondOutN D v).card := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  let H : Finset V := outN D u
  let B : Finset V := secondOutN D u
  have hH_card : H.card = 6 := hreg u
  have hB_card : B.card = 5 := hu
  have hvH : v ∈ H := mem_outN.mpr huv
  have hHB_disj : Disjoint H B := by
    rw [Finset.disjoint_left]; intro w hwH hwB
    exact (mem_secondOutN.mp hwB).2.1 (mem_outN.mp hwH)
  have hout_H_sub : ∀ x ∈ H, outN D x ⊆ H ∪ B := fun x hx w hw => by
    by_cases hwH : w ∈ H
    · exact mem_union_left _ hwH
    · refine mem_union_right _ (mem_secondOutN.mpr ⟨?_, fun h => hwH (mem_outN.mpr h), x, mem_outN.mp hx, mem_outN.mp hw⟩)
      rintro rfl
      exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hx) (mem_outN.mp hw)
  have hH_nosink : ∀ x ∈ H, 1 ≤ (outN D x ∩ H).card := by
    intro x hx
    by_contra h0
    have hemp : outN D x ∩ H = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsubB : outN D x ⊆ B := fun w hw => by
      rcases mem_union.mp (hout_H_sub x hx hw) with hwH | hwB
      · have : w ∈ outN D x ∩ H := mem_inter.mpr ⟨hw, hwH⟩
        rw [hemp] at this; exact (Finset.notMem_empty w this).elim
      · exact hwB
    have hle := card_le_card hsubB
    rw [hreg x, hB_card] at hle; omega
  let Av : Finset V := outN D v ∩ H
  let Sv : Finset V := outN D v ∩ B
  let NH : Finset V := secondOutN D v ∩ H
  let NB : Finset V := secondOutN D v ∩ B
  let Next : Finset V := secondOutN D v \ (H ∪ B)
  let H' : Finset V := Av ∪ NH
  let RB : Finset V := B \ Sv
  let a : ℕ := Av.card
  let s : ℕ := Sv.card
  let h : ℕ := H'.card
  let nB : ℕ := NB.card
  let nE : ℕ := Next.card
  have hAvSv_disj : Disjoint Av Sv := Disjoint.mono inter_subset_right inter_subset_right hHB_disj
  have hAvSv_eq : Av ∪ Sv = outN D v := by
    ext w; simp only [Av, Sv, mem_union, mem_inter]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      rcases mem_union.mp (hout_H_sub v hvH hw) with hH | hB
      · exact Or.inl ⟨hw, hH⟩
      · exact Or.inr ⟨hw, hB⟩
  have has_eq : a + s = 6 := by
    have := card_union_of_disjoint hAvSv_disj
    rw [hAvSv_eq, hreg v] at this; exact this.symm
  have ha_ge1 : 1 ≤ a := hH_nosink v hvH
  have ha_le5 : a ≤ 5 := by
    have hsub : Av ⊆ H.erase v := fun w hw =>
      mem_erase.mpr ⟨fun heq => by rw [heq] at hw; exact isQFree_irrefl (by omega) hf2 v (mem_outN.mp (mem_inter.mp hw).1),
        (mem_inter.mp hw).2⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hvH, hH_card] at this; exact this
  have hAvNH_disj : Disjoint Av NH := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact (mem_secondOutN.mp (mem_inter.mp h2).1).2.1 (mem_outN.mp (mem_inter.mp h1).1)
  have hh_eq : h = a + NH.card := card_union_of_disjoint hAvNH_disj
  have hH'_sub : H' ⊆ H.erase v := union_subset
    (fun w hw => mem_erase.mpr ⟨fun heq => by rw [heq] at hw; exact isQFree_irrefl (by omega) hf2 v (mem_outN.mp (mem_inter.mp hw).1),
      (mem_inter.mp hw).2⟩)
    (fun w hw => mem_erase.mpr ⟨(mem_secondOutN.mp (mem_inter.mp hw).1).1, (mem_inter.mp hw).2⟩)
  have hh_le5 : h ≤ 5 := by
    have := card_le_card hH'_sub
    rw [card_erase_of_mem hvH, hH_card] at this; exact this
  have hN2v_card : (secondOutN D v).card = (h - a) + (nB + nE) := by
    have hd1 : Disjoint NH NB := Disjoint.mono inter_subset_right inter_subset_right hHB_disj
    have hd2 : Disjoint (NH ∪ NB) Next := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have hnot := (mem_sdiff.mp h2).2
      rcases mem_union.mp h1 with hH | hB
      · exact hnot (mem_union_left _ (mem_inter.mp hH).2)
      · exact hnot (mem_union_right _ (mem_inter.mp hB).2)
    have hcov : (NH ∪ NB) ∪ Next = secondOutN D v := by
      ext w; simp only [NH, NB, Next, mem_union, mem_inter, mem_sdiff]
      by_cases hH : w ∈ H <;> by_cases hB : w ∈ B <;> tauto
    have hc := congrArg Finset.card hcov
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hc
    omega
  have hRB_card : RB.card = a - 1 := by
    have hsub : Sv ⊆ B := inter_subset_right
    rw [card_sdiff_of_subset hsub, hB_card]; omega
  -- Key properties of `H'` and `Sv`:
  have hH'_not_v : ∀ z ∈ H', ¬ D z v := fun z hz hzv => by
    rcases mem_union.mp hz with hA | hN
    · exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hA).1) hzv
    · obtain ⟨_, _, y, hvy, hyz⟩ := mem_secondOutN.mp (mem_inter.mp hN).1
      exact isQFree_no_tri hf hvy hyz hzv
  have hAv_closed : ∀ z ∈ Av, outN D z ∩ H ⊆ H' := fun z hz w hw => by
    by_cases hwA : w ∈ Av
    · exact mem_union_left _ hwA
    · refine mem_union_right _ (mem_inter.mpr ⟨mem_secondOutN.mpr ⟨?_, fun hvw => hwA (mem_inter.mpr ⟨mem_outN.mpr hvw, (mem_inter.mp hw).2⟩),
        z, mem_outN.mp (mem_inter.mp hz).1, mem_outN.mp (mem_inter.mp hw).1⟩, (mem_inter.mp hw).2⟩)
      rintro rfl
      exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hz).1) (mem_outN.mp (mem_inter.mp hw).1)
  have hSv_out_sub : ∀ w ∈ Sv, outN D w ⊆ Sv ∪ H' ∪ (NB ∪ Next) := fun w hw q hq => by
    have hv_w : D v w := mem_outN.mp (mem_inter.mp hw).1
    have hw_q : D w q := mem_outN.mp hq
    have hq_nev : q ≠ v := fun heq => isQFree_asymm (le_refl 2) hf2 hv_w (heq ▸ hw_q)
    by_cases hq_out : D v q
    · rcases mem_union.mp (hout_H_sub v hvH (mem_outN.mpr hq_out)) with hH | hB
      · exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨mem_outN.mpr hq_out, hH⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨mem_outN.mpr hq_out, hB⟩))
    · have hqN2 : q ∈ secondOutN D v := mem_secondOutN.mpr ⟨hq_nev, hq_out, w, hv_w, hw_q⟩
      by_cases hqH : q ∈ H
      · exact mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hqN2, hqH⟩)))
      · by_cases hqB : q ∈ B
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hqN2, hqB⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hqN2, fun hm => by
            rcases mem_union.mp hm with h1 | h2; exact hqH h1; exact hqB h2⟩))
  -- Helper: any single `w ∈ Sv` gives `nB + nE ≥ 6 - (outN D w ∩ Sv).card - (outN D w ∩ H').card`!
  have hpt_Sv : ∀ w ∈ Sv, 6 ≤ (outN D w ∩ Sv).card + (outN D w ∩ H').card + (nB + nE) := by
    intro w hw
    have hsub := hSv_out_sub w hw
    have h1 : outN D w ⊆ (outN D w ∩ Sv) ∪ (outN D w ∩ H') ∪ (NB ∪ Next) := fun q hq => by
      rcases mem_union.mp (hsub hq) with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hq, h1⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hq, h2⟩))
      · exact mem_union_right _ h3
    have hle := card_le_card h1
    rw [hreg w] at hle
    have hle2 := card_union_le ((outN D w ∩ Sv) ∪ (outN D w ∩ H')) (NB ∪ Next)
    have hle3 := card_union_le (outN D w ∩ Sv) (outN D w ∩ H')
    have hle4 := card_union_le NB Next
    omega
  -- Master edge counts `e(H')`, `e(Sv)`, `e(Sv → H')`, `e(H' → Sv)`:
  let eH' : ℕ := ∑ z ∈ H', (outN D z ∩ H').card
  let eSv : ℕ := ∑ w ∈ Sv, (outN D w ∩ Sv).card
  let eSvH' : ℕ := ∑ w ∈ Sv, (outN D w ∩ H').card
  let eH'Sv : ℕ := ∑ z ∈ H', (outN D z ∩ Sv).card
  -- **Inequality (eq:r6-e1):** `e(Sv → H') ≤ e(H') + (h - a) * (5 - h) - h` (in `ℕ`: `+ h ≤ ...`)
  have he_e1 : eSvH' + h ≤ eH' + (h - a) * (5 - h) := by
    -- Lower bound on `eH'Sv`:
    have hlow : 6 * h ≤ eH' + (h - a) * (5 - h) + h * (a - 1) + eH'Sv := by
      let Hrest : Finset V := H.erase v \ H'
      have hHrest_card : Hrest.card = 5 - h := by
        rw [card_sdiff_of_subset hH'_sub, card_erase_of_mem hvH, hH_card]
      have hpt_z : ∀ z ∈ H', 6 ≤ (outN D z ∩ H').card +
          (outN D z ∩ Hrest).card + (outN D z ∩ RB).card + (outN D z ∩ Sv).card := fun z hz => by
        have hzH : z ∈ H := (mem_erase.mp (hH'_sub hz)).2
        have hsub : outN D z ⊆ (outN D z ∩ H') ∪ (outN D z ∩ Hrest) ∪ (outN D z ∩ RB) ∪ (outN D z ∩ Sv) :=
          fun q hq => by
            rcases mem_union.mp (hout_H_sub z hzH hq) with hqH | hqB
            · have hq_nev : q ≠ v := fun heq => hH'_not_v z hz (heq ▸ mem_outN.mp hq)
              by_cases hqH' : q ∈ H'
              · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hq, hqH'⟩)))
              · exact mem_union_left _ (mem_union_left _ (mem_union_right _
                  (mem_inter.mpr ⟨hq, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hq_nev, hqH⟩, hqH'⟩⟩)))
            · by_cases hqSv : q ∈ Sv
              · exact mem_union_right _ (mem_inter.mpr ⟨hq, hqSv⟩)
              · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hq, mem_sdiff.mpr ⟨hqB, hqSv⟩⟩))
        have hle := card_le_card hsub; rw [hreg z] at hle
        have := card_union_le ((outN D z ∩ H') ∪ (outN D z ∩ Hrest) ∪ (outN D z ∩ RB)) (outN D z ∩ Sv)
        have := card_union_le ((outN D z ∩ H') ∪ (outN D z ∩ Hrest)) (outN D z ∩ RB)
        have := card_union_le (outN D z ∩ H') (outN D z ∩ Hrest)
        omega
      have hsum := sum_le_sum hpt_z
      simp only [sum_const, smul_eq_mul, sum_add_distrib] at hsum
      have hrest_le : (∑ z ∈ H', (outN D z ∩ Hrest).card) ≤ (h - a) * (5 - h) := by
        rw [show H' = Av ∪ NH from rfl, sum_union hAvNH_disj]
        have hA0 : (∑ z ∈ Av, (outN D z ∩ Hrest).card) = 0 := sum_eq_zero fun z hz => by
          refine Finset.card_eq_zero.mpr ?_
          ext q; simp only [mem_inter, Hrest, mem_sdiff, Finset.notMem_empty, iff_false, not_and]
          intro hqz hq1 hqnot
          exact hqnot (hAv_closed z hz (mem_inter.mpr ⟨hqz, (mem_erase.mp hq1).2⟩))
        rw [hA0, zero_add]
        have hNH_eq : NH.card = h - a := by omega
        calc (∑ z ∈ NH, (outN D z ∩ Hrest).card)
            ≤ ∑ _z ∈ NH, Hrest.card := sum_le_sum fun z _ => card_le_card inter_subset_right
          _ = NH.card * Hrest.card := by rw [sum_const, smul_eq_mul]
          _ = (h - a) * (5 - h) := by rw [hHrest_card, hNH_eq]
      have hRB_le : (∑ z ∈ H', (outN D z ∩ RB).card) ≤ h * (a - 1) := by
        calc (∑ z ∈ H', (outN D z ∩ RB).card)
            ≤ ∑ _z ∈ H', RB.card := sum_le_sum fun z _ => card_le_card inter_subset_right
          _ = h * (a - 1) := by rw [sum_const, smul_eq_mul, hRB_card]
      have h6h : h * 6 = 6 * h := Nat.mul_comm h 6
      omega
    -- Orientedness between `Sv` and `H'`: `eSvH' + eH'Sv ≤ s * h`.
    have horient : eSvH' + eH'Sv ≤ s * h := by
      have hA : eSvH' = ∑ w ∈ Sv, ∑ z ∈ H', if D w z then 1 else 0 := by
        refine sum_congr rfl fun w _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext z; simp [mem_inter, mem_outN, and_comm]
      have hB : eH'Sv = ∑ w ∈ Sv, ∑ z ∈ H', if D z w then 1 else 0 := by
        have h1 : eH'Sv = ∑ z ∈ H', ∑ w ∈ Sv, if D z w then 1 else 0 := by
          refine sum_congr rfl fun z _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext w; simp [mem_inter, mem_outN, and_comm]
        rw [h1, sum_comm]
      rw [hA, hB, ← sum_add_distrib]
      calc (∑ w ∈ Sv, ((∑ z ∈ H', if D w z then 1 else 0) + ∑ z ∈ H', if D z w then 1 else 0))
          = ∑ w ∈ Sv, ∑ z ∈ H', ((if D w z then 1 else 0) + (if D z w then 1 else 0)) :=
            sum_congr rfl fun _ _ => (sum_add_distrib).symm
        _ ≤ ∑ _w ∈ Sv, ∑ _z ∈ H', 1 := sum_le_sum fun w _ => sum_le_sum fun z _ => by
            by_cases h1 : D w z
            · have h2 : ¬ D z w := isQFree_asymm (le_refl 2) hf2 h1
              simp only [h1, h2, ↓reduceIte]; omega
            · simp only [h1, ↓reduceIte]; split_ifs <;> omega
        _ = s * h := by simp [sum_const, smul_eq_mul, s, h]
    have hmul : s * h + h * (a - 1) + h = 6 * h := by
      have : s + (a - 1) + 1 = 6 := by omega
      calc s * h + h * (a - 1) + h = (s + (a - 1) + 1) * h := by ring
        _ = 6 * h := by rw [this]
    omega
  -- **Inequality (eq:r6-club):** `6 * s ≤ eSv + eSvH' + s * (nB + nE)`
  have he_club0 : 6 * s ≤ eSv + eSvH' + s * (nB + nE) := by
    have hsum := sum_le_sum hpt_Sv
    simp only [sum_const, smul_eq_mul, sum_add_distrib] at hsum
    change s * 6 ≤ eSv + eSvH' + s * (nB + nE) at hsum
    have h6s : s * 6 = 6 * s := Nat.mul_comm s 6
    omega
  -- Combined `(eq:r6-club)`: `6 * s + h ≤ eSv + eH' + (h - a) * (5 - h) + s * (nB + nE)`
  have he_club : 6 * s + h ≤ eSv + eH' + (h - a) * (5 - h) + s * (nB + nE) := by omega
  -- Helper: when `h = 5`, `H' = H.erase v` has `δ⁺(H') ≥ 1`, so `eH' ≤ 8` and `threeFree_card_five_noSink_props` applies!
  have h5_nosink : h = 5 → ∀ z ∈ H', (outN D z ∩ H').Nonempty := by
    intro hh5 z hz
    have hH'eq : H' = H.erase v :=
      Finset.eq_of_subset_of_card_le hH'_sub (by rw [card_erase_of_mem hvH, hH_card]; exact hh5.ge)
    have hzH : z ∈ H := (mem_erase.mp (hH'_sub hz)).2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (hH_nosink z hzH)
    refine ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, ?_⟩⟩
    rw [hH'eq]
    exact mem_erase.mpr ⟨fun heq => hH'_not_v z hz (heq ▸ mem_outN.mp (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
  -- General upper bounds `2 * eSv ≤ s * (s - 1)` and `2 * eH' ≤ h * (h - 1)`:
  have heSv_ub : 2 * eSv ≤ s * (s - 1) := oriented_edges_le_choose_two hf2 Sv
  have heH'_ub : 2 * eH' ≤ h * (h - 1) := oriented_edges_le_choose_two hf2 H'
  -- Split into the five cases `a ∈ {1, 2, 3, 4, 5}`!
  have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases ha_cases with ha1 | ha2 | ha3 | ha4 | ha5
  · -- **Case `a = 1` (`s = 5`, `Sv = B`):**
    have hs5 : s = 5 := by omega
    have hSvB : Sv = B := Finset.eq_of_subset_of_card_le inter_subset_right (by rw [hB_card]; exact hs5.ge)
    have hh_ge2 : 2 ≤ h := by
      obtain ⟨x, hxAv⟩ := Finset.card_eq_one.mp ha1
      have hxA : x ∈ Av := hxAv ▸ mem_singleton_self x
      have hxH : x ∈ H := (mem_inter.mp hxA).2
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (hH_nosink x hxH)
      have hyH' : y ∈ H' := hAv_closed x hxA hy
      have hy_nex : y ≠ x := fun heq => by rw [heq] at hy; exact isQFree_irrefl (by omega) hf2 x (mem_outN.mp (mem_inter.mp hy).1)
      have hsub2 : {x, y} ⊆ H' := insert_subset (mem_union_left _ hxA) (singleton_subset_iff.mpr hyH')
      have := card_le_card hsub2; rw [card_pair hy_nex.symm] at this; exact this
    have hh_cases : h = 5 ∨ h = 4 ∨ h = 3 ∨ h = 2 := by omega
    rcases hh_cases with hh5 | hh4 | hh3 | hh2
    · have heH'8 := (threeFree_card_five_noSink_props hf hh5 (h5_nosink hh5)).1
      simp only [ha1, hs5, hh5] at he_club heSv_ub heH'_ub; omega
    · simp only [ha1, hs5, hh4] at he_club heSv_ub heH'_ub; omega
    · simp only [ha1, hs5, hh3] at he_club heSv_ub heH'_ub; omega
    · -- `h = 2`: `Av = {x}`, `NH = {x'}`, `outN D x ∩ H = {x'}`, so `x → B` complete!
      simp only [ha1, hs5, hh2] at he_e1 he_club heSv_ub heH'_ub
      obtain ⟨x, hxAv⟩ := Finset.card_eq_one.mp ha1
      have hxA : x ∈ Av := hxAv ▸ mem_singleton_self x
      have hxH : x ∈ H := (mem_inter.mp hxA).2
      have hNH1 : NH.card = 1 := by omega
      obtain ⟨x', hx'NH⟩ := Finset.card_eq_one.mp hNH1
      have hx'N : x' ∈ NH := hx'NH ▸ mem_singleton_self x'
      have hx'H : x' ∈ H := (mem_inter.mp hx'N).2
      have hH'eq : H' = {x, x'} := by rw [show H' = Av ∪ NH from rfl, hxAv, hx'NH]; ext z; simp
      have hx_ne : x ≠ x' := fun heq =>
        Finset.disjoint_left.mp hAvNH_disj hxA (heq ▸ hx'N)
      have hx_degH : (outN D x ∩ H).card = 1 := by
        have hsub : outN D x ∩ H ⊆ {x'} := fun z hz => by
          have hzH' := hAv_closed x hxA hz
          rw [hH'eq] at hzH'
          rcases mem_insert.mp hzH' with hzx | hz'
          · rw [hzx] at hz
            exact absurd (mem_outN.mp (mem_inter.mp hz).1) (isQFree_irrefl (by omega) hf2 x)
          · exact hz'
        have hle := card_le_card hsub; rw [card_singleton] at hle
        have hge := hH_nosink x hxH; omega
      have hx_allB : ∀ w ∈ B, D x w := by
        have hsubB : outN D x \ (outN D x ∩ H) ⊆ B := fun w hw => by
          rcases mem_union.mp (hout_H_sub x hxH (mem_sdiff.mp hw).1) with hH | hB
          · exact absurd (mem_inter.mpr ⟨(mem_sdiff.mp hw).1, hH⟩) (mem_sdiff.mp hw).2
          · exact hB
        have hsd := card_sdiff_add_card_inter (outN D x) H
        rw [hreg x, hx_degH] at hsd
        have heqB : outN D x \ (outN D x ∩ H) = B := by
          have hsd' : (outN D x \ (outN D x ∩ H)).card = 5 := by
            have h1 : outN D x \ (outN D x ∩ H) = outN D x \ H := by ext z; simp
            rw [h1]; omega
          exact Finset.eq_of_subset_of_card_le hsubB (by rw [hsd', hB_card])
        intro w hwB
        exact mem_outN.mp (mem_sdiff.mp (heqB.symm ▸ hwB)).1
      have hno_Bx : ∀ w ∈ B, ¬ D w x := fun w hwB => isQFree_asymm (le_refl 2) hf2 (hx_allB w hwB)
      by_cases hBsink : ∃ wStar ∈ B, outN D wStar ∩ B = ∅
      · obtain ⟨wStar, hwStarB, hwStar0⟩ := hBsink
        have hsubN2 : outN D wStar ⊆ secondOutN D v := fun q hq => by
          have hwq : D wStar q := mem_outN.mp hq
          have hvw : D v wStar := mem_outN.mp (mem_inter.mp (hSvB.symm ▸ hwStarB)).1
          refine mem_secondOutN.mpr ⟨fun heq => isQFree_asymm (le_refl 2) hf2 hvw (heq ▸ hwq), ?_, wStar, hvw, hwq⟩
          intro hvq
          rcases mem_union.mp (hout_H_sub v hvH (mem_outN.mpr hvq)) with hqH | hqB
          · have hqA : q ∈ Av := mem_inter.mpr ⟨mem_outN.mpr hvq, hqH⟩
            rw [hxAv, mem_singleton] at hqA; exact hno_Bx wStar hwStarB (hqA ▸ hwq)
          · have : q ∈ outN D wStar ∩ B := mem_inter.mpr ⟨hq, hqB⟩
            rw [hwStar0] at this; exact Finset.notMem_empty q this
        have := card_le_card hsubN2; rw [hreg wStar] at this; exact this
      · push Not at hBsink
        have hBge2 := (threeFree_card_five_noSink_props hf hB_card hBsink).2.1
        have hB1_ge3 : 3 ≤ (B.filter fun w => (outN D w ∩ B).card = 1).card := by
          have hcov : (B.filter fun w => (outN D w ∩ B).card = 1) ∪
              (B.filter fun w => 2 ≤ (outN D w ∩ B).card) = B := by
            ext w; simp only [mem_union, mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hw
              have hpos := Finset.card_pos.mpr (hBsink w hw)
              by_cases h1 : (outN D w ∩ B).card = 1
              · exact Or.inl ⟨hw, h1⟩
              · exact Or.inr ⟨hw, by omega⟩
          have hdj : Disjoint (B.filter fun w => (outN D w ∩ B).card = 1)
              (B.filter fun w => 2 ≤ (outN D w ∩ B).card) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hc := congrArg Finset.card hcov
          rw [card_union_of_disjoint hdj, hB_card] at hc; omega
        have heH'_le1 : eH' ≤ 1 := by omega
        have heSvH'_le2 : eSvH' ≤ 2 := by omega
        have hBx'_le2 : (B.filter fun w => D w x').card ≤ 2 := by
          have hcard_f : (B.filter fun w => D w x').card = ∑ w ∈ B, if D w x' then 1 else 0 := by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          have hle : (B.filter fun w => D w x').card ≤ eSvH' := by
            rw [hcard_f]
            have h1 : (∑ w ∈ B, if D w x' then 1 else 0) ≤ ∑ w ∈ B, (outN D w ∩ H').card :=
              sum_le_sum fun w _ => by
                split_ifs with hwx'
                · exact Finset.card_pos.mpr ⟨x', mem_inter.mpr ⟨mem_outN.mpr hwx', mem_union_right _ hx'N⟩⟩
                · exact Nat.zero_le _
            simpa [eSvH', hSvB] using h1
          omega
        have hex_w : ∃ w ∈ B, (outN D w ∩ B).card = 1 ∧ ¬ D w x' := by
          by_contra hall
          push Not at hall
          have hsub : (B.filter fun w => (outN D w ∩ B).card = 1) ⊆ (B.filter fun w => D w x') := fun w hw =>
            mem_filter.mpr ⟨(mem_filter.mp hw).1, hall w (mem_filter.mp hw).1 (mem_filter.mp hw).2⟩
          have := card_le_card hsub; omega
        obtain ⟨w, hwB, hw1, hnot_x'⟩ := hex_w
        have hwH'0 : (outN D w ∩ H').card = 0 := by
          refine Finset.card_eq_zero.mpr ?_
          ext z; simp only [mem_inter, mem_outN, hH'eq, mem_insert, mem_singleton, Finset.notMem_empty, iff_false, not_and]
          intro hwz hz
          rcases hz with rfl | rfl
          · exact hno_Bx w hwB hwz
          · exact hnot_x' hwz
        have hpt := hpt_Sv w (hSvB.symm ▸ hwB)
        rw [hSvB] at hpt
        omega
  · -- **Case `a = 2` (`s = 4`):**
    have hs4 : s = 4 := by omega
    have hh_ge3 : 3 ≤ h := by
      have hAv2 : Av.card = 2 := ha2
      obtain ⟨x, hxA, hxsink⟩ := threeFree_card_le_three_exists_sink hf (Finset.card_pos.mp (by rw [hAv2]; omega)) (by rw [hAv2]; omega)
      have hxH : x ∈ H := (mem_inter.mp hxA).2
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (hH_nosink x hxH)
      have hyH' : y ∈ H' := hAv_closed x hxA hy
      have hy_notA : y ∉ Av := fun hyA => by
        have : y ∈ outN D x ∩ Av := mem_inter.mpr ⟨(mem_inter.mp hy).1, hyA⟩
        rw [hxsink] at this; exact Finset.notMem_empty y this
      have hNH_pos : 1 ≤ NH.card := Finset.card_pos.mpr ⟨y, by
        rcases mem_union.mp hyH' with h1 | h2; exact absurd h1 hy_notA; exact h2⟩
      omega
    have hh_cases : h = 5 ∨ h = 4 ∨ h = 3 := by omega
    rcases hh_cases with hh5 | hh4 | hh3
    · have heH'8 := (threeFree_card_five_noSink_props hf hh5 (h5_nosink hh5)).1
      simp only [ha2, hs4, hh5] at he_club heSv_ub heH'_ub; omega
    · simp only [ha2, hs4, hh4] at he_club heSv_ub heH'_ub; omega
    · simp only [ha2, hs4, hh3] at he_e1 he_club heSv_ub heH'_ub
      by_cases hle8 : eSv + eH' ≤ 8
      · omega
      · have heSv6 : eSv = 6 := by omega
        have heH'3 : eH' = 3 := by omega
        obtain ⟨_, _, w3, w4, hSveq, _, _, _, _, _, h34, hd4, hd3, _, _⟩ :=
          threeFree_card_four_edges_six hf hs4 heSv6
        have hw3S : w3 ∈ Sv := hSveq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self w3 _))
        have hw4S : w4 ∈ Sv := hSveq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w4)))
        have hd34_le : (outN D w3 ∩ H').card + (outN D w4 ∩ H').card ≤ eSvH' := by
          have hsub : {w3, w4} ⊆ Sv := insert_subset hw3S (singleton_subset_iff.mpr hw4S)
          have hle := sum_le_sum_of_subset hsub (f := fun w => (outN D w ∩ H').card)
          rw [sum_pair h34] at hle; exact hle
        have hpt4 := hpt_Sv w4 hw4S
        have hpt3 := hpt_Sv w3 hw3S
        omega
  · -- **Case `a = 3` (`s = 3`):**
    have hs3 : s = 3 := by omega
    have hh_cases : h = 5 ∨ h = 4 ∨ h = 3 := by omega
    rcases hh_cases with hh5 | hh4 | hh3
    · have heH'8 := (threeFree_card_five_noSink_props hf hh5 (h5_nosink hh5)).1
      simp only [ha3, hs3, hh5] at he_club heSv_ub heH'_ub; omega
    · simp only [ha3, hs3, hh4] at he_e1 he_club heSv_ub heH'_ub
      by_cases hle8 : eSv + eH' ≤ 8
      · omega
      · have heSv3 : eSv = 3 := by omega
        have heH'6 : eH' = 6 := by omega
        obtain ⟨w1, w2, w3, hSveq, hw12, hw13, hw23, _, _, hw2w3, hdw3, hdw2, _⟩ :=
          threeFree_card_three_edges_three hf hs3 heSv3
        obtain ⟨z1, z2, z3, z4, hH'eq, hz12, hz13, hz14, hz23, hz24, hz34, hdz4, hdz3, hdz2, _⟩ :=
          threeFree_card_four_edges_six hf hh4 heH'6
        have hw1S : w1 ∈ Sv := hSveq.symm ▸ mem_insert_self w1 _
        have hw2S : w2 ∈ Sv := hSveq.symm ▸ mem_insert_of_mem (mem_insert_self w2 _)
        have hw3S : w3 ∈ Sv := hSveq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w3))
        have hsum_d : (outN D w1 ∩ H').card + (outN D w2 ∩ H').card + (outN D w3 ∩ H').card = eSvH' := by
          dsimp only [eSvH']
          rw [hSveq, sum_insert (by simp [hw12, hw13]), sum_insert (by simp [hw23]), sum_singleton]; omega
        have hpt3 := hpt_Sv w3 hw3S
        have hpt2 := hpt_Sv w2 hw2S
        by_cases hok : (outN D w3 ∩ H').card ≤ 1 ∨ (outN D w2 ∩ H').card = 0
        · rcases hok with h1 | h0 <;> omega
        · -- Forced: `d3 = 2, d2 = 1, d1 = 0` → `w2 → w3 → z2 → w2` 3-cycle contradiction!
          exfalso
          have hd3_eq : (outN D w3 ∩ H').card = 2 := by omega
          have hz1H' : z1 ∈ H' := hH'eq.symm ▸ mem_insert_self z1 _
          have hz2H' : z2 ∈ H' := hH'eq.symm ▸ mem_insert_of_mem (mem_insert_self z2 _)
          have hz3H' : z3 ∈ H' := hH'eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self z3 _))
          have hz4H' : z4 ∈ H' := hH'eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z4)))
          have hz4_notA : z4 ∉ Av := fun hz4A => by
            have hsubB : outN D z4 ⊆ B := fun q hq => by
              rcases mem_union.mp (hout_H_sub z4 (mem_inter.mp hz4A).2 hq) with hqH | hqB
              · have hqH' := hAv_closed z4 hz4A (mem_inter.mpr ⟨hq, hqH⟩)
                have hpos : 0 < (outN D z4 ∩ H').card := Finset.card_pos.mpr ⟨q, mem_inter.mpr ⟨hq, hqH'⟩⟩
                omega
              · exact hqB
            have := card_le_card hsubB; rw [hreg z4, hB_card] at this; omega
          have hz4N : z4 ∈ NH := by
            rcases mem_union.mp hz4H' with hA | hN; exact absurd hA hz4_notA; exact hN
          have hNHeq : NH = {z4} :=
            (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hz4N) (by rw [card_singleton]; omega)).symm
          have hz2A : z2 ∈ Av := by
            rcases mem_union.mp hz2H' with hA | hN
            · exact hA
            · rw [hNHeq, mem_singleton] at hN; exact absurd hN hz24
          have hz3A : z3 ∈ Av := by
            rcases mem_union.mp hz3H' with hA | hN
            · exact hA
            · rw [hNHeq, mem_singleton] at hN; exact absurd hN hz34
          -- Both `z3` and `z4` send all 5 arcs to `B`, so `w3` cannot point to `z3` or `z4`!
          have hz3_allB : ∀ w ∈ B, D z3 w := by
            have hsub : outN D z3 \ (outN D z3 ∩ H') ⊆ B := fun q hq => by
              rcases mem_union.mp (hout_H_sub z3 (mem_inter.mp hz3A).2 (mem_sdiff.mp hq).1) with hqH | hqB
              · exact absurd (mem_inter.mpr ⟨(mem_sdiff.mp hq).1, hAv_closed z3 hz3A (mem_inter.mpr ⟨(mem_sdiff.mp hq).1, hqH⟩)⟩)
                  (mem_sdiff.mp hq).2
              · exact hqB
            have hsd := card_sdiff_add_card_inter (outN D z3) H'
            rw [hreg z3, hdz3] at hsd
            have heqB : outN D z3 \ (outN D z3 ∩ H') = B := by
              have h1 : outN D z3 \ (outN D z3 ∩ H') = outN D z3 \ H' := by ext q; simp
              exact Finset.eq_of_subset_of_card_le hsub (by rw [h1, hB_card]; omega)
            intro w hwB; exact mem_outN.mp (mem_sdiff.mp (heqB.symm ▸ hwB)).1
          have hz4_allB : ∀ w ∈ B, D z4 w := by
            have hz4H : z4 ∈ H := (mem_inter.mp hz4N).2
            let Hrest := H.erase v \ H'
            have hHr1 : Hrest.card = 1 := by
              rw [card_sdiff_of_subset hH'_sub, card_erase_of_mem hvH, hH_card]
              have hH'4 : H'.card = 4 := hh4; omega
            have hsub : outN D z4 ⊆ Hrest ∪ B := fun q hq => by
              rcases mem_union.mp (hout_H_sub z4 hz4H hq) with hqH | hqB
              · have hq_nev : q ≠ v := fun heq => hH'_not_v z4 hz4H' (heq ▸ mem_outN.mp hq)
                have hq_notH' : q ∉ H' := fun hqH' => by
                  have hpos : 0 < (outN D z4 ∩ H').card := Finset.card_pos.mpr ⟨q, mem_inter.mpr ⟨hq, hqH'⟩⟩
                  omega
                exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hq_nev, hqH⟩, hq_notH'⟩)
              · exact mem_union_right _ hqB
            have hsubB : outN D z4 \ Hrest ⊆ B := fun q hq => by
              rcases mem_union.mp (hsub (mem_sdiff.mp hq).1) with h1 | h2
              · exact absurd h1 (mem_sdiff.mp hq).2
              · exact h2
            have hsd := card_sdiff_add_card_inter (outN D z4) Hrest
            have hinter_le := (card_le_card (inter_subset_right : outN D z4 ∩ Hrest ⊆ Hrest)).trans hHr1.le
            rw [hreg z4] at hsd
            have heqB : outN D z4 \ Hrest = B :=
              Finset.eq_of_subset_of_card_le hsubB (by rw [hB_card]; omega)
            intro w hwB; exact mem_outN.mp (mem_sdiff.mp (heqB.symm ▸ hwB)).1
          have hw3_B : w3 ∈ B := (mem_inter.mp hw3S).2
          have hw2_B : w2 ∈ B := (mem_inter.mp hw2S).2
          have hw3_not3 : ¬ D w3 z3 := isQFree_asymm (le_refl 2) hf2 (hz3_allB w3 hw3_B)
          have hw3_not4 : ¬ D w3 z4 := isQFree_asymm (le_refl 2) hf2 (hz4_allB w3 hw3_B)
          have hw3_sub : outN D w3 ∩ H' ⊆ {z1, z2} := fun q hq => by
            have hqH' := (mem_inter.mp hq).2; rw [hH'eq] at hqH'
            simp only [mem_insert, mem_singleton] at hqH' ⊢
            rcases hqH' with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd (mem_outN.mp (mem_inter.mp hq).1) hw3_not3
            · exact absurd (mem_outN.mp (mem_inter.mp hq).1) hw3_not4
          have hw3_eq : outN D w3 ∩ H' = {z1, z2} :=
            Finset.eq_of_subset_of_card_le hw3_sub (by rw [hd3_eq, card_pair hz12])
          have hw3_z2 : D w3 z2 := mem_outN.mp (mem_inter.mp (hw3_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z2))).1
          -- Now `z2 ∈ Av` has `outN D z2 ∩ H' = 2` and `¬ D z2 w3`, so `z2 → B.erase w3` is complete!
          have hz2_subB : outN D z2 \ H' ⊆ B.erase w3 := fun q hq => by
            rcases mem_union.mp (hout_H_sub z2 (mem_inter.mp hz2A).2 (mem_sdiff.mp hq).1) with hqH | hqB
            · exact absurd (hAv_closed z2 hz2A (mem_inter.mpr ⟨(mem_sdiff.mp hq).1, hqH⟩)) (mem_sdiff.mp hq).2
            · exact mem_erase.mpr ⟨fun heq => isQFree_asymm (le_refl 2) hf2 hw3_z2 (heq ▸ mem_outN.mp (mem_sdiff.mp hq).1), hqB⟩
          have hsd2 := card_sdiff_add_card_inter (outN D z2) H'
          rw [hreg z2, hdz2] at hsd2
          have hz2_eq : outN D z2 \ H' = B.erase w3 :=
            Finset.eq_of_subset_of_card_le hz2_subB (by rw [card_erase_of_mem hw3_B, hB_card]; omega)
          have hz2_w2 : D z2 w2 :=
            mem_outN.mp (mem_sdiff.mp (hz2_eq.symm ▸ mem_erase.mpr ⟨hw23, hw2_B⟩)).1
          exact isQFree_no_tri hf hw2w3 hw3_z2 hz2_w2
    · -- `h = 3`:
      simp only [ha3, hs3, hh3] at he_e1 he_club heSv_ub heH'_ub
      by_cases hle5 : eSv + eH' ≤ 5
      · omega
      · have heSv3 : eSv = 3 := by omega
        have heH'3 : eH' = 3 := by omega
        have heSvH'0 : eSvH' = 0 := by omega
        obtain ⟨_, _, w3, hSveq, _, _, _, _, _, _, hdw3, _, _⟩ :=
          threeFree_card_three_edges_three hf hs3 heSv3
        have hw3S : w3 ∈ Sv := hSveq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w3))
        have hdH'0 : (outN D w3 ∩ H').card = 0 := by
          have hle : (outN D w3 ∩ H').card ≤ eSvH' :=
            Finset.single_le_sum (f := fun w => (outN D w ∩ H').card) (fun _ _ => Nat.zero_le _) hw3S
          omega
        have hpt3 := hpt_Sv w3 hw3S
        omega
  · -- **Case `a = 4` (`s = 2`):**
    have hs2 : s = 2 := by omega
    have hh_cases : h = 4 ∨ h = 5 := by omega
    rcases hh_cases with hh4 | hh5
    · -- `h = 4` (`H' = Av`): every `x ∈ Av` has `≥ 1` out-arc in `Av`, so `eH' = 4`, `eSvH' = 0`!
      simp only [ha4, hs2, hh4] at he_e1 he_club heSv_ub heH'_ub
      have hAv_eq : H' = Av := (Finset.eq_of_subset_of_card_le subset_union_left (show H'.card ≤ Av.card by dsimp only [a, h] at ha4 hh4; omega)).symm
      have hAv_ns : ∀ x ∈ H', (outN D x ∩ H').Nonempty := fun x hx => by
        have hxA : x ∈ Av := hAv_eq ▸ hx
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (hH_nosink x (mem_inter.mp hxA).2)
        exact ⟨y, mem_inter.mpr ⟨(mem_inter.mp hy).1, hAv_closed x hxA hy⟩⟩
      have heH'4 : eH' = 4 := threeFree_card_four_noSink_edges hf hh4 hAv_ns
      have heSvH'0 : eSvH' = 0 := by omega
      have hSv2 : Sv.card = 2 := hs2
      obtain ⟨wStar, hwStarS, hwStar0⟩ := threeFree_card_le_three_exists_sink hf (Finset.card_pos.mp (by rw [hSv2]; omega)) (by rw [hSv2]; omega)
      have hdH'0 : (outN D wStar ∩ H').card = 0 := by
        have hle : (outN D wStar ∩ H').card ≤ eSvH' :=
          Finset.single_le_sum (f := fun w => (outN D w ∩ H').card) (fun _ _ => Nat.zero_le _) hwStarS
        omega
      have hpt := hpt_Sv wStar hwStarS
      rw [hwStar0, card_empty] at hpt
      omega
    · -- `h = 5`: `eSvH' ≤ 2` whether `eH' ≤ 7` or `eH' = 8`!
      simp only [ha4, hs2, hh5] at he_e1 he_club he_club0 heSv_ub heH'_ub
      have hprops := threeFree_card_five_noSink_props hf hh5 (h5_nosink hh5)
      have heSvH'_le2 : eSvH' ≤ 2 := by
        by_cases h7 : eH' ≤ 7
        · omega
        · have heH'8 : eH' = 8 := by omega
          obtain ⟨y, hyH', hy_rest1⟩ := hprops.2.2 heH'8
          have hno_rest : ∀ x ∈ H', x ≠ y → ∀ w ∈ Sv, ¬ D w x := fun x hxH' hxy w hwS => by
            have hxH : x ∈ H := (mem_erase.mp (hH'_sub hxH')).2
            have hH'eq : H' = H.erase v :=
              Finset.eq_of_subset_of_card_le hH'_sub (by rw [card_erase_of_mem hvH, hH_card]; exact hh5.ge)
            have hx_degH : (outN D x ∩ H).card = 1 := by
              have hset : outN D x ∩ H = outN D x ∩ H' := by
                rw [hH'eq]; ext q; simp only [mem_inter, mem_outN, mem_erase]
                constructor
                · rintro ⟨hxq, hqH⟩; exact ⟨hxq, fun heq => hH'_not_v x hxH' (heq ▸ hxq), hqH⟩
                · rintro ⟨hxq, _, hqH⟩; exact ⟨hxq, hqH⟩
              rw [hset]; exact hy_rest1 x hxH' hxy
            have hsubB : outN D x \ H ⊆ B := fun q hq => by
              rcases mem_union.mp (hout_H_sub x hxH (mem_sdiff.mp hq).1) with hH | hB
              · exact absurd hH (mem_sdiff.mp hq).2
              · exact hB
            have hsd := card_sdiff_add_card_inter (outN D x) H
            rw [hreg x, hx_degH] at hsd
            have heqB : outN D x \ H = B :=
              Finset.eq_of_subset_of_card_le hsubB (by rw [hB_card]; omega)
            have hxw : D x w := mem_outN.mp (mem_sdiff.mp (heqB.symm ▸ (mem_inter.mp hwS).2)).1
            exact isQFree_asymm (le_refl 2) hf2 hxw
          have hpt_le1 : ∀ w ∈ Sv, (outN D w ∩ H').card ≤ 1 := fun w hwS => by
            have hsub : outN D w ∩ H' ⊆ {y} := fun x hx => by
              by_contra hne
              exact hno_rest x (mem_inter.mp hx).2 (mt mem_singleton.mpr hne) w hwS (mem_outN.mp (mem_inter.mp hx).1)
            exact (card_le_card hsub).trans (by simp)
          calc eSvH' ≤ ∑ _w ∈ Sv, 1 := sum_le_sum hpt_le1
            _ = 2 := by rw [sum_const, smul_eq_mul, mul_one]; exact hs2
      omega
  · -- **Case `a = 5` (`s = 1`, `h = 5`, `Sv = {w0}`, `H' = Av = H.erase v`):**
    have hs1 : s = 1 := by omega
    have hh5 : h = 5 := by omega
    obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp hs1
    have hw0S : w0 ∈ Sv := hw0_eq ▸ mem_singleton_self w0
    have hw0B : w0 ∈ B := (mem_inter.mp hw0S).2
    have hAv_eq : H' = Av := (Finset.eq_of_subset_of_card_le subset_union_left (show H'.card ≤ Av.card by dsimp only [a, h] at ha5 hh5; omega)).symm
    by_cases h0 : (outN D w0 ∩ H').card = 0
    · have hw0_Sv0 : (outN D w0 ∩ Sv).card = 0 := by
        refine Finset.card_eq_zero.mpr ?_
        ext z; simp only [mem_inter, mem_outN, hw0_eq, mem_singleton, Finset.notMem_empty, iff_false, not_and]
        intro hwz hzw0; rw [hzw0] at hwz; exact isQFree_irrefl (by omega) hf2 w0 hwz
      have hpt := hpt_Sv w0 hw0S
      omega
    · exfalso
      obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (outN D w0 ∩ H').card)
      have hw0_x1 : D w0 x1 := mem_outN.mp (mem_inter.mp hx1).1
      have hx1H' : x1 ∈ H' := (mem_inter.mp hx1).2
      have hdeg_ge2 : ∀ x ∈ H', ¬ D x w0 → 2 ≤ (outN D x ∩ H').card := fun x hxH' hnot => by
        have hxA : x ∈ Av := hAv_eq ▸ hxH'
        have hxH : x ∈ H := (mem_inter.mp hxA).2
        have hsub : outN D x \ H' ⊆ B.erase w0 := fun q hq => by
          rcases mem_union.mp (hout_H_sub x hxH (mem_sdiff.mp hq).1) with hqH | hqB
          · exact absurd (hAv_closed x hxA (mem_inter.mpr ⟨(mem_sdiff.mp hq).1, hqH⟩)) (mem_sdiff.mp hq).2
          · exact mem_erase.mpr ⟨fun heq => hnot (heq ▸ mem_outN.mp (mem_sdiff.mp hq).1), hqB⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem hw0B, hB_card] at hle
        have hsd := card_sdiff_add_card_inter (outN D x) H'
        rw [hreg x] at hsd; omega
      have hx1_ge2 : 2 ≤ (outN D x1 ∩ H').card :=
        hdeg_ge2 x1 hx1H' (isQFree_asymm (le_refl 2) hf2 hw0_x1)
      obtain ⟨x2, hx2, x3, hx3, hx23⟩ := Finset.one_lt_card.mp (by omega : 1 < (outN D x1 ∩ H').card)
      have hx1_x2 : D x1 x2 := mem_outN.mp (mem_inter.mp hx2).1
      have hx1_x3 : D x1 x3 := mem_outN.mp (mem_inter.mp hx3).1
      have hx2H' : x2 ∈ H' := (mem_inter.mp hx2).2
      have hx3H' : x3 ∈ H' := (mem_inter.mp hx3).2
      have hx2_ge2 : 2 ≤ (outN D x2 ∩ H').card := hdeg_ge2 x2 hx2H' (isQFree_no_tri hf hw0_x1 hx1_x2)
      have hx3_ge2 : 2 ≤ (outN D x3 ∩ H').card := hdeg_ge2 x3 hx3H' (isQFree_no_tri hf hw0_x1 hx1_x3)
      have hx12 : x1 ≠ x2 := fun heq => isQFree_irrefl (by omega) hf2 x1 (heq ▸ hx1_x2)
      have hx13 : x1 ≠ x3 := fun heq => isQFree_irrefl (by omega) hf2 x1 (heq ▸ hx1_x3)
      have hsub3 : {x1, x2, x3} ⊆ H'.filter (fun x => 2 ≤ (outN D x ∩ H').card) :=
        insert_subset (mem_filter.mpr ⟨hx1H', hx1_ge2⟩)
          (insert_subset (mem_filter.mpr ⟨hx2H', hx2_ge2⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hx3H', hx3_ge2⟩)))
      have hle3 := card_le_card hsub3
      rw [card_insert_of_notMem (by simp [hx12, hx13]), card_pair hx23] at hle3
      have hge2_le2 := (threeFree_card_five_noSink_props hf hh5 (h5_nosink hh5)).2.1
      omega

/-- **Unconditional Closure of Thomassé Conjecture 6.35 for ALL Non-Regular Girth `≥ r - 1` (`r ≥ 5`)
(Including ALL `5`-Out-Regular `3`-Free Digraphs!) via the 2-Valued Tight-Ring Potential
(`thm:wmf-master`(ii)(b) + `thm:nonreg-girth-r-minus-1`):**
`(1 / (r - 1)) * ∑ v, max 0 (d⁻(v) - r) + ∑ v, (|N₂⁺(v)| - r) ≥ 0`! -/
theorem thomasse635_of_nonreg_girth_ge_sub_one {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    (hr : 5 ≤ r) (hf : IsQFree D (r - 2)) (hreg : IsOutRegular D r) :
    (0 : ℝ) ≤ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) *
        (∑ v, max (0 : ℝ) (((inN D v).card : ℝ) - (r : ℝ))) +
      ∑ v, (((secondOutN D v).card : ℝ) - (r : ℝ)) := by
  classical
  have hmin : ∀ u : V, r - 1 ≤ (secondOutN D u).card :=
    fun u => girth_r_minus_1_min_secondOutN (by omega) hf hreg u
  let Vbad : Finset V := univ.filter fun u => (secondOutN D u).card = r - 1
  let Tplus : Finset V := univ.filter fun v => r + 1 ≤ (secondOutN D v).card
  let K : Finset V := univ.filter fun v => InTightRing D r v
  have hC_ex : ∀ u : V, ∃ C : Finset V,
      u ∈ Vbad → C ⊆ outN D u ∧ r - 1 ≤ C.card ∧
        (∀ x ∈ C, r ≤ (secondOutN D x).card) ∧
        (∀ x ∈ C, (outN D x ∩ C).Nonempty) ∧
        (∀ x ∈ C, (secondOutN D x).card = r → ∀ w ∈ outN D x, w ∈ C ∨ InTightRing D r w) := by
    intro u
    by_cases hu : u ∈ Vbad
    · obtain ⟨C, h1, h2, h3, h4, h5⟩ := girth_r_minus_1_nonreg_vbad_cycle hr hf hreg (mem_filter.mp hu).2
      exact ⟨C, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨∅, fun h => absurd h hu⟩
  choose C hC using hC_ex
  let W : Finset V := K ∪ Vbad.biUnion C
  have hW_ge_r : ∀ v ∈ W, r ≤ (secondOutN D v).card := by
    intro v hvW
    rcases mem_union.mp hvW with hvK | hvU
    · exact (girth_r_minus_1_tightRing_self_closure hr hf hreg (mem_filter.mp hvK).2).1
    · obtain ⟨u, huB, hvC⟩ := mem_biUnion.mp hvU
      exact (hC u huB).2.2.1 v hvC
  have hW_disj_bad : ∀ v ∈ W, v ∉ Vbad := fun v hvW hvB => by
    have h1 := hW_ge_r v hvW; have h2 := (mem_filter.mp hvB).2; omega
  have hC_sub_W : ∀ u ∈ Vbad, C u ⊆ W := fun u huB x hx =>
    mem_union_right _ (mem_biUnion.mpr ⟨u, huB, hx⟩)
  have hW_closed_zero : ∀ v ∈ W, v ∉ Tplus → outN D v ⊆ W := by
    intro v hvW hvNT w hwO
    have hvEq : (secondOutN D v).card = r := by
      have h1 := hW_ge_r v hvW
      have h2 : ¬ (r + 1 ≤ (secondOutN D v).card) := fun h => hvNT (mem_filter.mpr ⟨mem_univ v, h⟩)
      omega
    rcases mem_union.mp hvW with hvK | hvU
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ w,
        (girth_r_minus_1_tightRing_self_closure hr hf hreg (mem_filter.mp hvK).2).2.2 hvEq w hwO⟩)
    · obtain ⟨u, huB, hvC⟩ := mem_biUnion.mp hvU
      rcases (hC u huB).2.2.2.2 v hvC hvEq w hwO with hwC | hwK
      · exact hC_sub_W u huB hwC
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ w, hwK⟩)
  have hW_succ : ∀ v ∈ W, ∃ s ∈ outN D v, s ∈ W := by
    intro v hvW
    rcases mem_union.mp hvW with hvK | hvU
    · obtain ⟨s, hsO, hsK⟩ := (girth_r_minus_1_tightRing_self_closure hr hf hreg (mem_filter.mp hvK).2).2.1
      exact ⟨s, hsO, mem_union_left _ (mem_filter.mpr ⟨mem_univ s, hsK⟩)⟩
    · obtain ⟨u, huB, hvC⟩ := mem_biUnion.mp hvU
      obtain ⟨s, hs⟩ := (hC u huB).2.2.2.1 v hvC
      exact ⟨s, (mem_inter.mp hs).1, hC_sub_W u huB (mem_inter.mp hs).2⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hrm1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  let M : ℝ := (r : ℝ) / ((r - 1 : ℕ) : ℝ)
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  let p : V → ℝ := fun v => if v ∈ W then M else 0
  have hp_lo : ∀ v, 0 ≤ p v := fun v => by dsimp only [p]; split_ifs <;> linarith
  have hp_hi : ∀ v, p v ≤ M := fun v => by dsimp only [p]; split_ifs <;> linarith
  have hp_ineq : ∀ v, p v - (∑ w ∈ outN D v, p w) / (r : ℝ) ≤
      ((secondOutN D v).card : ℝ) - (r : ℝ) := by
    intro v
    by_cases hvB : v ∈ Vbad
    · have hvNW : v ∉ W := fun hW => hW_disj_bad v hW hvB
      have hpv : p v = 0 := by dsimp only [p]; simp only [hvNW, ↓reduceIte]
      have hCsub : C v ⊆ outN D v := (hC v hvB).1
      have hsum_ge : (r : ℝ) ≤ ∑ w ∈ outN D v, p w := by
        calc (r : ℝ) = ((r - 1 : ℕ) : ℝ) * M := by dsimp only [M]; field_simp [hrm1_pos.ne']
          _ ≤ ((C v).card : ℝ) * M :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (hC v hvB).2.1) hM_nn
          _ = ∑ w ∈ C v, p w := by
              rw [← nsmul_eq_mul, ← sum_const]
              exact sum_congr rfl fun w hw => by dsimp only [p]; simp only [hC_sub_W v hvB hw, ↓reduceIte]
          _ ≤ ∑ w ∈ outN D v, p w := sum_le_sum_of_subset_of_nonneg hCsub fun w _ _ => hp_lo w
      have hdiv_ge : (1 : ℝ) ≤ (∑ w ∈ outN D v, p w) / (r : ℝ) := (le_div_iff₀ hr_pos).mpr (by linarith)
      have hcard_eq : ((secondOutN D v).card : ℝ) = (r : ℝ) - 1 := by
        have h1 : (secondOutN D v).card = r - 1 := (mem_filter.mp hvB).2
        rw [h1]; rw [Nat.cast_sub (by omega)]; norm_num
      linarith
    · by_cases hvW : v ∈ W
      · have hpv : p v = M := by dsimp only [p]; simp only [hvW, ↓reduceIte]
        by_cases hvTp : v ∈ Tplus
        · obtain ⟨s, hsO, hsW⟩ := hW_succ v hvW
          have hsum_ge : M ≤ ∑ w ∈ outN D v, p w := by
            have h1 := single_le_sum (f := p) (fun w _ => hp_lo w) hsO
            dsimp only [p] at h1; simp only [hsW, ↓reduceIte] at h1; exact h1
          have hdiv_ge : M / (r : ℝ) ≤ (∑ w ∈ outN D v, p w) / (r : ℝ) :=
            div_le_div_of_nonneg_right hsum_ge hr_pos.le
          have hM_sub : M - M / (r : ℝ) = 1 := by
            dsimp only [M]
            have hrm1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
            rw [hrm1_cast]
            have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith [hrm1_pos, hrm1_cast]
            field_simp [hr_pos.ne', hr1_ne]
          have hge_tp : (r : ℝ) + 1 ≤ ((secondOutN D v).card : ℝ) := by
            exact_mod_cast (mem_filter.mp hvTp).2
          linarith
        · have hallW : outN D v ⊆ W := hW_closed_zero v hvW hvTp
          have hsum_eq : (∑ w ∈ outN D v, p w) = (r : ℝ) * M := by
            have h1 : ∀ w ∈ outN D v, p w = M := fun w hw => by dsimp only [p]; simp only [hallW hw, ↓reduceIte]
            rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, hreg v]
          have hdiv_eq : (∑ w ∈ outN D v, p w) / (r : ℝ) = M := by
            rw [hsum_eq, mul_div_cancel_left₀ M hr_pos.ne']
          have hge_r : (r : ℝ) ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast hW_ge_r v hvW
          linarith
      · have hpv : p v = 0 := by dsimp only [p]; simp only [hvW, ↓reduceIte]
        have hsum_nn : 0 ≤ (∑ w ∈ outN D v, p w) / (r : ℝ) :=
          div_nonneg (sum_nonneg fun w _ => hp_lo w) hr_pos.le
        have hge_r : (r : ℝ) ≤ ((secondOutN D v).card : ℝ) := by
          have h1 := hmin v
          have hne : (secondOutN D v).card ≠ r - 1 := fun h => hvB (mem_filter.mpr ⟨mem_univ v, h⟩)
          exact_mod_cast (by omega : r ≤ (secondOutN D v).card)
        linarith
  have hth := thomasse635_of_bounded_potential (by omega : 0 < r) p hp_lo hp_hi hp_ineq
  have hcoef : M / (r : ℝ) = (1 : ℝ) / ((r - 1 : ℕ) : ℝ) := by
    dsimp only [M]; field_simp [hr_pos.ne', hrm1_pos.ne']
  rwa [hcoef] at hth

end WMFMasterAndR6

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

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.stationary_bwd_cap_identity_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stationary_bwd_cap_identity_sharp

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.bipartite_flow_of_hall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bipartite_flow_of_hall

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.resBwdTri_column_weighted_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resBwdTri_column_weighted_bound

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.resBwdTri_column_reg_deficit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resBwdTri_column_reg_deficit

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.resBwdTri_of_regular_acyclic_inN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resBwdTri_of_regular_acyclic_inN

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.literal_CH3_of_mfTC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_CH3_of_mfTC

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.mf1_of_eulerian_noTransitiveTriangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mf1_of_eulerian_noTransitiveTriangle

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.pointwise_subset_secondOutN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pointwise_subset_secondOutN

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.mf1_of_acyclic_outN_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mf1_of_acyclic_outN_subset

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.literal_CH3_of_bwdTriOnly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_bwdTriOnly

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.bwdTriOnly_of_resBwdTri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bwdTriOnly_of_resBwdTri

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.targetC_of_acyclic_outN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms targetC_of_acyclic_outN

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.literal_CH3_of_r_le_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_r_le_three

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.eulerian_cauchySchwarz_master' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerian_cauchySchwarz_master

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.mf2_of_eulerian_quarter_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mf2_of_eulerian_quarter_density

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.bwdTriOnly_of_hallBwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bwdTriOnly_of_hallBwd

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.eulerian_cauchySchwarz_master_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerian_cauchySchwarz_master_weighted

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.mf2_of_eulerian_third_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mf2_of_eulerian_third_density

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.mf2_of_eulerian_half_indeg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mf2_of_eulerian_half_indeg

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.eulerianQ_of_regular_girth_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerianQ_of_regular_girth_ge

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.hallBwd_regular_master_col' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hallBwd_regular_master_col

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.bwdTriOnly_of_regular_girth_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bwdTriOnly_of_regular_girth_ge

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.targetC_of_eulerianQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms targetC_of_eulerianQ

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.literal_CH3_of_r_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_CH3_of_r_le_four

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.girth_r_minus_1_min_secondOutN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms girth_r_minus_1_min_secondOutN

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.mf1_of_regular_girth_ge_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mf1_of_regular_girth_ge_sub_one

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.eulerianTargetA_of_regular_girth_ge_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerianTargetA_of_regular_girth_ge_sub_one

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.weighted_mf_of_nonreg_girth_ge_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weighted_mf_of_nonreg_girth_ge_sub_one

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.wmf1_of_nonreg_girth_ge_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wmf1_of_nonreg_girth_ge_sub_one

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.targetB_of_nonreg_girth_ge_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms targetB_of_nonreg_girth_ge_sub_one

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.targetC_of_nonreg_girth_ge_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms targetC_of_nonreg_girth_ge_sub_one

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.literal_CH3_of_r_le_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_CH3_of_r_le_five

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.bwdTriOnly_of_regular_girth_ge_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bwdTriOnly_of_regular_girth_ge_sub_one

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.wmf_of_bounded_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wmf_of_bounded_potential

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.targetB_of_bounded_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms targetB_of_bounded_potential

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.wmf1_of_bounded_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wmf1_of_bounded_potential

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.targetC_of_bounded_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms targetC_of_bounded_potential

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.thomasse635_of_bounded_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thomasse635_of_bounded_potential

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.literal_CH3_of_bounded_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_bounded_potential

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.wmf1_of_acyclic_outN_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wmf1_of_acyclic_outN_subset

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.wmf1_minimal_subset_peeling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wmf1_minimal_subset_peeling

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.r6_exists_deg_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms r6_exists_deg_le_one

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.r6_min_secondOutN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms r6_min_secondOutN

/-- info: 'LeanCH.DirectCapstone.ResidualFlow.r6_vbad_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms r6_vbad_independent

/--
info: 'LeanCH.DirectCapstone.ResidualFlow.thomasse635_of_nonreg_girth_ge_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thomasse635_of_nonreg_girth_ge_sub_one

end LeanCH.DirectCapstone.ResidualFlow
