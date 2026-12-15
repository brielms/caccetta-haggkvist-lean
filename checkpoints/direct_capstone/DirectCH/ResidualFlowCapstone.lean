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

end LeanCH.DirectCapstone.ResidualFlow
