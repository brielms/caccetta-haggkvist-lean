import checkpoints.direct_capstone.DirectCH.AllQFoldSeymour
import Mathlib.Combinatorics.Hall.Basic

/-! # `MultiResidualBCCT` — All-`k` Multi-Residual BCCT & Unconditional `(2k - 2)`-Free `k`-Fold Seymour

This module generalizes Bourneuf–Charbit–Coulomb–Thomassé's downward-induction proof of
Seymour's Second Neighborhood Conjecture (`k = 2`) to **every `k ≥ 2`**, closing
`PsiQNoStrictDrop (2 * k - 2) k` and full weighted `KFoldSeymour k` on every `(2k - 2)`-free
digraph unconditionally:

1. **All-`k` Multi-Residual BCCT Inequality (`multiResidual_bcct`):**
   For any loopless digraph `D` on finite `V`, any `k ≥ 2`, and any saturated reflexive oriented
   extension `H ⊇ D^{≤ k - 1}`, define the `k - 1` residuals
   `R^{(i)}_v := { y | ∀ w, v ∈ closedReachLe D i {w} → H w y }` (`1 ≤ i ≤ k - 1`) and
   `Φ_{Ψ_k}(H) := ∑ v, Ψ_k(H_v)`. Then
   `∑_{i=1}^{k-1} Φ_{Ψ_k}(R^{(i)}) ≤ (k - 1) * Φ_{Ψ_k}(H)`.
   - **Tournament base case (`tournament_pair_bound`):** For every `1 ≤ i, j ≤ k - 1`,
     `∑ v, (b_j(R^{(i)}_v) + b_i(R^{(j)}_v)) ≤ ∑ v, (b_j(H_v) + b_i(H_v))` via a single
     explicit injection on `Sum`.
   - **Downward induction on non-adjacent pairs:** Saturation of `Ψ_k(H_z ∪ S) ≥ Ψ_k(H_z)` gives
     `∑_{i=1}^{k-1} |S^{≤i} \ H_z^{≤i}| ≥ (k - 1) |S|`, so Hall's marriage theorem matches each
     `u ∈ U` to `k - 1` distinct slots `(i, x) ∈ Fin (k - 1) × V` with `x ∈ u^{≤i} \ H_z^{≤i}`,
     and `psiQ_submodular` transfers `Ψ_k(H'_u) - Ψ_k(H_u)` to `Ψ_k((R')^{(i)}_x) - Ψ_k(R^{(i)}_x)`.

2. **Closure of `PsiQNoStrictDrop (2 * k - 2) k` (`psiQNoStrictDrop_twoKSubTwoFree`):**
   When `D` is `(2k - 2)`-free, `D^{≤ k - 1}` is oriented, every `R^{(i)}_v` is nonempty and proper,
   and every expanded residual `(R^{(i)})^{≤ i}` is again a valid reflexive oriented extension of
   `D^{≤ k - 1}`. Minimizing `Φ_{Ψ_k}(H)` contradicts strict `Ψ_k(X⁺) < Ψ_k(X)`!

3. **Unconditional Corollaries (All `k ≥ 2`):**
   - `kFoldSeymour_of_twoKSubTwoFree`: every `(2k - 2)`-free digraph satisfies `KFoldSeymour k`
     (`∃ v, k * |N₁⁺(v)| ≤ |R_{≤k}(v)|`), reproving SNC at `k = 2` and proving full 3-fold Seymour
     `|N⁺⁺(v) ∪ N⁺⁺⁺(v)| ≥ 2 |N⁺(v)|` on every 4-free digraph at `k = 3`.
   - `kFoldSeymour_realWeighted_of_twoKSubTwoFree`: real nonnegative weight lift
     `∃ v, k * outLoad D w v ≤ reachLeLoad D k w v` for every `(2k - 2)`-free digraph and `w ≥ 0`.
   - `order_ge_of_twoKSubTwoFree`: every `(2k - 2)`-free digraph on `n` vertices with minimum
     outdegree `r` satisfies `k * r + 1 ≤ n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 1: Walk & Closed-Reach Helpers -/

lemma hasWalk_trans {V : Type*} {D : V → V → Prop} {l₁ l₂ : ℕ} {a b c : V}
    (h₁ : hasWalk D l₁ a b) (h₂ : hasWalk D l₂ b c) :
    hasWalk D (l₁ + l₂) a c := by
  induction l₁ generalizing a with
  | zero =>
    rw [hasWalk] at h₁
    subst h₁
    simpa using h₂
  | succ m ih =>
    obtain ⟨u, hau, hub⟩ := h₁
    have hrec := ih hub
    rw [Nat.succ_add]
    exact ⟨u, hau, hrec⟩

lemma mem_closedReachLe_iff {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {j : ℕ} {X : Finset V} {y : V} :
    y ∈ closedReachLe D j X ↔
      y ∈ X ∨ ∃ t ∈ X, ∃ l, 1 ≤ l ∧ l ≤ j ∧ hasWalk D l t y := by
  classical
  simp [closedReachLe, reachLeSet]

lemma mem_closedReachLe_singleton_iff {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {j : ℕ} {u v : V} :
    v ∈ closedReachLe D j {u} ↔
      u = v ∨ ∃ l, 1 ≤ l ∧ l ≤ j ∧ hasWalk D l u v := by
  classical
  simp only [mem_closedReachLe_iff, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨t, rfl, h⟩)
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr ⟨u, rfl, h⟩

lemma closedReachLe_mono_set {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (j : ℕ) {X Y : Finset V} (hXY : X ⊆ Y) :
    closedReachLe D j X ⊆ closedReachLe D j Y := by
  classical
  intro y hy
  rw [mem_closedReachLe_iff] at hy ⊢
  rcases hy with hy | ⟨t, ht, h⟩
  · exact Or.inl (hXY hy)
  · exact Or.inr ⟨t, hXY ht, h⟩

lemma closedReachLe_mono_radius {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) {i j : ℕ} (hij : i ≤ j) (X : Finset V) :
    closedReachLe D i X ⊆ closedReachLe D j X := by
  classical
  intro y hy
  rw [mem_closedReachLe_iff] at hy ⊢
  rcases hy with hy | ⟨t, ht, l, hl1, hl2, hw⟩
  · exact Or.inl hy
  · exact Or.inr ⟨t, ht, l, hl1, le_trans hl2 hij, hw⟩

lemma closedReachLe_trans {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {i j : ℕ} {a b c : V}
    (h1 : b ∈ closedReachLe D i {a}) (h2 : c ∈ closedReachLe D j {b}) :
    c ∈ closedReachLe D (i + j) {a} := by
  rw [mem_closedReachLe_singleton_iff] at h1 h2 ⊢
  rcases h1 with rfl | ⟨l₁, hl1a, hl1b, hw1⟩
  · rcases h2 with rfl | ⟨l₂, hl2a, hl2b, hw2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨l₂, hl2a, by omega, hw2⟩
  · rcases h2 with rfl | ⟨l₂, hl2a, hl2b, hw2⟩
    · exact Or.inr ⟨l₁, hl1a, by omega, hw1⟩
    · exact Or.inr ⟨l₁ + l₂, by omega, by omega, hasWalk_trans hw1 hw2⟩

lemma closedReachLe_univ {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (j : ℕ) :
    closedReachLe D j Finset.univ = Finset.univ := by
  classical
  ext x
  simp [closedReachLe]

lemma psiQ_univ {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (k : ℕ) :
    psiQ D k Finset.univ = 0 := by
  classical
  unfold psiQ
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [closedReachLe_univ, Finset.sdiff_self, Finset.card_empty]

lemma closedReachLe_biUnion_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (j : ℕ) (S : Finset V) :
    closedReachLe D j S = S.biUnion (fun u => closedReachLe D j {u}) := by
  classical
  ext y
  simp only [mem_closedReachLe_iff, Finset.mem_biUnion, Finset.mem_singleton]
  constructor
  · rintro (hy | ⟨t, ht, h⟩)
    · exact ⟨y, hy, Or.inl rfl⟩
    · exact ⟨t, ht, Or.inr ⟨t, rfl, h⟩⟩
  · rintro ⟨t, ht, hy | ⟨t', ht', h⟩⟩
    · rw [hy]; exact Or.inl ht
    · rw [ht'] at h; exact Or.inr ⟨t, ht, h⟩

/-! ### Part 2: Reflexive Oriented Extensions `H ⊇ D^{≤ k - 1}` and Multi-Residuals -/

/-- A reflexive oriented supergraph `H` of `D^{≤ k - 1}` on `V`. -/
structure ClosedExt {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (k : ℕ) (H : V → V → Prop) : Prop where
  refl : ∀ v, H v v
  contains_reach : ∀ u v, v ∈ closedReachLe D (k - 1) {u} → H u v
  oriented : ∀ u v, H u v → H v u → u = v

/-- The closed out-neighborhood `H_v = { y | H v y }`. -/
def multiRowSet {V : Type*} [Fintype V] [DecidableEq V]
    (H : V → V → Prop) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y => H v y)

@[simp] lemma mem_multiRowSet {V : Type*} [Fintype V] [DecidableEq V]
    {H : V → V → Prop} {v y : V} :
    y ∈ multiRowSet H v ↔ H v y := by
  classical
  simp [multiRowSet]

/-- The `i`-step residual `R^{(i)}_v = ⋂_{w ∈ N_D^{≤i,-}[v]} H_w`. -/
def multiResidualSet {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (H : V → V → Prop) (i : ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y => ∀ w, v ∈ closedReachLe D i {w} → H w y)

@[simp] lemma mem_multiResidualSet {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {H : V → V → Prop} {i : ℕ} {v y : V} :
    y ∈ multiResidualSet D H i v ↔ ∀ w, v ∈ closedReachLe D i {w} → H w y := by
  classical
  simp [multiResidualSet]

/-- Total `Ψ_k`-potential of a relation `H`: `Φ_{Ψ_k}(H) = ∑ v, Ψ_k(H_v)`. -/
def phiPsi {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (k : ℕ) (H : V → V → Prop) : ℕ :=
  ∑ v : V, psiQ D k (multiRowSet H v)

/-- Total `Ψ_k`-potential of the `i`-th residual family `R^{(i)}`. -/
def phiResidual {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (k : ℕ) (H : V → V → Prop) (i : ℕ) : ℕ :=
  ∑ v : V, psiQ D k (multiResidualSet D H i v)

/-- Saturation of `H` with respect to `Ψ_k`: adding any set of orientation-preserving
    outgoing arcs at any vertex `u` cannot decrease `Ψ_k(H_u)`. -/
def SaturatedExt {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (k : ℕ) (H : V → V → Prop) : Prop :=
  ∀ u : V, ∀ S : Finset V, (∀ w ∈ S, ¬ H w u) →
    psiQ D k (multiRowSet H u) ≤ psiQ D k (multiRowSet H u ∪ S)

/-- Number of unordered (or ordered) non-adjacent pairs in `H`. -/
def nonAdjCount {V : Type*} [Fintype V] [DecidableEq V]
    (H : V → V → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : V × V => ¬ H p.1 p.2 ∧ ¬ H p.2 p.1)).card

lemma multiResidualSet_subset_multiRowSet {V : Type*} [Fintype V] [DecidableEq V]
    (D H : V → V → Prop) (i : ℕ) (v : V) :
    multiResidualSet D H i v ⊆ multiRowSet H v := by
  intro y hy
  rw [mem_multiRowSet]
  exact (mem_multiResidualSet.mp hy) v (mem_closedReachLe_singleton_iff.mpr (Or.inl rfl))

lemma self_mem_multiResidualSet {V : Type*} [Fintype V] [DecidableEq V]
    {D H : V → V → Prop} {k i : ℕ} (hH : ClosedExt D k H) (hi : i ≤ k - 1) (v : V) :
    v ∈ multiResidualSet D H i v := by
  rw [mem_multiResidualSet]
  intro w hw
  exact hH.contains_reach w v (closedReachLe_mono_radius D hi {w} hw)

/-- When `D` is `(2k - 2)`-free (`2 ≤ k`), `D^{≤ k - 1}` is oriented, yielding an initial
    `ClosedExt D k` relation. -/
theorem closedExt_base_of_twoKSubTwoFree {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {k : ℕ} (hk : 2 ≤ k) (hfq : IsQFree D (2 * k - 2)) :
    ClosedExt D k (fun u v => v ∈ closedReachLe D (k - 1) {u}) where
  refl v := mem_closedReachLe_singleton_iff.mpr (Or.inl rfl)
  contains_reach _ _ h := h
  oriented u v huv hvu := by
    rw [mem_closedReachLe_singleton_iff] at huv hvu
    rcases huv with rfl | ⟨l₁, hl1a, hl1b, hw1⟩
    · rfl
    · rcases hvu with rfl | ⟨l₂, hl2a, hl2b, hw2⟩
      · rfl
      · exfalso
        exact hfq (l₁ + l₂) (by omega) (by omega) u (hasWalk_trans hw1 hw2)

/-- For every `ClosedExt D k H` and `1 ≤ i ≤ k - 1`, the `i`-step expansion `(R^{(i)})^{≤ i}`
    is again a valid `ClosedExt D k` relation. -/
theorem residual_expand_closedExt {V : Type*} [Fintype V] [DecidableEq V]
    {D H : V → V → Prop} {k i : ℕ} (hH : ClosedExt D k H) (hi1 : 1 ≤ i) (hi2 : i ≤ k - 1) :
    ClosedExt D k (fun u v => v ∈ closedReachLe D i (multiResidualSet D H i u)) where
  refl v := Finset.subset_union_left (self_mem_multiResidualSet hH hi2 v)
  contains_reach u v huv := by
    -- Split a walk of length `l ≤ k - 1` into prefix of length `≤ k - 1 - i` (lands in `R^{(i)}_u`)
    -- and suffix of length `≤ i`.
    rw [mem_closedReachLe_singleton_iff] at huv
    rcases huv with rfl | ⟨l, hl1, hl2, hw⟩
    · exact Finset.subset_union_left (self_mem_multiResidualSet hH hi2 u)
    · by_cases hli : l ≤ i
      · rw [mem_closedReachLe_iff]
        exact Or.inr ⟨u, self_mem_multiResidualSet hH hi2 u, l, hl1, hli, hw⟩
      · -- Split `hw` of length `l > i` into length `l - i` followed by length `i`.
        have hsplit : ∀ (m₁ m₂ : ℕ) (a c : V), hasWalk D (m₁ + m₂) a c →
            ∃ b : V, hasWalk D m₁ a b ∧ hasWalk D m₂ b c := by
          intro m₁
          induction m₁ with
          | zero =>
            intro m₂ a c h
            exact ⟨a, rfl, by simpa using h⟩
          | succ m₁' ih =>
            intro m₂ a c h
            rw [Nat.succ_add] at h
            obtain ⟨x, hax, hxc⟩ := h
            obtain ⟨b, hxb, hbc⟩ := ih m₂ x c hxc
            exact ⟨b, ⟨x, hax, hxb⟩, hbc⟩
        have hl_eq : l - i + i = l := by omega
        obtain ⟨b, hub, hbv⟩ := hsplit (l - i) i u v (hl_eq.symm ▸ hw)
        have hb_mem : b ∈ multiResidualSet D H i u := by
          rw [mem_multiResidualSet]
          intro w hw_u
          have hwu_b : b ∈ closedReachLe D (k - 1) {w} := by
            have h1 : b ∈ closedReachLe D (l - i) {u} :=
              mem_closedReachLe_singleton_iff.mpr (Or.inr ⟨l - i, by omega, le_rfl, hub⟩)
            have h2 := closedReachLe_trans hw_u h1
            exact closedReachLe_mono_radius D (by omega) {w} h2
          exact hH.contains_reach w b hwu_b
        rw [mem_closedReachLe_iff]
        exact Or.inr ⟨b, hb_mem, i, hi1, le_rfl, hbv⟩
  oriented x y hxy hyx := by
    have hstep : ∀ a b : V, b ∈ closedReachLe D i (multiResidualSet D H i a) →
        ∃ c ∈ multiResidualSet D H i a, b ∈ closedReachLe D i {c} := by
      intro a b hab
      rw [mem_closedReachLe_iff] at hab
      rcases hab with hb | ⟨c, hc, l, hl1, hl2, hw⟩
      · exact ⟨b, hb, mem_closedReachLe_singleton_iff.mpr (Or.inl rfl)⟩
      · exact ⟨c, hc, mem_closedReachLe_singleton_iff.mpr (Or.inr ⟨l, hl1, hl2, hw⟩)⟩
    obtain ⟨b, hbRx, hby⟩ := hstep x y hxy
    obtain ⟨a, haRy, hax⟩ := hstep y x hyx
    have hab : H a b := (mem_multiResidualSet.mp hbRx) a hax
    have hba : H b a := (mem_multiResidualSet.mp haRy) b hby
    have ha_eq_b : a = b := hH.oriented a b hab hba
    subst ha_eq_b
    have hax_H : H a x := hH.contains_reach a x (closedReachLe_mono_radius D hi2 {a} hax)
    have hxa_H : H x a := (mem_multiResidualSet.mp hbRx) x (mem_closedReachLe_singleton_iff.mpr (Or.inl rfl))
    have hxa : x = a := hH.oriented x a hxa_H hax_H
    have hay_H : H a y := hH.contains_reach a y (closedReachLe_mono_radius D hi2 {a} hby)
    have hya_H : H y a := (mem_multiResidualSet.mp haRy) y (mem_closedReachLe_singleton_iff.mpr (Or.inl rfl))
    have hya : y = a := hH.oriented y a hya_H hay_H
    exact hxa.trans hya.symm

/-- A point in a residual cannot return to its root in the residual radius.
The extension needs only the first step of the path. -/
theorem residual_return_eq {V : Type*} [Fintype V] [DecidableEq V]
    {D H : V → V → Prop} {m i : ℕ} {v x : V} (hH : ClosedExt D m H)
    (hm : 2 ≤ m) (hx : x ∈ multiResidualSet D H i v)
    (back : v ∈ closedReachLe D i {x}) : x = v := by
  rcases mem_closedReachLe_singleton_iff.mp back with e | ⟨l, _, le, walk⟩
  · exact e
  suffices ∀ n, n ≤ i → hasWalk D n x v → x = v from this l le walk
  intro n
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    rintro hn ⟨z, xz, r⟩
    have back' : v ∈ closedReachLe D i {z} := by
      cases n with
      | zero => exact mem_closedReachLe_singleton_iff.mpr (.inl r)
      | succ n => exact mem_closedReachLe_singleton_iff.mpr (.inr ⟨n+1, by omega, by omega, r⟩)
    have e := hH.oriented x z (hH.contains_reach x z
      (mem_closedReachLe_singleton_iff.mpr (.inr ⟨1, le_rfl, by omega, z, xz, rfl⟩)))
      (mem_multiResidualSet.mp hx z back')
    subst z
    exact ih (by omega) r

/-- In the last layer a self entry can be missing, but it can never
appear in the boundary used in the tournament comparison. -/
private theorem residual_no_diagonal {V : Type*} [Fintype V] [DecidableEq V]
    {D H : V → V → Prop} {m i j : ℕ} {v : V} (hH : ClosedExt D m H)
    (hm : 2 ≤ m) (hj : j ≤ m)
    (h : v ∈ closedReachLe D j (multiResidualSet D H i v)) :
    v ∈ multiResidualSet D H i v := by
  by_cases hi : i ≤ m - 1
  · exact self_mem_multiResidualSet hH hi v
  rcases mem_closedReachLe_iff.mp h with e | ⟨x, hx, l, hl, le, walk⟩
  · exact e
  have eq := residual_return_eq hH hm hx (mem_closedReachLe_singleton_iff.mpr
    (.inr ⟨l, hl, by omega, walk⟩))
  subst x; exact hx

/-! ### Part 3: Tournament Base Case (`∂_j R^{(i)} ⊔ ∂_i R^{(j)} ↪ ∂_j H ⊔ ∂_i H`) -/

/-- For any tournament `ClosedExt D k H` (`nonAdjCount H = 0`) and any `1 ≤ i, j ≤ k - 1`,
    `∑ v, (b_j(R^{(i)}_v) + b_i(R^{(j)}_v)) ≤ ∑ v, (b_j(H_v) + b_i(H_v))`.
    This single symmetric inequality handles both `i = j` and `i ≠ j` simultaneously! -/
theorem tournament_pair_radius {V : Type*} [Fintype V] [DecidableEq V]
    {D H : V → V → Prop} {k i j : ℕ}
    {radius : ℕ} (hr : 2 ≤ radius) (hk : k ≤ radius + 1) (hH : ClosedExt D radius H)
    (htour : ∀ u v, H u v ∨ H v u)
    (hi : i ≤ k - 1) (hj : j ≤ k - 1) :
    (∑ v : V, (closedReachLe D j (multiResidualSet D H i v) \ multiResidualSet D H i v).card) +
      (∑ v : V, (closedReachLe D i (multiResidualSet D H j v) \ multiResidualSet D H j v).card) ≤
    (∑ v : V, (closedReachLe D j (multiRowSet H v) \ multiRowSet H v).card) +
      (∑ v : V, (closedReachLe D i (multiRowSet H v) \ multiRowSet H v).card) := by
  classical
  let BRi : Finset (V × V) :=
    Finset.univ.filter fun p => p.2 ∈ closedReachLe D j (multiResidualSet D H i p.1) \ multiResidualSet D H i p.1
  let BRj : Finset (V × V) :=
    Finset.univ.filter fun p => p.2 ∈ closedReachLe D i (multiResidualSet D H j p.1) \ multiResidualSet D H j p.1
  let BHi : Finset (V × V) :=
    Finset.univ.filter fun p => p.2 ∈ closedReachLe D j (multiRowSet H p.1) \ multiRowSet H p.1
  let BHj : Finset (V × V) :=
    Finset.univ.filter fun p => p.2 ∈ closedReachLe D i (multiRowSet H p.1) \ multiRowSet H p.1
  have hcard_sum : ∀ (f : V → Finset V),
      (Finset.univ.filter fun p : V × V => p.2 ∈ f p.1).card = ∑ v : V, (f v).card := by
    intro f
    have heq : (Finset.univ.filter fun p : V × V => p.2 ∈ f p.1) =
        Finset.univ.biUnion (fun v : V => (f v).image (fun y => (v, y))) := by
      ext ⟨v, y⟩
      simp
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective]
      intro a b h; exact congrArg Prod.snd h
    · intro v₁ _ v₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hne (congrArg Prod.fst h2).symm
  rw [← hcard_sum, ← hcard_sum, ← hcard_sum, ← hcard_sum]
  change BRi.card + BRj.card ≤ BHi.card + BHj.card
  rw [← Finset.card_disjSum, ← Finset.card_disjSum]
  -- Define the explicit injection `f : (V × V) ⊕ (V × V) → (V × V) ⊕ (V × V)`
  let f : (V × V) ⊕ (V × V) → (V × V) ⊕ (V × V) := fun s =>
    match s with
    | Sum.inl p => if H p.1 p.2 then Sum.inr (p.2, p.1) else Sum.inl p
    | Sum.inr p => if H p.1 p.2 then Sum.inl (p.2, p.1) else Sum.inr p
  -- Helper: no cross-collision `y ∈ (R^{(i)}_v)^{≤j} \ R^{(i)}_v` and `v ∈ (R^{(j)}_y)^{≤i} \ R^{(j)}_y`
  have hno_cross : ∀ (v y : V),
      y ∈ closedReachLe D j (multiResidualSet D H i v) \ multiResidualSet D H i v →
      v ∈ closedReachLe D i (multiResidualSet D H j y) \ multiResidualSet D H j y → False := by
    intro v y hvy hyv
    have hvy1 : y ∈ closedReachLe D j (multiResidualSet D H i v) := (Finset.mem_sdiff.mp hvy).1
    have hvy2 : y ∉ multiResidualSet D H i v := (Finset.mem_sdiff.mp hvy).2
    have hyv1 : v ∈ closedReachLe D i (multiResidualSet D H j y) := (Finset.mem_sdiff.mp hyv).1
    have hyv2 : v ∉ multiResidualSet D H j y := (Finset.mem_sdiff.mp hyv).2
    rw [mem_closedReachLe_iff] at hvy1 hyv1
    obtain ⟨b, hb, l₁, hl1a, hl1b, hw1⟩ := hvy1.resolve_left hvy2
    obtain ⟨a, ha, l₂, hl2a, hl2b, hw2⟩ := hyv1.resolve_left hyv2
    have hax : v ∈ closedReachLe D i {a} :=
      mem_closedReachLe_singleton_iff.mpr (Or.inr ⟨l₂, hl2a, hl2b, hw2⟩)
    have hby : y ∈ closedReachLe D j {b} :=
      mem_closedReachLe_singleton_iff.mpr (Or.inr ⟨l₁, hl1a, hl1b, hw1⟩)
    have hab : H a b := (mem_multiResidualSet.mp hb) a hax
    have hba : H b a := (mem_multiResidualSet.mp ha) b hby
    have hab_eq : a = b := hH.oriented a b hab hba
    subst hab_eq
    have hav_eq := residual_return_eq hH hr hb hax
    subst hav_eq
    exact hyv2 ha
  -- Helper: case 2 maps into the partner boundary
  have hcase2 : ∀ {a b : ℕ} {v y : V}, b ≤ k - 1 →
      y ∈ closedReachLe D b (multiResidualSet D H a v) →
      y ∉ multiResidualSet D H a v → H v y →
      v ∈ closedReachLe D a (multiRowSet H y) \ multiRowSet H y := by
    intro a b v y hb hy_in hy_not Hvy
    have hne : v ≠ y := by
      rintro rfl
      exact hy_not (residual_no_diagonal hH hr (by omega) hy_in)
    have hv_notHy : v ∉ multiRowSet H y := by
      rw [mem_multiRowSet]
      intro Hyv
      exact hne (hH.oriented v y Hvy Hyv)
    rw [mem_multiResidualSet] at hy_not
    push Not at hy_not
    obtain ⟨u, huv, hnotHuy⟩ := hy_not
    have hHyu : H y u := (htour u y).resolve_left hnotHuy
    have hv_reach : v ∈ closedReachLe D a (multiRowSet H y) := by
      rw [mem_closedReachLe_singleton_iff] at huv
      rw [mem_closedReachLe_iff]
      rcases huv with rfl | ⟨l, hl1, hl2, hw⟩
      · exact Or.inl (mem_multiRowSet.mpr hHyu)
      · exact Or.inr ⟨u, mem_multiRowSet.mpr hHyu, l, hl1, hl2, hw⟩
    exact Finset.mem_sdiff.mpr ⟨hv_reach, hv_notHy⟩
  -- Apply `Finset.card_le_card_of_injOn`
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_disjSum] at hs ⊢
    rcases hs with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · simp only [BRi, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      dsimp only [f]
      split_ifs with hH12
      · exact Or.inr ⟨(p.2, p.1), by
          simp only [BHj, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hcase2 (b := j) hj (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2 hH12, rfl⟩
      · exact Or.inl ⟨p, by
          simp only [BHi, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.mem_sdiff.mpr
            ⟨closedReachLe_mono_set D j (multiResidualSet_subset_multiRowSet D H i p.1) (Finset.mem_sdiff.mp hp).1,
             by simpa [mem_multiRowSet] using hH12⟩, rfl⟩
    · simp only [BRj, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      dsimp only [f]
      split_ifs with hH12
      · exact Or.inl ⟨(p.2, p.1), by
          simp only [BHi, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hcase2 (b := i) hi (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2 hH12, rfl⟩
      · exact Or.inr ⟨p, by
          simp only [BHj, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.mem_sdiff.mpr
            ⟨closedReachLe_mono_set D i (multiResidualSet_subset_multiRowSet D H j p.1) (Finset.mem_sdiff.mp hp).1,
             by simpa [mem_multiRowSet] using hH12⟩, rfl⟩
  · intro s₁ hs₁ s₂ hs₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_disjSum] at hs₁ hs₂
    rcases hs₁ with ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩ <;>
    rcases hs₂ with ⟨p₂, hp₂, rfl⟩ | ⟨p₂, hp₂, rfl⟩
    · by_cases h1 : H p₁.1 p₁.2 <;> by_cases h2 : H p₂.1 p₂.2 <;>
        simp only [f, h1, h2, ↓reduceIte] at hfeq
      · have hp := Sum.inr.inj hfeq
        exact congrArg Sum.inl (Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp))
      · cases hfeq
      · cases hfeq
      · exact hfeq
    · exfalso
      simp only [BRi, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁
      simp only [BRj, Finset.mem_filter, Finset.mem_univ, true_and] at hp₂
      by_cases h1 : H p₁.1 p₁.2 <;> by_cases h2 : H p₂.1 p₂.2 <;>
        simp only [f, h1, h2, ↓reduceIte] at hfeq
      · cases hfeq
      · have hpair : (p₁.2, p₁.1) = p₂ := Sum.inr.inj hfeq
        rw [← hpair] at hp₂
        exact hno_cross p₁.1 p₁.2 hp₁ hp₂
      · have hpair : p₁ = (p₂.2, p₂.1) := Sum.inl.inj hfeq
        rw [hpair] at hp₁
        exact hno_cross p₂.2 p₂.1 hp₁ hp₂
      · cases hfeq
    · exfalso
      simp only [BRj, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁
      simp only [BRi, Finset.mem_filter, Finset.mem_univ, true_and] at hp₂
      by_cases h1 : H p₁.1 p₁.2 <;> by_cases h2 : H p₂.1 p₂.2 <;>
        simp only [f, h1, h2, ↓reduceIte] at hfeq
      · cases hfeq
      · have hpair : (p₁.2, p₁.1) = p₂ := Sum.inl.inj hfeq
        rw [← hpair] at hp₂
        exact hno_cross p₁.2 p₁.1 hp₂ hp₁
      · have hpair : p₁ = (p₂.2, p₂.1) := Sum.inr.inj hfeq
        rw [hpair] at hp₁
        exact hno_cross p₂.1 p₂.2 hp₂ hp₁
      · cases hfeq
    · by_cases h1 : H p₁.1 p₁.2 <;> by_cases h2 : H p₂.1 p₂.2 <;>
        simp only [f, h1, h2, ↓reduceIte] at hfeq
      · have hp := Sum.inl.inj hfeq
        exact congrArg Sum.inr (Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp))
      · cases hfeq
      · cases hfeq
      · exact hfeq

theorem tournament_pair_bound {V : Type*} [Fintype V] [DecidableEq V]
    {D H : V → V → Prop} {k i j : ℕ}
    (hH : ClosedExt D k H)
    (htour : ∀ u v, H u v ∨ H v u)
    (hi : i ≤ k - 1) (hj : j ≤ k - 1) :
    (∑ v : V, (closedReachLe D j (multiResidualSet D H i v) \ multiResidualSet D H i v).card) +
      (∑ v : V, (closedReachLe D i (multiResidualSet D H j v) \ multiResidualSet D H j v).card) ≤
    (∑ v : V, (closedReachLe D j (multiRowSet H v) \ multiRowSet H v).card) +
      (∑ v : V, (closedReachLe D i (multiRowSet H v) \ multiRowSet H v).card) := by
  by_cases hk : 2 ≤ k
  · exact tournament_pair_radius hk (by omega) hH htour hi hj
  have eqi : i = 0 := by omega
  have eqj : j = 0 := by omega
  subst i j
  have zero (X : Finset V) : closedReachLe D 0 X = X := by
    ext x
    rw [mem_closedReachLe_iff]
    exact ⟨fun e => e.elim id (by rintro ⟨_,_,_,_,_,_⟩; omega), Or.inl⟩
  simp [zero]

/-- Tournament base case for the full `Φ_{Ψ_k}` sum across all `k - 1` residuals. -/
theorem tournament_multiResidual_radius {V : Type*} [Fintype V] [DecidableEq V]
    {D H : V → V → Prop} {k : ℕ}
    {radius : ℕ} (hr : 2 ≤ radius) (hk : k ≤ radius + 1) (hH : ClosedExt D radius H)
    (htour : ∀ u v, H u v ∨ H v u) :
    ∑ i ∈ Finset.Icc 1 (k - 1), phiResidual D k H i ≤ (k - 1) * phiPsi D k H := by
  classical
  let I := Finset.Icc 1 (k - 1)
  have hcardI : I.card = k - 1 := by simp [I]
  -- Sum `tournament_pair_bound` over all `(i, j) ∈ I × I`
  have hdouble :
      ∑ i ∈ I, ∑ j ∈ I,
        ((∑ v : V, (closedReachLe D j (multiResidualSet D H i v) \ multiResidualSet D H i v).card) +
         (∑ v : V, (closedReachLe D i (multiResidualSet D H j v) \ multiResidualSet D H j v).card)) ≤
      ∑ i ∈ I, ∑ j ∈ I,
        ((∑ v : V, (closedReachLe D j (multiRowSet H v) \ multiRowSet H v).card) +
         (∑ v : V, (closedReachLe D i (multiRowSet H v) \ multiRowSet H v).card)) := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    exact tournament_pair_radius hr hk hH htour (Finset.mem_Icc.mp hi).2 (Finset.mem_Icc.mp hj).2
  have hlhs_eq :
      ∑ i ∈ I, ∑ j ∈ I,
        ((∑ v : V, (closedReachLe D j (multiResidualSet D H i v) \ multiResidualSet D H i v).card) +
         (∑ v : V, (closedReachLe D i (multiResidualSet D H j v) \ multiResidualSet D H j v).card)) =
      2 * ∑ i ∈ I, phiResidual D k H i := by
    have hsplit : ∀ i ∈ I,
        ∑ j ∈ I,
          ((∑ v : V, (closedReachLe D j (multiResidualSet D H i v) \ multiResidualSet D H i v).card) +
           (∑ v : V, (closedReachLe D i (multiResidualSet D H j v) \ multiResidualSet D H j v).card)) =
        (∑ j ∈ I, ∑ v : V, (closedReachLe D j (multiResidualSet D H i v) \ multiResidualSet D H i v).card) +
        (∑ j ∈ I, ∑ v : V, (closedReachLe D i (multiResidualSet D H j v) \ multiResidualSet D H j v).card) :=
      fun _ _ => Finset.sum_add_distrib
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hswap :
        ∑ i ∈ I, ∑ j ∈ I, ∑ v : V, (closedReachLe D i (multiResidualSet D H j v) \ multiResidualSet D H j v).card =
        ∑ j ∈ I, ∑ i ∈ I, ∑ v : V, (closedReachLe D i (multiResidualSet D H j v) \ multiResidualSet D H j v).card :=
      Finset.sum_comm
    rw [hswap]
    have hphi : ∀ i : ℕ,
        ∑ j ∈ I, ∑ v : V, (closedReachLe D j (multiResidualSet D H i v) \ multiResidualSet D H i v).card =
        phiResidual D k H i := by
      intro i
      unfold phiResidual psiQ
      rw [Finset.sum_comm]
    simp_rw [hphi]
    omega
  have hrhs_eq :
      ∑ i ∈ I, ∑ j ∈ I,
        ((∑ v : V, (closedReachLe D j (multiRowSet H v) \ multiRowSet H v).card) +
         (∑ v : V, (closedReachLe D i (multiRowSet H v) \ multiRowSet H v).card)) =
      2 * ((k - 1) * phiPsi D k H) := by
    have hsplit : ∀ i ∈ I,
        ∑ j ∈ I,
          ((∑ v : V, (closedReachLe D j (multiRowSet H v) \ multiRowSet H v).card) +
           (∑ v : V, (closedReachLe D i (multiRowSet H v) \ multiRowSet H v).card)) =
        (∑ j ∈ I, ∑ v : V, (closedReachLe D j (multiRowSet H v) \ multiRowSet H v).card) +
        (∑ j ∈ I, ∑ v : V, (closedReachLe D i (multiRowSet H v) \ multiRowSet H v).card) :=
      fun _ _ => Finset.sum_add_distrib
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hphi : ∑ j ∈ I, ∑ v : V, (closedReachLe D j (multiRowSet H v) \ multiRowSet H v).card =
        phiPsi D k H := by
      unfold phiPsi psiQ
      rw [Finset.sum_comm]
    have h1 : ∑ _i ∈ I, ∑ j ∈ I, ∑ v : V, (closedReachLe D j (multiRowSet H v) \ multiRowSet H v).card =
        (k - 1) * phiPsi D k H := by
      simp_rw [hphi]
      rw [Finset.sum_const, hcardI, smul_eq_mul]
    have h2 : ∑ i ∈ I, ∑ _j ∈ I, ∑ v : V, (closedReachLe D i (multiRowSet H v) \ multiRowSet H v).card =
        (k - 1) * phiPsi D k H := by
      rw [Finset.sum_comm]
      exact h1
    rw [h1, h2]
    omega
  rw [hlhs_eq, hrhs_eq] at hdouble
  dsimp only [I] at hdouble
  omega

/-! ### Part 4: Submodularity Interval Lemma & Downward Induction (All-`k` Multi-Residual BCCT) -/

theorem tournament_multiResidual_le {V : Type*} [Fintype V] [DecidableEq V]
    {D H : V → V → Prop} {k : ℕ}
    (hH : ClosedExt D k H)
    (htour : ∀ u v, H u v ∨ H v u) :
    ∑ i ∈ Finset.Icc 1 (k - 1), phiResidual D k H i ≤ (k - 1) * phiPsi D k H := by
  by_cases hk : 2 ≤ k
  · exact tournament_multiResidual_radius hk (by omega) hH htour
  simp [show k - 1 = 0 by omega]

/-- Submodularity interval claim: if `H ⊆ H'` are `ClosedExt` with `H` saturated, then for every
    `x`, every `i`, and every `T` with `R^{(i)}_x ⊆ T ⊆ (R')^{(i)}_x`, `Ψ_k(R^{(i)}_x) ≤ Ψ_k(T)`. -/
lemma residual_interval_min {V : Type*} [Fintype V] [DecidableEq V]
    {D H H' : V → V → Prop} {k radius : ℕ}
    (hH' : ClosedExt D radius H')
    (hsub : ∀ a b, H a b → H' a b)
    (hsat : SaturatedExt D k H)
    (i : ℕ) (x : V) :
    ∀ T : Finset V, multiResidualSet D H i x ⊆ T → T ⊆ multiResidualSet D H' i x →
      psiQ D k (multiResidualSet D H i x) ≤ psiQ D k T := by
  classical
  let interval : Finset (Finset V) :=
    Finset.univ.filter fun T => multiResidualSet D H i x ⊆ T ∧ T ⊆ multiResidualSet D H' i x
  have hsubR : multiResidualSet D H i x ⊆ multiResidualSet D H' i x := by
    intro y hy
    rw [mem_multiResidualSet] at hy ⊢
    exact fun w hw => hsub w y (hy w hw)
  have hmemR : multiResidualSet D H i x ∈ interval :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hsubR⟩
  obtain ⟨Tmin, hTmin_mem, hTmin_le⟩ :=
    Finset.exists_min_image interval (fun T => psiQ D k T) ⟨_, hmemR⟩
  -- Among all minimizers of `psiQ` in `interval`, pick one of minimum cardinality.
  let minSet : Finset (Finset V) :=
    interval.filter fun T => psiQ D k T = psiQ D k Tmin
  have hminSet_ne : minSet.Nonempty := ⟨Tmin, Finset.mem_filter.mpr ⟨hTmin_mem, rfl⟩⟩
  obtain ⟨T0, hT0_mem, hT0_card_le⟩ :=
    Finset.exists_min_image minSet Finset.card hminSet_ne
  have hT0_int : T0 ∈ interval := (Finset.mem_filter.mp hT0_mem).1
  have hT0_psi : psiQ D k T0 = psiQ D k Tmin := (Finset.mem_filter.mp hT0_mem).2
  have hT0_ge : multiResidualSet D H i x ⊆ T0 := (Finset.mem_filter.mp hT0_int).2.1
  have hT0_le : T0 ⊆ multiResidualSet D H' i x := (Finset.mem_filter.mp hT0_int).2.2
  -- Show `T0 ⊆ multiRowSet H y` for every `y ∈ N_D^{≤i,-}[x]`.
  have hT0_sub_Hy : ∀ y : V, x ∈ closedReachLe D i {y} → T0 ⊆ multiRowSet H y := by
    intro y hyx
    have hT0_Hy' : T0 ⊆ multiRowSet H' y := by
      intro w hw
      rw [mem_multiRowSet]
      exact (mem_multiResidualSet.mp (hT0_le hw)) y hyx
    have hS_valid : ∀ w ∈ T0 \ multiRowSet H y, ¬ H w y := by
      intro w hw Hwy
      have hwT0 : w ∈ T0 := (Finset.mem_sdiff.mp hw).1
      have hwnot : ¬ H y w := by simpa [mem_multiRowSet] using (Finset.mem_sdiff.mp hw).2
      have hH'yw : H' y w := mem_multiRowSet.mp (hT0_Hy' hwT0)
      have hH'wy : H' w y := hsub w y Hwy
      have hwy_eq : w = y := hH'.oriented w y hH'wy hH'yw
      subst hwy_eq
      exact hwnot Hwy
    have hsat_y : psiQ D k (multiRowSet H y) ≤ psiQ D k (multiRowSet H y ∪ T0) := by
      have hunion : multiRowSet H y ∪ (T0 \ multiRowSet H y) = multiRowSet H y ∪ T0 := by
        ext w; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [← hunion]
      exact hsat y (T0 \ multiRowSet H y) hS_valid
    have hsubmod := psiQ_submodular D k T0 (multiRowSet H y)
    rw [Finset.union_comm T0 (multiRowSet H y)] at hsubmod
    have hle_inter : psiQ D k (T0 ∩ multiRowSet H y) ≤ psiQ D k T0 := by omega
    have hinter_int : T0 ∩ multiRowSet H y ∈ interval := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
        Finset.Subset.trans Finset.inter_subset_left hT0_le⟩
      refine Finset.subset_inter hT0_ge ?_
      intro w hw
      rw [mem_multiRowSet]
      exact (mem_multiResidualSet.mp hw) y hyx
    have hge_inter : psiQ D k Tmin ≤ psiQ D k (T0 ∩ multiRowSet H y) := hTmin_le _ hinter_int
    have heq_inter : psiQ D k (T0 ∩ multiRowSet H y) = psiQ D k Tmin := by omega
    have hcard_ge : T0.card ≤ (T0 ∩ multiRowSet H y).card :=
      hT0_card_le _ (Finset.mem_filter.mpr ⟨hinter_int, heq_inter⟩)
    have hcard_eq : (T0 ∩ multiRowSet H y).card = T0.card :=
      le_antisymm (Finset.card_le_card Finset.inter_subset_left) hcard_ge
    have heq_set : T0 ∩ multiRowSet H y = T0 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    rw [← heq_set]
    exact Finset.inter_subset_right
  have hT0_eq_R : T0 = multiResidualSet D H i x := by
    refine Finset.Subset.antisymm ?_ hT0_ge
    intro w hw
    rw [mem_multiResidualSet]
    exact fun y hyx => mem_multiRowSet.mp (hT0_sub_Hy y hyx hw)
  intro T hRT hTR'
  have hT_int : T ∈ interval := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRT, hTR'⟩
  have h1 : psiQ D k Tmin ≤ psiQ D k T := hTmin_le T hT_int
  rw [← hT0_eq_R, hT0_psi]
  exact h1

/-- **All-`k` Multi-Residual BCCT Theorem:**
    For EVERY finite digraph `D`, EVERY `k ≥ 2`, and EVERY saturated `ClosedExt D k H`,
    `∑_{i=1}^{k-1} Φ_{Ψ_k}(R^{(i)}) ≤ (k - 1) * Φ_{Ψ_k}(H)`. -/
theorem multiResidual_bcct_radius {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (k radius : ℕ)
    (hr : 2 ≤ radius) (hk : k ≤ radius + 1) :
    ∀ n : ℕ, ∀ H : V → V → Prop, nonAdjCount H = n →
      ClosedExt D radius H → SaturatedExt D k H →
      ∑ i ∈ Finset.Icc 1 (k - 1), phiResidual D k H i ≤ (k - 1) * phiPsi D k H := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hcount hH hsat
    by_cases hn0 : n = 0
    · -- Base case: `H` is a tournament!
      have htour : ∀ u v, H u v ∨ H v u := by
        intro u v
        by_contra hneither
        push Not at hneither
        have hpos : 0 < nonAdjCount H := by
          unfold nonAdjCount
          exact Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneither⟩⟩
        omega
      exact tournament_multiResidual_radius hr hk hH htour
    · -- Inductive step: pick `z` with nonempty non-neighbor set `U`.
      have hpos : 0 < nonAdjCount H := by omega
      unfold nonAdjCount at hpos
      obtain ⟨⟨z, u₀⟩, hzu₀⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzu₀
      let U : Finset V := Finset.univ.filter fun u => ¬ H z u ∧ ¬ H u z
      have hz_notU : z ∉ U := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
        intro _; exact hH.refl z
      have hU_ne : U.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu₀⟩⟩
      -- Minimize `phiPsi D k H'` among `ClosedExt D radius H'` with `H ⊆ H'`,
      -- `multiRowSet H' v = multiRowSet H v` for `v ∉ U`, and `H' u z` for `u ∈ U`.
      let decRel : (V → V → Bool) → (V → V → Prop) := fun B a b => B a b = true
      let isComp : (V → V → Prop) → Prop := fun H' =>
        ClosedExt D radius H' ∧
        (∀ a b, H a b → H' a b) ∧
        (∀ v, v ∉ U → ∀ b, H' v b ↔ H v b) ∧
        (∀ u ∈ U, H' u z)
      let cands : Finset (V → V → Bool) := Finset.univ.filter fun B => isComp (decRel B)
      -- Construct one explicit competitor `H0`: add `u → z` for every `u ∈ U`.
      let H0 : V → V → Prop := fun a b => H a b ∨ (a ∈ U ∧ b = z)
      have hH0_comp : isComp H0 := by
        refine ⟨⟨fun v => Or.inl (hH.refl v),
                 fun u v huv => Or.inl (hH.contains_reach u v huv),
                 fun a b hab hba => ?_⟩,
                fun a b h => Or.inl h,
                fun v hv b => ?_,
                fun u hu => Or.inr ⟨hu, rfl⟩⟩
        · rcases hab with h1 | ⟨haU, rfl⟩ <;> rcases hba with h2 | ⟨hbU, hEq⟩
          · exact hH.oriented a b h1 h2
          · subst hEq
            exact absurd h1 (Finset.mem_filter.mp hbU).2.1
          · exact absurd h2 (Finset.mem_filter.mp haU).2.1
          · subst hEq
            exact absurd hbU hz_notU
        · simp only [H0, hv, false_and, or_false]
      let B0 : V → V → Bool := fun a b => decide (H0 a b)
      have hB0_eq : decRel B0 = H0 := by funext a b; simp [decRel, B0]
      have hcands_ne : cands.Nonempty :=
        ⟨B0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0_eq ▸ hH0_comp⟩⟩
      obtain ⟨Bmin, hBmin_mem, hBmin_le⟩ :=
        Finset.exists_min_image cands (fun B => phiPsi D k (decRel B)) hcands_ne
      set H' : V → V → Prop := decRel Bmin
      have hH'_comp : isComp H' := (Finset.mem_filter.mp hBmin_mem).2
      obtain ⟨hH'_ext, hH_sub_H', hH'_eq_notU, hH'_U_z⟩ := hH'_comp
      have hH'_min : ∀ H'' : V → V → Prop, isComp H'' → phiPsi D k H' ≤ phiPsi D k H'' := by
        intro H'' h''
        let B'' : V → V → Bool := fun a b => decide (H'' a b)
        have hB''_eq : decRel B'' = H'' := by funext a b; simp [decRel, B'']
        have hmem'' : B'' ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB''_eq ▸ h''⟩
        simpa [H', hB''_eq] using hBmin_le B'' hmem''
      -- `nonAdjCount H' < nonAdjCount H`
      have hcount_lt : nonAdjCount H' < n := by
        rw [← hcount]
        unfold nonAdjCount
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(z, u₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu₀⟩, ?_⟩
          intro hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hmem.2 (hH'_U_z u₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu₀⟩))
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨fun h => hp.1 (hH_sub_H' _ _ h), fun h => hp.2 (hH_sub_H' _ _ h)⟩
      -- `H'` is saturated!
      have hsat' : SaturatedExt D k H' := by
        intro u S hS
        by_cases huU : u ∈ U
        · -- Modify only row `u` of `H'` by adding `S`; still in `isComp`!
          let H'' : V → V → Prop := fun a b => H' a b ∨ (a = u ∧ b ∈ S)
          have hH''_comp : isComp H'' := by
            refine ⟨⟨fun v => Or.inl (hH'_ext.refl v),
                     fun a b hab => Or.inl (hH'_ext.contains_reach a b hab),
                     fun a b hab hba => ?_⟩,
                    fun a b h => Or.inl (hH_sub_H' a b h),
                    fun v hv b => ?_,
                    fun w hw => Or.inl (hH'_U_z w hw)⟩
            · rcases hab with h1 | ⟨rfl, hbS⟩ <;> rcases hba with h2 | ⟨rfl, haS⟩
              · exact hH'_ext.oriented a b h1 h2
              · exact absurd h1 (hS a haS)
              · exact absurd h2 (hS b hbS)
              · rfl
            · have hne : v ≠ u := fun heq => hv (heq ▸ huU)
              simp only [H'', hne, false_and, or_false]
              exact hH'_eq_notU v hv b
          have hphi_le := hH'_min H'' hH''_comp
          have hrow_u : multiRowSet H'' u = multiRowSet H' u ∪ S := by
            ext w; simp [H'', mem_multiRowSet]
          have hrow_ne : ∀ v : V, v ≠ u → multiRowSet H'' v = multiRowSet H' v := by
            intro v hv; ext w; simp [H'', hv, mem_multiRowSet]
          unfold phiPsi at hphi_le
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hphi_le
          have hsum_eq :
              ∑ v ∈ Finset.univ.erase u, psiQ D k (multiRowSet H'' v) =
              ∑ v ∈ Finset.univ.erase u, psiQ D k (multiRowSet H' v) :=
            Finset.sum_congr rfl fun v hv => by rw [hrow_ne v (Finset.ne_of_mem_erase hv)]
          rw [hsum_eq, hrow_u] at hphi_le
          omega
        · -- `u ∉ U`: `multiRowSet H' u = multiRowSet H u`, and `∀ w ∈ S, ¬ H w u` since `H ⊆ H'`.
          have hrow_eq : multiRowSet H' u = multiRowSet H u := by
            ext w; simp [mem_multiRowSet, hH'_eq_notU u huU]
          rw [hrow_eq]
          exact hsat u S fun w hw Hwu => hS w hw (hH_sub_H' w u Hwu)
      -- Apply IH to `H'`!
      have hIH := ih (nonAdjCount H') hcount_lt H' rfl hH'_ext hsat'
      -- Hall matching from `U × Fin (k - 1)` to `Fin (k - 1) × V`
      let ι := { u : V // u ∈ U } × Fin (k - 1)
      let t : ι → Finset (Fin (k - 1) × V) := fun p =>
        (Finset.univ : Finset (Fin (k - 1))).biUnion fun i =>
          (closedReachLe D (i.val + 1) {p.1.1} \ closedReachLe D (i.val + 1) (multiRowSet H z)).image
            (fun x => (i, x))
      have hHall : ∀ Q : Finset ι, Q.card ≤ (Q.biUnion t).card := by
        intro Q
        let S : Finset V := Q.image fun p => p.1.1
        have hS_sub_U : S ⊆ U := by
          intro u hu
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
          exact p.1.2
        -- Step 1: `Q.card ≤ (k - 1) * S.card`
        have hQ_le : Q.card ≤ (k - 1) * S.card := by
          have hQ_sub : Q ⊆ (Q.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin (k - 1))) := by
            intro p hp
            exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ _⟩
          have h1 := Finset.card_le_card hQ_sub
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
          have h2 : (Q.image Prod.fst).card = S.card := by
            have hS_eq : S = (Q.image Prod.fst).image Subtype.val := by
              ext u
              simp only [S, Finset.mem_image]
              constructor
              · rintro ⟨p, hp, rfl⟩
                exact ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩
              · rintro ⟨a, ⟨p, hp, rfl⟩, rfl⟩
                exact ⟨p, hp, rfl⟩
            rw [hS_eq, Finset.card_image_of_injective _ Subtype.val_injective]
          rw [h2, Nat.mul_comm] at h1
          exact h1
        -- Step 2: `(Q.biUnion t).card = ∑ i : Fin (k - 1), |S^{≤i+1} \ H_z^{≤i+1}|`
        have hbi_eq : Q.biUnion t =
            (Finset.univ : Finset (Fin (k - 1))).biUnion fun i =>
              (closedReachLe D (i.val + 1) S \ closedReachLe D (i.val + 1) (multiRowSet H z)).image
                (fun x => (i, x)) := by
          ext ⟨i, x⟩
          simp only [t, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_sdiff, Prod.mk.injEq]
          constructor
          · rintro ⟨p, hpQ, i', x', ⟨hx1, hx2⟩, hi_eq, hx_eq⟩
            cases hi_eq; cases hx_eq
            refine ⟨i, x, ⟨?_, hx2⟩, rfl, rfl⟩
            rw [closedReachLe_biUnion_singleton]
            exact Finset.mem_biUnion.mpr ⟨p.1.1, Finset.mem_image_of_mem _ hpQ, hx1⟩
          · rintro ⟨i', x', ⟨hx1, hx2⟩, hi_eq, hx_eq⟩
            cases hi_eq; cases hx_eq
            rw [closedReachLe_biUnion_singleton] at hx1
            obtain ⟨u, huS, hxu⟩ := Finset.mem_biUnion.mp hx1
            obtain ⟨p, hpQ, rfl⟩ := Finset.mem_image.mp huS
            exact ⟨p, hpQ, i, x, ⟨hxu, hx2⟩, rfl, rfl⟩
        have hbi_card : (Q.biUnion t).card =
            ∑ i : Fin (k - 1),
              (closedReachLe D (i.val + 1) S \ closedReachLe D (i.val + 1) (multiRowSet H z)).card := by
          rw [hbi_eq, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.card_image_of_injective]
            intro a b h; exact congrArg Prod.snd h
          · intro i₁ _ i₂ _ hne
            refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
            simp only [Finset.mem_image] at hp1 hp2
            obtain ⟨_, _, rfl⟩ := hp1
            obtain ⟨_, _, h2⟩ := hp2
            exact hne (congrArg Prod.fst h2).symm
        -- Step 3: Saturation of `H` at `z` gives `(k - 1) * S.card ≤ ∑ |S^{≤j} \ H_z^{≤j}|`
        have hsat_z : psiQ D k (multiRowSet H z) ≤ psiQ D k (multiRowSet H z ∪ S) :=
          hsat z S fun w hw => (Finset.mem_filter.mp (hS_sub_U hw)).2.2
        have hdisj_zS : Disjoint (multiRowSet H z) S :=
          Finset.disjoint_left.mpr fun w hwz hwS =>
            (Finset.mem_filter.mp (hS_sub_U hwS)).2.1 (mem_multiRowSet.mp hwz)
        have hcard_zS : (multiRowSet H z ∪ S).card = (multiRowSet H z).card + S.card :=
          Finset.card_union_of_disjoint hdisj_zS
        have hterm_eq : ∀ j : ℕ,
            (closedReachLe D j (multiRowSet H z ∪ S) \ (multiRowSet H z ∪ S)).card + S.card =
            (closedReachLe D j (multiRowSet H z) \ multiRowSet H z).card +
              (closedReachLe D j S \ closedReachLe D j (multiRowSet H z)).card := by
          intro j
          have hsub1 : multiRowSet H z ∪ S ⊆ closedReachLe D j (multiRowSet H z ∪ S) :=
            Finset.subset_union_left
          have hsub2 : multiRowSet H z ⊆ closedReachLe D j (multiRowSet H z) :=
            Finset.subset_union_left
          have h1 := Finset.card_sdiff_add_card_eq_card hsub1
          have h2 := Finset.card_sdiff_add_card_eq_card hsub2
          have h3 : (closedReachLe D j (multiRowSet H z) ∪ closedReachLe D j S).card =
              (closedReachLe D j (multiRowSet H z)).card +
                (closedReachLe D j S \ closedReachLe D j (multiRowSet H z)).card := by
            have hd : Disjoint (closedReachLe D j (multiRowSet H z))
                (closedReachLe D j S \ closedReachLe D j (multiRowSet H z)) :=
              Finset.disjoint_sdiff
            have hu : closedReachLe D j (multiRowSet H z) ∪
                (closedReachLe D j S \ closedReachLe D j (multiRowSet H z)) =
                closedReachLe D j (multiRowSet H z) ∪ closedReachLe D j S := by
              ext w; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
            rw [← hu, Finset.card_union_of_disjoint hd]
          have h1' : (closedReachLe D j (multiRowSet H z ∪ S) \ (multiRowSet H z ∪ S)).card +
              ((multiRowSet H z).card + S.card) =
              (closedReachLe D j (multiRowSet H z)).card +
                (closedReachLe D j S \ closedReachLe D j (multiRowSet H z)).card := by
            rw [← hcard_zS, ← h3, ← closedReachLe_union]
            exact h1
          omega
        have hsum_Icc :
            (k - 1) * S.card ≤
            ∑ j ∈ Finset.Icc 1 (k - 1),
              (closedReachLe D j S \ closedReachLe D j (multiRowSet H z)).card := by
          have hsum_eq :
              psiQ D k (multiRowSet H z ∪ S) + (k - 1) * S.card =
              psiQ D k (multiRowSet H z) +
                ∑ j ∈ Finset.Icc 1 (k - 1),
                  (closedReachLe D j S \ closedReachLe D j (multiRowSet H z)).card := by
            unfold psiQ
            have hconst : (k - 1) * S.card = ∑ _j ∈ Finset.Icc 1 (k - 1), S.card := by
              rw [Finset.sum_const, show (Finset.Icc 1 (k - 1)).card = k - 1 by simp, smul_eq_mul]
            rw [hconst, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => hterm_eq j
          omega
        have hIcc_eq_fin :
            ∑ j ∈ Finset.Icc 1 (k - 1),
              (closedReachLe D j S \ closedReachLe D j (multiRowSet H z)).card =
            ∑ i : Fin (k - 1),
              (closedReachLe D (i.val + 1) S \ closedReachLe D (i.val + 1) (multiRowSet H z)).card := by
          refine (Finset.sum_bij (fun (i : Fin (k - 1)) _ => i.val + 1)
            (fun i _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun i₁ _ i₂ _ h => Fin.ext (by omega))
            (fun j hj => by
              simp only [Finset.mem_Icc] at hj
              exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
            (fun _ _ => rfl)).symm
        rw [hbi_card, ← hIcc_eq_fin]
        exact le_trans hQ_le hsum_Icc
      obtain ⟨f, hf_inj, hf_mem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
      -- Per-slot submodularity bound for each `p = (⟨u, hu⟩, r) : ι` with `f p = (i, x)`
      have hslot_le : ∀ p : ι,
          psiQ D k (multiResidualSet D H ((f p).1.val + 1) (f p).2) + psiQ D k (multiRowSet H' p.1.1) ≤
          psiQ D k (multiResidualSet D H' ((f p).1.val + 1) (f p).2) + psiQ D k (multiRowSet H p.1.1) := by
        intro p
        set i := (f p).1
        set x := (f p).2
        set u := p.1.1
        have huU : u ∈ U := p.1.2
        have hfp : (i, x) ∈ t p := hf_mem p
        simp only [t, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq] at hfp
        obtain ⟨i', x', hx'_mem, hi'_eq, hx'_eq⟩ := hfp
        subst hi'_eq; subst hx'_eq
        have hxu : x ∈ closedReachLe D (i.val + 1) {u} := (Finset.mem_sdiff.mp hx'_mem).1
        have hxnotz : x ∉ closedReachLe D (i.val + 1) (multiRowSet H z) := (Finset.mem_sdiff.mp hx'_mem).2
        -- 1. `z ∈ (R')^{(i+1)}_x`
        have hz_mem_R' : z ∈ multiResidualSet D H' (i.val + 1) x := by
          rw [mem_multiResidualSet]
          intro w hwx
          have hw_notHz : ¬ H z w := by
            intro hHzw
            apply hxnotz
            rw [closedReachLe_biUnion_singleton]
            exact Finset.mem_biUnion.mpr ⟨w, mem_multiRowSet.mpr hHzw, hwx⟩
          by_cases hHwz : H w z
          · exact hH_sub_H' w z hHwz
          · exact hH'_U_z w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_notHz, hHwz⟩)
        -- 2. `R^{(i+1)}_x ⊆ (R')^{(i+1)}_x ∩ H_u ⊆ (R')^{(i+1)}_x`
        have hR_sub_Hu : multiResidualSet D H (i.val + 1) x ⊆ multiRowSet H u := by
          intro y hy; rw [mem_multiRowSet]; exact (mem_multiResidualSet.mp hy) u hxu
        have hR_sub_R' : multiResidualSet D H (i.val + 1) x ⊆ multiResidualSet D H' (i.val + 1) x := by
          intro y hy; rw [mem_multiResidualSet] at hy ⊢; exact fun w hw => hH_sub_H' w y (hy w hw)
        have hR'_sub_H'u : multiResidualSet D H' (i.val + 1) x ⊆ multiRowSet H' u := by
          intro y hy; rw [mem_multiRowSet]; exact (mem_multiResidualSet.mp hy) u hxu
        have hclaim := residual_interval_min hH'_ext hH_sub_H' hsat (i.val + 1) x
          (multiResidualSet D H' (i.val + 1) x ∩ multiRowSet H u)
          (Finset.subset_inter hR_sub_R' hR_sub_Hu) Finset.inter_subset_left
        -- 3. `H_u ∪ (R')^{(i+1)}_x` is a valid replacement for `H'_u` in `isComp`!
        let H'' : V → V → Prop := fun a b =>
          if a = u then b ∈ multiRowSet H u ∪ multiResidualSet D H' (i.val + 1) x else H' a b
        have hH''_sub_H' : ∀ a b, H'' a b → H' a b := by
          intro a b hab
          dsimp only [H''] at hab
          split_ifs at hab with ha
          · subst ha
            rcases Finset.mem_union.mp hab with h1 | h2
            · exact hH_sub_H' u b (mem_multiRowSet.mp h1)
            · exact mem_multiRowSet.mp (hR'_sub_H'u h2)
          · exact hab
        have hH''_comp : isComp H'' := by
          refine ⟨⟨fun v => ?_, fun a b hab => ?_, fun a b hab hba =>
                   hH'_ext.oriented a b (hH''_sub_H' a b hab) (hH''_sub_H' b a hba)⟩,
                  fun a b hab => ?_, fun v hv b => ?_, fun w hw => ?_⟩
          · dsimp only [H'']
            split_ifs with hv
            · subst hv; exact Finset.mem_union_left _ (mem_multiRowSet.mpr (hH.refl u))
            · exact hH'_ext.refl v
          · dsimp only [H'']
            split_ifs with ha
            · subst ha; exact Finset.mem_union_left _ (mem_multiRowSet.mpr (hH.contains_reach u b hab))
            · exact hH'_ext.contains_reach a b hab
          · dsimp only [H'']
            split_ifs with ha
            · subst ha; exact Finset.mem_union_left _ (mem_multiRowSet.mpr hab)
            · exact hH_sub_H' a b hab
          · have hne : v ≠ u := fun heq => hv (heq ▸ huU)
            simp only [H'', hne, ↓reduceIte]
            exact hH'_eq_notU v hv b
          · dsimp only [H'']
            split_ifs with hw_eq
            · exact Finset.mem_union_right _ hz_mem_R'
            · exact hH'_U_z w hw
        have hphi_le := hH'_min H'' hH''_comp
        have hrow_u : multiRowSet H'' u = multiRowSet H u ∪ multiResidualSet D H' (i.val + 1) x := by
          ext w; simp [H'', mem_multiRowSet]
        have hrow_ne : ∀ v : V, v ≠ u → multiRowSet H'' v = multiRowSet H' v := by
          intro v hv; ext w; simp [H'', hv, mem_multiRowSet]
        unfold phiPsi at hphi_le
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hphi_le
        have hsum_eq :
            ∑ v ∈ Finset.univ.erase u, psiQ D k (multiRowSet H'' v) =
            ∑ v ∈ Finset.univ.erase u, psiQ D k (multiRowSet H' v) :=
          Finset.sum_congr rfl fun v hv => by rw [hrow_ne v (Finset.ne_of_mem_erase hv)]
        rw [hsum_eq, hrow_u] at hphi_le
        have hmin_u : psiQ D k (multiRowSet H' u) ≤
            psiQ D k (multiRowSet H u ∪ multiResidualSet D H' (i.val + 1) x) := by omega
        -- 4. Submodularity of `Ψ_k`!
        have hsubm := psiQ_submodular D k (multiResidualSet D H' (i.val + 1) x) (multiRowSet H u)
        rw [Finset.union_comm (multiResidualSet D H' (i.val + 1) x) (multiRowSet H u)] at hsubm
        omega
      -- Every slot `(i, x)` has `Ψ_k(R^{(i+1)}_x) ≤ Ψ_k((R')^{(i+1)}_x)` by `residual_interval_min`
      have hslot_mono : ∀ q : Fin (k - 1) × V,
          psiQ D k (multiResidualSet D H (q.1.val + 1) q.2) ≤
          psiQ D k (multiResidualSet D H' (q.1.val + 1) q.2) := by
        intro q
        have hsubR : multiResidualSet D H (q.1.val + 1) q.2 ⊆ multiResidualSet D H' (q.1.val + 1) q.2 := by
          intro y hy; rw [mem_multiResidualSet] at hy ⊢; exact fun w hw => hH_sub_H' w y (hy w hw)
        exact residual_interval_min hH'_ext hH_sub_H' hsat (q.1.val + 1) q.2
          (multiResidualSet D H' (q.1.val + 1) q.2) hsubR (Finset.Subset.refl _)
      -- Sum `hslot_le` over `p : ι` and `hslot_mono` over `q ∉ univ.image f`
      let imgF : Finset (Fin (k - 1) × V) := Finset.univ.image f
      have hsum_img :
          (∑ q ∈ imgF, psiQ D k (multiResidualSet D H (q.1.val + 1) q.2)) +
            (k - 1) * (∑ u ∈ U, psiQ D k (multiRowSet H' u)) ≤
          (∑ q ∈ imgF, psiQ D k (multiResidualSet D H' (q.1.val + 1) q.2)) +
            (k - 1) * (∑ u ∈ U, psiQ D k (multiRowSet H u)) := by
        have h1 := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset ι)) => hslot_le p
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
        have himg_eq : ∀ g : Fin (k - 1) × V → ℕ,
            ∑ p : ι, g (f p) = ∑ q ∈ imgF, g q := fun g =>
          (Finset.sum_image (f := g) (g := f) (fun a _ b _ hab => hf_inj hab)).symm
        have hU_eq : ∀ g : V → ℕ,
            ∑ p : ι, g p.1.1 = (k - 1) * ∑ u ∈ U, g u := by
          intro g
          rw [Fintype.sum_prod_type]
          have hinner : ∀ u : { u : V // u ∈ U },
              ∑ _r : Fin (k - 1), g u.1 = (k - 1) * g u.1 := by
            intro u; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          simp_rw [hinner, ← Finset.mul_sum]
          congr 1
          exact Finset.sum_coe_sort U g
        rw [himg_eq (fun q => psiQ D k (multiResidualSet D H (q.1.val + 1) q.2)),
            himg_eq (fun q => psiQ D k (multiResidualSet D H' (q.1.val + 1) q.2)),
            hU_eq (fun u => psiQ D k (multiRowSet H' u)),
            hU_eq (fun u => psiQ D k (multiRowSet H u))] at h1
        exact h1
      have hsum_rest :
          ∑ q ∈ Finset.univ \ imgF, psiQ D k (multiResidualSet D H (q.1.val + 1) q.2) ≤
          ∑ q ∈ Finset.univ \ imgF, psiQ D k (multiResidualSet D H' (q.1.val + 1) q.2) :=
        Finset.sum_le_sum fun q _ => hslot_mono q
      have hsplit_all : ∀ g : Fin (k - 1) × V → ℕ,
          (∑ q ∈ imgF, g q) + (∑ q ∈ Finset.univ \ imgF, g q) = ∑ q : Fin (k - 1) × V, g q := by
        intro g
        have hunion : imgF ∪ (Finset.univ \ imgF) = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ imgF)
        rw [← Finset.sum_union Finset.disjoint_sdiff, hunion]
      have htotal_slots :
          (∑ q : Fin (k - 1) × V, psiQ D k (multiResidualSet D H (q.1.val + 1) q.2)) +
            (k - 1) * (∑ u ∈ U, psiQ D k (multiRowSet H' u)) ≤
          (∑ q : Fin (k - 1) × V, psiQ D k (multiResidualSet D H' (q.1.val + 1) q.2)) +
            (k - 1) * (∑ u ∈ U, psiQ D k (multiRowSet H u)) := by
        have ha := hsplit_all (fun q => psiQ D k (multiResidualSet D H (q.1.val + 1) q.2))
        have hb := hsplit_all (fun q => psiQ D k (multiResidualSet D H' (q.1.val + 1) q.2))
        omega
      -- Convert `∑ q : Fin (k - 1) × V` to `∑ i ∈ Icc 1 (k - 1), phiResidual`
      have hconv_res : ∀ R : V → V → Prop,
          ∑ q : Fin (k - 1) × V, psiQ D k (multiResidualSet D R (q.1.val + 1) q.2) =
          ∑ i ∈ Finset.Icc 1 (k - 1), phiResidual D k R i := by
        intro R
        rw [Fintype.sum_prod_type]
        refine Finset.sum_bij (fun (i : Fin (k - 1)) _ => i.val + 1)
          (fun i _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun i₁ _ i₂ _ h => Fin.ext (by omega))
          (fun j hj => by
            simp only [Finset.mem_Icc] at hj
            exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
          (fun _ _ => rfl)
      rw [hconv_res H, hconv_res H'] at htotal_slots
      -- Relate `∑ u ∈ U, Ψ_k(H'_u)` and `∑ u ∈ U, Ψ_k(H_u)` to `phiPsi H'` and `phiPsi H`
      have hphi_split : ∀ R : V → V → Prop,
          phiPsi D k R =
            (∑ u ∈ U, psiQ D k (multiRowSet R u)) + (∑ v ∈ Finset.univ \ U, psiQ D k (multiRowSet R v)) := by
        intro R
        unfold phiPsi
        have hunion : U ∪ (Finset.univ \ U) = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ U)
        rw [← Finset.sum_union Finset.disjoint_sdiff, hunion]
      have hnotU_eq :
          ∑ v ∈ Finset.univ \ U, psiQ D k (multiRowSet H' v) =
          ∑ v ∈ Finset.univ \ U, psiQ D k (multiRowSet H v) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvn : v ∉ U := (Finset.mem_sdiff.mp hv).2
        have hrow : multiRowSet H' v = multiRowSet H v := by ext w; simp [mem_multiRowSet, hH'_eq_notU v hvn]
        rw [hrow]
      have hphiH := hphi_split H
      have hphiH' := hphi_split H'
      rw [hnotU_eq] at hphiH'
      have hmulH : (k - 1) * phiPsi D k H =
          (k - 1) * (∑ u ∈ U, psiQ D k (multiRowSet H u)) +
            (k - 1) * (∑ v ∈ Finset.univ \ U, psiQ D k (multiRowSet H v)) := by
        rw [hphiH, Nat.mul_add]
      have hmulH' : (k - 1) * phiPsi D k H' =
          (k - 1) * (∑ u ∈ U, psiQ D k (multiRowSet H' u)) +
            (k - 1) * (∑ v ∈ Finset.univ \ U, psiQ D k (multiRowSet H v)) := by
        rw [hphiH', Nat.mul_add]
      omega

theorem multiResidual_bcct {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (k : ℕ) :
    ∀ n : ℕ, ∀ H : V → V → Prop, nonAdjCount H = n →
      ClosedExt D k H → SaturatedExt D k H →
      ∑ i ∈ Finset.Icc 1 (k - 1), phiResidual D k H i ≤ (k - 1) * phiPsi D k H := by
  by_cases hk : 2 ≤ k
  · exact multiResidual_bcct_radius D k k hk (by omega)
  intro n H _ _ _
  simp [show k - 1 = 0 by omega]

/-! ### Part 5: Unconditional Closure of `PsiQNoStrictDrop (2 * k - 2) k` & All-`k` Corollaries -/

lemma psiQ_closedReachLe_lt_of_strictDrop {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} {k : ℕ}
    (hdrop : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → psiQ D k (closedOut D X) < psiQ D k X) :
    ∀ i : ℕ, 1 ≤ i → ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      psiQ D k (closedReachLe D i X) < psiQ D k X := by
  intro i
  induction i with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ X hXne hXuniv
    cases m with
    | zero =>
      rw [closedReachLe_one]
      exact hdrop X hXne hXuniv
    | succ m' =>
      have hstep1 : psiQ D k (closedOut D X) < psiQ D k X := hdrop X hXne hXuniv
      rw [← closedReachLe_closedOut]
      by_cases hXp_univ : closedOut D X = Finset.univ
      · rw [hXp_univ, closedReachLe_univ, psiQ_univ]
        omega
      · have hXp_ne : (closedOut D X).Nonempty := hXne.mono Finset.subset_union_left
        exact lt_trans (ih (by omega) (closedOut D X) hXp_ne hXp_univ) hstep1

/-- **UNCONDITIONAL ALL-`k` CLOSURE OF `PsiQNoStrictDrop (2 * k - 2) k` (`k ≥ 2`):**
    No `(2k - 2)`-free digraph on `m ≥ 2` vertices satisfies `Ψ_k(X⁺) < Ψ_k(X)` on every
    nonempty proper subset `X`. -/
theorem psiQNoStrictDrop_twoKSubTwoFree {k : ℕ} (hk : 2 ≤ k) :
    PsiQNoStrictDrop (2 * k - 2) k := by
  classical
  intro m hm2 D hfq hdrop
  -- Choose a `ClosedExt D k H` minimizing `phiPsi D k H`
  let decRel : (Fin m → Fin m → Bool) → (Fin m → Fin m → Prop) := fun B a b => B a b = true
  let cands : Finset (Fin m → Fin m → Bool) := Finset.univ.filter fun B => ClosedExt D k (decRel B)
  let H0 : Fin m → Fin m → Prop := fun u v => v ∈ closedReachLe D (k - 1) {u}
  let B0 : Fin m → Fin m → Bool := fun a b => decide (H0 a b)
  have hB0_eq : decRel B0 = H0 := by funext a b; simp [decRel, B0]
  have hcands_ne : cands.Nonempty :=
    ⟨B0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hB0_eq ▸ closedExt_base_of_twoKSubTwoFree hk hfq⟩⟩
  obtain ⟨Bmin, hBmin_mem, hBmin_le⟩ :=
    Finset.exists_min_image cands (fun B => phiPsi D k (decRel B)) hcands_ne
  set H : Fin m → Fin m → Prop := decRel Bmin
  have hH_ext : ClosedExt D k H := (Finset.mem_filter.mp hBmin_mem).2
  have hH_min : ∀ H' : Fin m → Fin m → Prop, ClosedExt D k H' → phiPsi D k H ≤ phiPsi D k H' := by
    intro H' h'
    let B' : Fin m → Fin m → Bool := fun a b => decide (H' a b)
    have hB'_eq : decRel B' = H' := by funext a b; simp [decRel, B']
    have hmem' : B' ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'_eq ▸ h'⟩
    simpa [H, hB'_eq] using hBmin_le B' hmem'
  -- Minimizer `H` is saturated!
  have hsat : SaturatedExt D k H := by
    intro u S hS
    let H' : Fin m → Fin m → Prop := fun a b => H a b ∨ (a = u ∧ b ∈ S)
    have hH'_ext : ClosedExt D k H' :=
      ⟨fun v => Or.inl (hH_ext.refl v),
       fun a b hab => Or.inl (hH_ext.contains_reach a b hab),
       fun a b hab hba => by
         rcases hab with h1 | ⟨rfl, hbS⟩ <;> rcases hba with h2 | ⟨rfl, haS⟩
         · exact hH_ext.oriented a b h1 h2
         · exact absurd h1 (hS a haS)
         · exact absurd h2 (hS b hbS)
         · rfl⟩
    have hphi_le := hH_min H' hH'_ext
    have hrow_u : multiRowSet H' u = multiRowSet H u ∪ S := by ext w; simp [H', mem_multiRowSet]
    have hrow_ne : ∀ v : Fin m, v ≠ u → multiRowSet H' v = multiRowSet H v := by
      intro v hv; ext w; simp [H', hv, mem_multiRowSet]
    unfold phiPsi at hphi_le
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hphi_le
    have hsum_eq :
        ∑ v ∈ Finset.univ.erase u, psiQ D k (multiRowSet H' v) =
        ∑ v ∈ Finset.univ.erase u, psiQ D k (multiRowSet H v) :=
      Finset.sum_congr rfl fun v hv => by rw [hrow_ne v (Finset.ne_of_mem_erase hv)]
    rw [hsum_eq, hrow_u] at hphi_le
    omega
  -- Every vertex `v` has an in-neighbor `u ≠ v` in `D` (from `hdrop` on `univ.erase v`).
  have hex_in : ∀ v : Fin m, ∃ u : Fin m, u ≠ v ∧ D u v := by
    intro v
    let X := (Finset.univ : Finset (Fin m)).erase v
    have hXne : X.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin]
      omega
    have hXuniv : X ≠ Finset.univ := fun heq => by
      have : v ∈ X := heq ▸ Finset.mem_univ v
      exact (Finset.notMem_erase v Finset.univ) this
    have hlt := hdrop X hXne hXuniv
    have hne_out : closedOut D X ≠ X := fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt
    have hv_mem : v ∈ closedOut D X := by
      by_contra hv_not
      apply hne_out
      refine Finset.Subset.antisymm (fun w hw => ?_) Finset.subset_union_left
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
      rintro rfl; exact hv_not hw
    rcases Finset.mem_union.mp hv_mem with hvX | hvOut
    · exact absurd hvX (Finset.notMem_erase v Finset.univ)
    · simp only [outImage, Finset.mem_filter, Finset.mem_univ, true_and] at hvOut
      obtain ⟨u, huX, huv⟩ := hvOut
      exact ⟨u, Finset.ne_of_mem_erase huX, huv⟩
  -- For every `i ∈ Icc 1 (k - 1)`, `phiPsi H < phiResidual H i`!
  have hstrict_i : ∀ i ∈ Finset.Icc 1 (k - 1), phiPsi D k H < phiResidual D k H i := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi2 : i ≤ k - 1 := (Finset.mem_Icc.mp hi).2
    let Ei : Fin m → Fin m → Prop := fun u v => v ∈ closedReachLe D i (multiResidualSet D H i u)
    have hEi_ext : ClosedExt D k Ei := residual_expand_closedExt hH_ext hi1 hi2
    have hle_Ei : phiPsi D k H ≤ phiPsi D k Ei := hH_min Ei hEi_ext
    have hrow_Ei : ∀ v : Fin m, multiRowSet Ei v = closedReachLe D i (multiResidualSet D H i v) := by
      intro v; ext w; simp [Ei, mem_multiRowSet]
    have hlt_Ei : phiPsi D k Ei < phiResidual D k H i := by
      unfold phiPsi phiResidual
      simp_rw [hrow_Ei]
      refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun v _ => ?_
      have hRne : (multiResidualSet D H i v).Nonempty := ⟨v, self_mem_multiResidualSet hH_ext hi2 v⟩
      have hRuniv : multiResidualSet D H i v ≠ Finset.univ := by
        obtain ⟨u, huv_ne, huv⟩ := hex_in v
        intro heq
        have hu_mem : u ∈ multiResidualSet D H i v := heq ▸ Finset.mem_univ u
        have hHvu : H v u :=
          (mem_multiResidualSet.mp hu_mem) v (mem_closedReachLe_singleton_iff.mpr (Or.inl rfl))
        have hHuv : H u v := hH_ext.contains_reach u v
          (mem_closedReachLe_singleton_iff.mpr (Or.inr ⟨1, le_rfl, by omega, ⟨v, huv, rfl⟩⟩))
        exact huv_ne (hH_ext.oriented u v hHuv hHvu)
      exact psiQ_closedReachLe_lt_of_strictDrop hdrop i hi1 (multiResidualSet D H i v) hRne hRuniv
    omega
  -- Sum `hstrict_i` over `Icc 1 (k - 1)` and contradict `multiResidual_bcct`!
  have hIne : (Finset.Icc 1 (k - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hsum_lt :
      ∑ _i ∈ Finset.Icc 1 (k - 1), phiPsi D k H <
      ∑ i ∈ Finset.Icc 1 (k - 1), phiResidual D k H i :=
    Finset.sum_lt_sum_of_nonempty hIne hstrict_i
  rw [Finset.sum_const, show (Finset.Icc 1 (k - 1)).card = k - 1 by simp, smul_eq_mul] at hsum_lt
  have hbcct := multiResidual_bcct D k (nonAdjCount H) H rfl hH_ext hsat
  omega

/-- **UNCONDITIONAL ALL-`k` `(2k - 2)`-FREE `k`-FOLD SEYMOUR THEOREM (`k ≥ 2`):**
    For EVERY `k ≥ 2` and EVERY finite nonempty `(2k - 2)`-free digraph `D`:
    `∃ v, k * |N₁⁺(v)| ≤ |R_{≤k}(v)|`!
    - `k = 2` (`2`-free): Seymour's Second Neighborhood Conjecture.
    - `k = 3` (`4`-free): `∃ v, |N⁺⁺(v) ∪ N⁺⁺⁺(v)| ≥ 2 |N⁺(v)|` on every 4-free digraph! -/
theorem kFoldSeymour_of_twoKSubTwoFree {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {D : Fin m → Fin m → Prop} (hfq : IsQFree D (2 * k - 2)) :
    KFoldSeymour k D :=
  kFoldSeymour_of_psiQNoStrictDrop (by omega) hk (psiQNoStrictDrop_twoKSubTwoFree hk) m hm D hfq

/-- **UNCONDITIONAL REAL-WEIGHTED ALL-`k` `(2k - 2)`-FREE `k`-FOLD SEYMOUR (`k ≥ 2`):**
    For EVERY `k ≥ 2`, EVERY `(2k - 2)`-free digraph `D`, and EVERY `w : Fin m → ℝ_{≥0}`,
    `∃ v, k * outLoad D w v ≤ reachLeLoad D k w v`! -/
theorem kFoldSeymour_realWeighted_of_twoKSubTwoFree {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {D : Fin m → Fin m → Prop} [DecidableRel D] (hfq : IsQFree D (2 * k - 2))
    (w : Fin m → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ v : Fin m, (k : ℝ) * outLoad D w v ≤ reachLeLoad D k w v := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact kFoldSeymour_realWeighted_of_unweighted
    (fun m' hm' D' hfq' => kFoldSeymour_of_twoKSubTwoFree hk hm' hfq')
    hfq hw

/-- **Order Lower Bound for `(2k - 2)`-Free Digraphs (`k ≥ 2`):**
    Every `(2k - 2)`-free digraph on `m ≥ 1` vertices with minimum outdegree `r` satisfies
    `k * r + 1 ≤ m` (e.g., at `k = 3`: every 4-free digraph has `3 * r + 1 ≤ m`). -/
theorem order_ge_of_twoKSubTwoFree {k m r : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {D : Fin m → Fin m → Prop} (hfq : IsQFree D (2 * k - 2))
    (hdeg : ∀ v : Fin m, r ≤ (outImage D {v}).card) :
    k * r + 1 ≤ m := by
  classical
  obtain ⟨v, hv⟩ := kFoldSeymour_of_twoKSubTwoFree hk hm hfq
  have hnotself : v ∉ reachLe D k v := by
    intro hmem
    simp only [reachLe, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨l, hl1, hl2, hw⟩ := hmem
    exact hfq l hl1 (by omega) v hw
  have hsub : reachLe D k v ⊆ (Finset.univ : Finset (Fin m)).erase v :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ _, hnotself⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
  have hr := Nat.mul_le_mul_left k (hdeg v)
  omega

end

end LeanCH.DirectCapstone
