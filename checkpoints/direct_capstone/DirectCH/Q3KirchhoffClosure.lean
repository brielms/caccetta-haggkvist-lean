import checkpoints.direct_capstone.DirectCH.Q3ArcHeadClosure

/-! # Prime Minimal Core, Weighted SNC, & Kirchhoff Superlevel / Dirichlet Closure for Full `CH(3)`

Strengthens the single open leaf of full literal `CH(3)` (`Q3ArcHeadClosure.lean`) by proving
unconditionally on EVERY `ShiftCore D w` (`0` `sorry`, exact `[propext, Classical.choice, Quot.sound]`):
1. **`exists_weighted_seymour_vertex`:** Full real-weighted Seymour's Second Neighborhood Theorem on
   every finite nonempty `2`-free digraph (via `OAI.SeymourSecondNeighborhood.exists_goodVertex` and
   an explicit integer blowup `Σ v, Fin (⌊M * w v⌋₊ + 1)`).
2. **`shiftCore_stronglyConnected` & `shiftCore_isPrime`:** Every `ShiftCore D w` is automatically
   **strongly connected** and **prime** (admits NO nontrivial module `2 ≤ |M| < |V|`), ruling out
   all composite/modular obstructions structurally.
3. **`shiftCore_exists_deficit_le_neg_one`:** Every `ShiftCore D w` has a vertex `v₀` with
   `D(v₀) := w(inN v₀) - w(outN v₀) ≤ -1` (so no `ShiftCore` can ever be weighted-Eulerian!).
4. **`exists_kirchhoff_potential`:** Every `ShiftCore D w` admits a strictly positive nonconstant
   Kirchhoff potential `g : V → ℝ` solving `w(outN j) * g j = ∑_{i ∈ inN j} w i * g i` everywhere.
5. **`kirchhoff_superlevel_flux_pos`:** Every Kirchhoff superlevel set `S_τ := {j | τ < g j}`
   (`g_min ≤ τ < g_max`) has **strictly positive net in-flux** `0 < ∑_{j ∈ S_τ} w j * D j` (4-line
   circulation cut proof, zero logs!).
6. **`kirchhoff_monotone_rhs_pos` & `kirchhoff_dirichlet_energy`:** Every nondecreasing nonconstant
   `φ ∘ g` has `0 < ∑ w j * φ (g j) * D j`, and at `φ(t) = t^2` we have the exact arcwise
   Dirichlet energy identity `∑ w j * (g j)^2 * D j = ∑_{i→j} w i * w j * (g j - g i)^2 > 0`.
7. **`literal_CH3_of_prime_kirchhoff_arc_primal`:** Master reduction of **full literal `CH(3)`**
   (`n ≤ 3 * r`, all `r`) to exhibiting ANY nonnegative `γ` (in particular, along a 1D Kirchhoff
   ray `g^p`, `(g - τ)_+`, or two-level superlevel cut `1 + α ((W / w(S_τ)) 1_{S_τ} - 1)`) on a
   **prime, strongly connected, non-Eulerian, maximal `3`-free `ShiftCore D w`**.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.Q3KirchhoffClosure

open Finset
open scoped Classical
open LeanCH.DirectCapstone
open LeanCH.DirectCapstone.ResidualFlow
open LeanCH.DirectCapstone.Q3ClosureCore
open LeanCH.DirectCapstone.Q3ArcHeadClosure

noncomputable section

/-! ## Section 1: Real-Weighted Seymour's Second Neighborhood Theorem (via Integer Blowup) -/

section WeightedSNC

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Weighted Seymour's Second Neighborhood Theorem:**
On every finite nonempty `2`-free (oriented) digraph `(V, D)` with strictly positive real vertex
weights `w : V → ℝ`, there exists a vertex `v : V` with `w(outN D v) ≤ w(secondOutN D v)`. -/
theorem exists_weighted_seymour_vertex [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    ∃ v : V, (∑ u ∈ outN D v, w u) ≤ ∑ u ∈ secondOutN D v, w u := by
  by_contra hnone
  push Not at hnone
  have hdiff_pos : ∀ v : V, 0 < (∑ u ∈ outN D v, w u) - ∑ u ∈ secondOutN D v, w u :=
    fun v => sub_pos.mpr (hnone v)
  obtain ⟨vMin, _, hvMin⟩ := exists_min_image univ
    (fun v : V => (∑ u ∈ outN D v, w u) - ∑ u ∈ secondOutN D v, w u) univ_nonempty
  let δ : ℝ := (∑ u ∈ outN D vMin, w u) - ∑ u ∈ secondOutN D vMin, w u
  have hδ : 0 < δ := hdiff_pos vMin
  let N : ℕ := Fintype.card V
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((N : ℝ) / δ)
  let M : ℕ := max 1 M0
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 1 ≤ M := le_max_left 1 M0
    exact_mod_cast (by omega : 0 < M)
  have hM_gt : (N : ℝ) / δ < (M : ℝ) := lt_of_lt_of_le hM0 (by exact_mod_cast le_max_right 1 M0)
  have hNM_lt : (N : ℝ) / (M : ℝ) < δ := by
    rw [div_lt_iff₀ hM_pos]
    have h1 := (div_lt_iff₀ hδ).mp hM_gt
    linarith
  -- Integer blowup sizes `a v := ⌊M * w v⌋₊ + 1 ≥ 1`:
  let a : V → ℕ := fun v => Nat.floor ((M : ℝ) * w v) + 1
  have ha_pos : ∀ v : V, 0 < a v := fun v => Nat.succ_pos _
  have ha_lo : ∀ v : V, (M : ℝ) * w v < (a v : ℝ) := fun v => by
    have h1 := Nat.lt_floor_add_one ((M : ℝ) * w v)
    simpa [a] using h1
  have ha_hi : ∀ v : V, (a v : ℝ) ≤ (M : ℝ) * w v + 1 := fun v => by
    have hnn : 0 ≤ (M : ℝ) * w v := mul_nonneg hM_pos.le (hw v).le
    have h1 := Nat.floor_le hnn
    have hcast : (a v : ℝ) = (Nat.floor ((M : ℝ) * w v) : ℝ) + 1 := by simp [a]
    linarith
  -- Strict integer inequality `∑_{secondOutN v} a < ∑_{outN v} a` at EVERY vertex `v`:
  have hint_lt : ∀ v : V, (∑ u ∈ secondOutN D v, a u) < ∑ u ∈ outN D v, a u := fun v => by
    have hR : ((∑ u ∈ secondOutN D v, a u : ℕ) : ℝ) < ((∑ u ∈ outN D v, a u : ℕ) : ℝ) := by
      simp only [Nat.cast_sum]
      have h1 : ∑ u ∈ secondOutN D v, (a u : ℝ) ≤
          (M : ℝ) * (∑ u ∈ secondOutN D v, w u) + (N : ℝ) := by
        calc ∑ u ∈ secondOutN D v, (a u : ℝ)
            ≤ ∑ u ∈ secondOutN D v, ((M : ℝ) * w u + 1) := sum_le_sum fun u _ => ha_hi u
          _ = (M : ℝ) * (∑ u ∈ secondOutN D v, w u) + ((secondOutN D v).card : ℝ) := by
              rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (M : ℝ) * (∑ u ∈ secondOutN D v, w u) + (N : ℝ) := by
              have hcard : (secondOutN D v).card ≤ N := card_le_univ _
              have hcardR : ((secondOutN D v).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
              linarith
      have h2 : (M : ℝ) * (∑ u ∈ outN D v, w u) ≤ ∑ u ∈ outN D v, (a u : ℝ) := by
        rw [mul_sum]
        exact sum_le_sum fun u _ => (ha_lo u).le
      have h3 : δ ≤ (∑ u ∈ outN D v, w u) - ∑ u ∈ secondOutN D v, w u := hvMin v (mem_univ v)
      have h4 : (N : ℝ) < (M : ℝ) * δ := by
        have := (div_lt_iff₀ hM_pos).mp hNM_lt
        linarith
      nlinarith
    exact_mod_cast hR
  -- Construct oriented blowup digraph `DB` on `W := Σ v : V, Fin (a v)`:
  let W := Σ v : V, Fin (a v)
  have : Nonempty W := ⟨⟨Classical.arbitrary V, ⟨0, ha_pos _⟩⟩⟩
  let DB : W → W → Prop := fun x y => D x.1 y.1
  have hirr : ∀ v : V, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ u v : V, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hori : OAI.SeymourSecondNeighborhood.IsOriented DB :=
    ⟨fun x => hirr x.1, fun {_ _} h => hasym _ _ h⟩
  obtain ⟨x, hx⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex DB hori
  let v : V := x.1
  -- Exact card of `firstNeighbors DB x`:
  have h1_eq : OAI.SeymourSecondNeighborhood.firstNeighbors DB x =
      (outN D v).sigma (fun u => (univ : Finset (Fin (a u)))) := by
    ext ⟨u, j⟩
    rw [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, Finset.mem_sigma, mem_outN]
    simp [DB, v]
  have h1_card : (OAI.SeymourSecondNeighborhood.firstNeighbors DB x).card =
      ∑ u ∈ outN D v, a u := by
    rw [h1_eq, card_sigma]
    refine sum_congr rfl fun u _ => by simp
  -- Upper bound on `secondNeighbors DB x`:
  have h2_sub : OAI.SeymourSecondNeighborhood.secondNeighbors DB x ⊆
      (secondOutN D v).sigma (fun u => (univ : Finset (Fin (a u)))) := by
    intro y hy
    obtain ⟨_, hnot, z, hxz, hzy⟩ := OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp hy
    refine mem_sigma.mpr ⟨mem_secondOutN.mpr ⟨?_, hnot, z.1, hxz, hzy⟩, mem_univ _⟩
    rintro hveq
    exact hasym v z.1 hxz (hveq ▸ hzy)
  have h2_card : (OAI.SeymourSecondNeighborhood.secondNeighbors DB x).card ≤
      ∑ u ∈ secondOutN D v, a u := by
    refine (card_le_card h2_sub).trans ?_
    rw [card_sigma]
    exact le_of_eq (sum_congr rfl fun u _ => by simp)
  dsimp only [OAI.SeymourSecondNeighborhood.GoodVertex] at hx
  have hlt_v := hint_lt v
  omega

end WeightedSNC

/-! ## Section 2: `ShiftCore` is Strongly Connected, Prime, and Non-Eulerian -/

section ShiftCoreStructure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every `ShiftCore D w` is strongly connected! -/
theorem shiftCore_stronglyConnected {D : V → V → Prop} [DecidableRel D] {w : V → ℝ}
    (C : ShiftCore D w) : IsStronglyConnected D := by
  intro a b
  let R : Finset V := univ.filter fun x => ∃ k : ℕ, hasWalk D k a x
  have haR : a ∈ R := mem_filter.mpr ⟨mem_univ _, 0, rfl⟩
  have hRne : R.Nonempty := ⟨a, haR⟩
  have hRclosed : ∀ x ∈ R, outN D x ⊆ R := by
    intro x hx y hy
    obtain ⟨_, k, hwalk⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _, k + 1, ?_⟩
    have hconcat : ∀ (m : ℕ) (u p q : V), hasWalk D m u p → D p q → hasWalk D (m + 1) u q := by
      intro m; induction m with
      | zero => intro u p q h0 hpq; subst h0; exact ⟨q, hpq, rfl⟩
      | succ m ih => intro u p q ⟨z, huz, hzp⟩ hpq; exact ⟨z, huz, ih z p q hzp hpq⟩
    exact hconcat k a x y hwalk (mem_outN.mp hy)
  by_contra hnot
  have hRlt : R ⊂ univ := ⟨subset_univ _, fun h => hnot (mem_filter.mp (h (mem_univ b))).2⟩
  obtain ⟨v, hvR, hv_le⟩ := C.hsub R hRne hRlt w fun x _ => C.hw_pos x
  have hinter : outN D v ∩ R = outN D v := inter_eq_left.mpr (hRclosed v hvR)
  rw [hinter] at hv_le
  have hRleW : ∑ x ∈ R, w x ≤ ∑ x : V, w x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ R) fun x _ _ => (C.hw_pos x).le
  linarith [C.heq v]

/-- A subset `M : Finset V` is a module (homogeneous set) of `D` if every vertex outside `M`
has uniform adjacency to and from `M`. -/
def IsModule (D : V → V → Prop) (M : Finset V) : Prop :=
  ∀ x ∉ M, ∀ u ∈ M, ∀ v ∈ M, (D x u ↔ D x v) ∧ (D u x ↔ D v x)

/-- **Prime `ShiftCore` Theorem:**
Every `ShiftCore D w` is **prime** (admits NO nontrivial module `M` with `2 ≤ M.card < card V`)!
Proved directly from `C.hsub` applied to `M` and to `(univ \ M) ∪ {u₀}`! -/
theorem shiftCore_isPrime {D : V → V → Prop} [DecidableRel D] {w : V → ℝ}
    (C : ShiftCore D w) {M : Finset V} (hmod : IsModule D M)
    (hge2 : 2 ≤ M.card) (hlt : M.card < Fintype.card V) : False := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hirr : ∀ v : V, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hMne : M.Nonempty := card_pos.mp (by omega)
  have hMlt : M ⊂ univ := ⟨subset_univ _, fun h => by
    have hcard : Fintype.card V ≤ M.card := by simpa using card_le_card h
    omega⟩
  have ⟨u0, hu0M⟩ := hMne
  obtain ⟨u1, hu1M, hu1_ne⟩ : ∃ u1 ∈ M, u1 ≠ u0 := by
    have hne_er : (M.erase u0).Nonempty := by
      rw [← card_pos, card_erase_of_mem hu0M]; omega
    obtain ⟨u1, hu1⟩ := hne_er
    exact ⟨u1, (mem_erase.mp hu1).2, (mem_erase.mp hu1).1⟩
  -- Pick `v ∈ M` witnessing `C.hsub M` for `w`:
  obtain ⟨v, hvM, hv_le⟩ := C.hsub M hMne hMlt w fun u _ => C.hw_pos u
  -- Contract `M` onto representative `u0`: `S := insert u0 (univ \ M) ⊂ univ`!
  let S : Finset V := insert u0 (univ \ M)
  have hu0_not_sdiff : u0 ∉ univ \ M := fun h => (mem_sdiff.mp h).2 hu0M
  have hSne : S.Nonempty := ⟨u0, mem_insert_self _ _⟩
  have hSlt : S ⊂ univ := ⟨subset_univ _, fun h => by
    have hu1S : u1 ∈ S := h (mem_univ u1)
    rcases mem_insert.mp hu1S with rfl | hsd
    · exact hu1_ne rfl
    · exact (mem_sdiff.mp hsd).2 hu1M⟩
  let WM : ℝ := ∑ u ∈ M, w u
  have hWM_pos : 0 < WM := sum_pos (fun u _ => C.hw_pos u) hMne
  let y : V → ℝ := fun x => if x = u0 then WM else w x
  have hy_pos : ∀ x ∈ S, 0 < y x := fun x _ => by
    dsimp only [y]; split_ifs; exacts [hWM_pos, C.hw_pos x]
  have hy_tot : ∑ x ∈ S, y x = ∑ x : V, w x := by
    rw [sum_insert hu0_not_sdiff]
    have h1 : y u0 = WM := by simp [y]
    have h2 : ∑ x ∈ univ \ M, y x = ∑ x ∈ univ \ M, w x := by
      refine sum_congr rfl fun x hx => ?_
      have hne : x ≠ u0 := fun h => (mem_sdiff.mp hx).2 (h ▸ hu0M)
      simp [y, hne]
    rw [h1, h2, add_comm]
    exact sum_sdiff (subset_univ M)
  obtain ⟨z, hzS, hz_le⟩ := C.hsub S hSne hSlt y hy_pos
  rw [hy_tot] at hz_le
  rcases mem_insert.mp hzS with hzeq | hz_sd
  · -- Case `z = u0`: `outN D u0 ∩ S = outN D v \ M`!
    rw [hzeq] at hz_le
    have hout_eq : outN D u0 ∩ S = outN D v \ M := by
      ext x
      simp only [mem_inter, mem_outN, mem_insert, mem_sdiff, mem_univ, true_and, S]
      constructor
      · rintro ⟨hu0x, rfl | hxM⟩
        · exact (hirr x hu0x).elim
        · exact ⟨(hmod x hxM u0 hu0M v hvM).2.mp hu0x, hxM⟩
      · rintro ⟨hvx, hxM⟩
        exact ⟨(hmod x hxM u0 hu0M v hvM).2.mpr hvx, Or.inr hxM⟩
    have hy_out : ∑ x ∈ outN D u0 ∩ S, y x = ∑ x ∈ outN D v \ M, w x := by
      rw [hout_eq]
      refine sum_congr rfl fun x hx => ?_
      have hne : x ≠ u0 := fun h => (mem_sdiff.mp hx).2 (h ▸ hu0M)
      simp [y, hne]
    have hsplit_v : (∑ x ∈ outN D v \ M, w x) + (∑ x ∈ outN D v ∩ M, w x) = ∑ x ∈ outN D v, w x := by
      rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
    have hyu0 : y u0 = WM := by simp [y]
    rw [hyu0, hy_out] at hz_le
    linarith [C.heq v]
  · -- Case `z ∈ univ \ M`: `y z = w z` and `∑_{outN D z ∩ S} y = ∑_{outN D z} w`!
    have hzM : z ∉ M := (mem_sdiff.mp hz_sd).2
    have hzne : z ≠ u0 := fun h => hzM (h ▸ hu0M)
    have hyz : y z = w z := by simp [y, hzne]
    have hy_out : ∑ x ∈ outN D z ∩ S, y x = ∑ x ∈ outN D z, w x := by
      have hsplit_z : (∑ x ∈ outN D z \ M, w x) + (∑ x ∈ outN D z ∩ M, w x) = ∑ x ∈ outN D z, w x := by
        rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
      rw [← hsplit_z]
      by_cases hzu0 : D z u0
      · have hMsub : outN D z ∩ M = M := inter_eq_right.mpr fun u hu =>
          mem_outN.mpr ((hmod z hzM u0 hu0M u hu).1.mp hzu0)
        have hSsplit : outN D z ∩ S = insert u0 (outN D z \ M) := by
          ext x
          simp only [mem_inter, mem_outN, mem_insert, mem_sdiff, mem_univ, true_and, S]
          constructor
          · rintro ⟨hzx, rfl | hxM⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hzx, hxM⟩
          · rintro (rfl | ⟨hzx, hxM⟩)
            · exact ⟨hzu0, Or.inl rfl⟩
            · exact ⟨hzx, Or.inr hxM⟩
        have hu0_not : u0 ∉ outN D z \ M := fun h => (mem_sdiff.mp h).2 hu0M
        rw [hSsplit, sum_insert hu0_not, hMsub]
        have hyu0 : y u0 = WM := by simp [y]
        have hrest : ∑ x ∈ outN D z \ M, y x = ∑ x ∈ outN D z \ M, w x := by
          refine sum_congr rfl fun x hx => ?_
          have hne : x ≠ u0 := fun h => (mem_sdiff.mp hx).2 (h ▸ hu0M)
          simp [y, hne]
        rw [hyu0, hrest, add_comm]
      · have hMempty : outN D z ∩ M = ∅ := by
          ext u; simp only [mem_inter, mem_outN, notMem_empty, iff_false, not_and]
          intro hzu huM; exact hzu0 ((hmod z hzM u0 hu0M u huM).1.mpr hzu)
        have hSsplit : outN D z ∩ S = outN D z \ M := by
          ext x
          simp only [mem_inter, mem_outN, mem_insert, mem_sdiff, mem_univ, true_and, S]
          constructor
          · rintro ⟨hzx, rfl | hxM⟩
            · exact (hzu0 hzx).elim
            · exact ⟨hzx, hxM⟩
          · rintro ⟨hzx, hxM⟩
            exact ⟨hzx, Or.inr hxM⟩
        rw [hSsplit, hMempty, sum_empty, add_zero]
        refine sum_congr rfl fun x hx => ?_
        have hne : x ≠ u0 := fun h => (mem_sdiff.mp hx).2 (h ▸ hu0M)
        simp [y, hne]
    rw [hyz, hy_out] at hz_le
    linarith [C.heq z]

/-- **Non-Eulerian `ShiftCore` Theorem (from Weighted SNC):**
Every `ShiftCore D w` contains a vertex `v₀` with `D(v₀) := w(inN D v₀) - w(outN D v₀) ≤ -1`! -/
theorem shiftCore_exists_deficit_le_neg_one [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) :
    ∃ v0 : V, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1 := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  obtain ⟨v0, hv0⟩ := exists_weighted_seymour_vertex hf2 C.hw_pos
  refine ⟨v0, ?_⟩
  have hgap_eq : gapN D v0 = secondOutN D v0 := gapN_eq_secondOutN C.hB v0
  rw [← hgap_eq] at hv0
  have h4 := four_way_sum hf2 w v0
  have heq := C.heq v0
  linarith

end ShiftCoreStructure

/-! ## Section 3: Kirchhoff Potential, Superlevel Cut Positivity, & Exact Dirichlet Energy -/

section KirchhoffPotential

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Kirchhoff circulation potential structure: `g > 0` solving `w(outN j) * g j = ∑_{i ∈ inN j} w i * g i`. -/
structure KirchhoffPotential (D : V → V → Prop) [DecidableRel D] (w g : V → ℝ) : Prop where
  pos : ∀ v : V, 0 < g v
  eq : ∀ j : V, (∑ k ∈ outN D j, w k) * g j = ∑ i ∈ inN D j, w i * g i

/-- **Existence & Nonconstancy of Kirchhoff Potential on Every `ShiftCore D w`:**
Using strong connectivity + weighted SNC (`∃ v₀, D(v₀) ≤ -1`), every `ShiftCore D w` admits a
strictly positive Kirchhoff potential `g` that is strictly nonconstant (`∃ u v, g u < g v`). -/
theorem exists_kirchhoff_potential [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) :
    ∃ g : V → ℝ, KirchhoffPotential D w g ∧ ∃ u v : V, g u < g v := by
  have hsc : IsStronglyConnected D := shiftCore_stronglyConnected C
  have hwO_pos : ∀ i : V, 0 < ∑ j ∈ outN D i, w j := fun i => by
    have hOne : (outN D i).Nonempty := by
      by_contra hempty
      have heqi := C.heq i
      rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty, mul_zero, add_zero] at heqi
      have hle : w i ≤ ∑ v : V, w v := single_le_sum (fun v _ => (C.hw_pos v).le) (mem_univ i)
      linarith
    exact sum_pos (fun j _ => C.hw_pos j) hOne
  -- Transition matrix `P i j = (if D i j then w j / w(outN i) else 0)`:
  let P : V → V → ℝ := fun i j => if D i j then w j / (∑ k ∈ outN D i, w k) else 0
  have hP_nn : ∀ i j, 0 ≤ P i j := fun i j => by
    dsimp only [P]; split_ifs
    · exact div_nonneg (C.hw_pos j).le (hwO_pos i).le
    · exact le_rfl
  have hP_row : ∀ i, ∑ j : V, P i j = 1 := fun i => by
    dsimp only [P]
    rw [← sum_filter, show univ.filter (D i) = outN D i from rfl, ← sum_div]
    exact div_self (hwO_pos i).ne'
  let Q : V → V → ℝ := fun i j => P i j - if i = j then 1 else 0
  have hno_bad : ¬ ∃ y ∈ LeanCH.BR.FiniteDual.simplex (V := V),
      ∀ u : V, LeanCH.BR.FiniteDual.row Q y u < 0 := by
    rintro ⟨y, _, hy⟩
    obtain ⟨uMin, _, hmin⟩ := exists_min_image univ y univ_nonempty
    have hge : 0 ≤ LeanCH.BR.FiniteDual.row Q y uMin := by
      unfold LeanCH.BR.FiniteDual.row Q
      simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
      have hle : y uMin ≤ ∑ v : V, P uMin v * y v := by
        calc y uMin = (∑ v : V, P uMin v) * y uMin := by rw [hP_row uMin, one_mul]
          _ = ∑ v : V, P uMin v * y uMin := sum_mul _ _ _
          _ ≤ ∑ v : V, P uMin v * y v := sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (hmin v (mem_univ v)) (hP_nn uMin v)
      linarith
    linarith [hy uMin]
  obtain ⟨π, ⟨hπ_nn, hπ_sum⟩, hcol_nn⟩ := LeanCH.BR.FiniteDual.fair_of_no_bad Q hno_bad
  have hcol_eq : ∀ j : V, LeanCH.BR.FiniteDual.col Q π j = (∑ i : V, π i * P i j) - π j := fun j => by
    unfold LeanCH.BR.FiniteDual.col Q
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  have hsum_col : ∑ j : V, LeanCH.BR.FiniteDual.col Q π j = 0 := by
    simp_rw [hcol_eq, sum_sub_distrib, hπ_sum]
    rw [sum_comm]
    simp_rw [← mul_sum, hP_row, mul_one, hπ_sum, sub_self]
  have hπ_stat : ∀ j : V, ∑ i : V, π i * P i j = π j := fun j => by
    have h0 : LeanCH.BR.FiniteDual.col Q π j = 0 :=
      (sum_eq_zero_iff_of_nonneg fun k _ => hcol_nn k).mp hsum_col j (mem_univ j)
    rw [hcol_eq] at h0; linarith
  -- Strong connectivity forces `0 < π v` everywhere:
  have hstep_pos : ∀ {x y : V}, 0 < π x → D x y → 0 < π y := fun {x y} hx hxy => by
    rw [← hπ_stat y]
    have hPpos : 0 < P x y := by
      dsimp only [P]; simp only [hxy, ↓reduceIte]; exact div_pos (C.hw_pos y) (hwO_pos x)
    exact lt_of_lt_of_le (mul_pos hx hPpos)
      (single_le_sum (fun i _ => mul_nonneg (hπ_nn i) (hP_nn i y)) (mem_univ x))
  have hπ_pos : ∀ v : V, 0 < π v := fun v => by
    obtain ⟨u0, hu0⟩ : ∃ u0 : V, 0 < π u0 := by
      by_contra! h0
      have hle : ∑ u : V, π u ≤ 0 := sum_nonpos fun u _ => h0 u
      linarith
    obtain ⟨k, hwalk⟩ := hsc u0 v
    have hprop : ∀ {m : ℕ} {x y : V}, hasWalk D m x y → 0 < π x → 0 < π y := by
      intro m; induction m with
      | zero => intro x y h0 hx; subst h0; exact hx
      | succ m ih => intro x y ⟨z, hxz, hzy⟩ hx; exact ih hzy (hstep_pos hx hxz)
    exact hprop hwalk hu0
  -- Set `g j := π j / (w j * w(outN D j)) > 0`:
  let g : V → ℝ := fun j => π j / (w j * ∑ k ∈ outN D j, w k)
  have hg_pos : ∀ j : V, 0 < g j := fun j => div_pos (hπ_pos j) (mul_pos (C.hw_pos j) (hwO_pos j))
  have hg_eq : ∀ j : V, (∑ k ∈ outN D j, w k) * g j = ∑ i ∈ inN D j, w i * g i := fun j => by
    have h1 : (∑ i ∈ inN D j, w i * g i) * w j = π j := by
      rw [← hπ_stat j, sum_mul]
      have hP_in : ∑ i : V, π i * P i j = ∑ i ∈ inN D j, π i * (w j / ∑ k ∈ outN D i, w k) := by
        dsimp only [P]
        have hpt : ∀ i : V, π i * (if D i j then w j / ∑ k ∈ outN D i, w k else 0) =
            if D i j then π i * (w j / ∑ k ∈ outN D i, w k) else 0 := fun i => by split_ifs <;> ring
        simp_rw [hpt, ← sum_filter]
        rfl
      rw [hP_in]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [g]
      have hwi := (C.hw_pos i).ne'
      have hwoi := (hwO_pos i).ne'
      field_simp
    have h2 : (∑ k ∈ outN D j, w k) * g j * w j = π j := by
      dsimp only [g]
      have hwj := (C.hw_pos j).ne'
      have hwoj := (hwO_pos j).ne'
      field_simp
    exact mul_right_cancel₀ (C.hw_pos j).ne' (h2.trans h1.symm)
  -- Nonconstancy of `g`: if `g` were constant `c > 0`, Kirchhoff would give `w(outN v₀) = w(inN v₀)`,
  -- contradicting `shiftCore_exists_deficit_le_neg_one`!
  have hnonconst : ∃ u v : V, g u < g v := by
    obtain ⟨v0, hv0⟩ := shiftCore_exists_deficit_le_neg_one C
    by_contra! hge
    have hconst : ∀ u : V, g u = g v0 := fun u => le_antisymm (hge v0 u) (hge u v0)
    have heq0 := hg_eq v0
    have hsum_eq : ∑ i ∈ inN D v0, w i * g i = (∑ i ∈ inN D v0, w i) * g v0 := by
      rw [sum_mul]; refine sum_congr rfl fun i _ => by rw [hconst i]
    rw [hsum_eq] at heq0
    have hbal : ∑ k ∈ outN D v0, w k = ∑ i ∈ inN D v0, w i :=
      mul_right_cancel₀ (hg_pos v0).ne' heq0
    linarith
  exact ⟨g, ⟨hg_pos, hg_eq⟩, hnonconst⟩

/-- **Kirchhoff Superlevel Cut Positivity (4-Line Circulation Proof, Zero Logs!):**
For ANY strongly connected digraph `(V, D)` with positive `w`, Kirchhoff potential `g`, and ANY
threshold `τ` strictly below `max g` (with at least one vertex `≤ τ`), the superlevel set
`S_τ := {j | τ < g j}` has **strictly positive net in-flux**
`0 < ∑ j ∈ S_τ, w j * (w(inN D j) - w(outN D j))`! -/
theorem kirchhoff_superlevel_flux_pos {D : V → V → Prop} [DecidableRel D]
    (hsc : IsStronglyConnected D) {w g : V → ℝ} (hw : ∀ v, 0 < w v)
    (K : KirchhoffPotential D w g) {τ : ℝ}
    (hlo : ∃ u : V, g u ≤ τ) (hhi : ∃ v : V, τ < g v) :
    0 < ∑ j ∈ univ.filter (fun j => τ < g j),
      w j * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) := by
  let S : Finset V := univ.filter fun j => τ < g j
  have hτ_pos : 0 < τ := by
    obtain ⟨u, hu⟩ := hlo; linarith [K.pos u]
  -- Exact Kirchhoff cut identity: `∑_{j ∈ S, k ∉ S, D j k} w_j w_k g_j = ∑_{i ∉ S, j ∈ S, D i j} w_i w_j g_i`!
  have hcut_eq :
      (∑ j ∈ S, ∑ k ∈ univ \ S, if D j k then w j * w k * g j else 0) =
        ∑ i ∈ univ \ S, ∑ j ∈ S, if D i j then w i * w j * g i else 0 := by
    have hsumK : (∑ j ∈ S, w j * ((∑ k ∈ outN D j, w k) * g j)) =
        ∑ j ∈ S, w j * ∑ i ∈ inN D j, w i * g i := sum_congr rfl fun j _ => by rw [K.eq j]
    have hL : (∑ j ∈ S, w j * ((∑ k ∈ outN D j, w k) * g j)) =
        (∑ j ∈ S, ∑ k ∈ S, if D j k then w j * w k * g j else 0) +
        (∑ j ∈ S, ∑ k ∈ univ \ S, if D j k then w j * w k * g j else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have h1 : w j * ((∑ k ∈ outN D j, w k) * g j) =
          ∑ k : V, if D j k then w j * w k * g j else 0 := by
        have hm : w j * ((∑ k ∈ outN D j, w k) * g j) = (w j * g j) * ∑ k ∈ outN D j, w k := by ring
        rw [hm, mul_sum, outN, sum_filter]
        refine sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [h1, ← sum_sdiff (subset_univ S), add_comm]
    have hR : (∑ j ∈ S, w j * ∑ i ∈ inN D j, w i * g i) =
        (∑ i ∈ S, ∑ j ∈ S, if D i j then w i * w j * g i else 0) +
        (∑ i ∈ univ \ S, ∑ j ∈ S, if D i j then w i * w j * g i else 0) := by
      have h1 : (∑ j ∈ S, w j * ∑ i ∈ inN D j, w i * g i) =
          ∑ j ∈ S, ∑ i : V, if D i j then w i * w j * g i else 0 :=
        sum_congr rfl fun j _ => by
          rw [mul_sum, inN, sum_filter]
          refine sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [h1, sum_comm, ← sum_sdiff (subset_univ S), add_comm]
    rw [hL, hR] at hsumK
    linarith
  -- Net flux identity: `∑_{j ∈ S} w_j D_j = w(E(Sᶜ → S)) - w(E(S → Sᶜ))`!
  have hflux_eq :
      (∑ j ∈ S, w j * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) =
        (∑ i ∈ univ \ S, ∑ j ∈ S, if D i j then w i * w j else 0) -
        (∑ j ∈ S, ∑ k ∈ univ \ S, if D j k then w j * w k else 0) := by
    have h1 : (∑ j ∈ S, w j * ∑ i ∈ inN D j, w i) =
        (∑ i ∈ S, ∑ j ∈ S, if D i j then w i * w j else 0) +
        (∑ i ∈ univ \ S, ∑ j ∈ S, if D i j then w i * w j else 0) := by
      have ha : (∑ j ∈ S, w j * ∑ i ∈ inN D j, w i) =
          ∑ j ∈ S, ∑ i : V, if D i j then w i * w j else 0 :=
        sum_congr rfl fun j _ => by
          rw [mul_sum, inN, sum_filter]
          refine sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [ha, sum_comm, ← sum_sdiff (subset_univ S), add_comm]
    have h2 : (∑ j ∈ S, w j * ∑ k ∈ outN D j, w k) =
        (∑ j ∈ S, ∑ k ∈ S, if D j k then w j * w k else 0) +
        (∑ j ∈ S, ∑ k ∈ univ \ S, if D j k then w j * w k else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have hb : w j * ∑ k ∈ outN D j, w k = ∑ k : V, if D j k then w j * w k else 0 := by
        rw [mul_sum, outN, sum_filter]
      rw [hb, ← sum_sdiff (subset_univ S), add_comm]
    simp_rw [mul_sub, sum_sub_distrib, h1, h2]
    ring
  -- Strong connectivity guarantees at least one arc leaving `S` (`j0 ∈ S, k0 ∉ S, D j0 k0`)!
  obtain ⟨u0, hu0⟩ := hlo
  obtain ⟨v0, hv0⟩ := hhi
  obtain ⟨m, hwalk⟩ := hsc v0 u0
  have hex_exit : ∃ j0 ∈ S, ∃ k0 ∈ univ \ S, D j0 k0 := by
    have hstep : ∀ (n : ℕ) (x y : V), hasWalk D n x y → x ∈ S → y ∉ S →
        ∃ j0 ∈ S, ∃ k0 ∈ univ \ S, D j0 k0 := by
      intro n; induction n with
      | zero => intro x y h0 hx hy; subst h0; exact (hy hx).elim
      | succ n ih =>
        intro x y ⟨z, hxz, hzy⟩ hx hy
        by_cases hzS : z ∈ S
        · exact ih z y hzy hzS hy
        · exact ⟨x, hx, z, mem_sdiff.mpr ⟨mem_univ _, hzS⟩, hxz⟩
    exact hstep m v0 u0 hwalk (mem_filter.mpr ⟨mem_univ _, hv0⟩)
      (fun h => not_lt.mpr hu0 (mem_filter.mp h).2)
  obtain ⟨j0, hj0S, k0, hk0S, hjk0⟩ := hex_exit
  -- Strict lower bound `τ * w(E(S → Sᶜ)) < ∑_{S → Sᶜ} w_j w_k g_j`:
  have hstrict_L :
      τ * (∑ j ∈ S, ∑ k ∈ univ \ S, if D j k then w j * w k else 0) <
        ∑ j ∈ S, ∑ k ∈ univ \ S, if D j k then w j * w k * g j else 0 := by
    rw [mul_sum]
    refine sum_lt_sum (fun j hj => ?_) ⟨j0, hj0S, ?_⟩
    · rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      split_ifs
      · have hgj : τ < g j := (mem_filter.mp hj).2
        have hww : 0 < w j * w k := mul_pos (hw j) (hw k)
        nlinarith
      · rw [mul_zero]
    · rw [mul_sum]
      refine sum_lt_sum (fun k _ => ?_) ⟨k0, hk0S, ?_⟩
      · split_ifs
        · have hgj : τ < g j0 := (mem_filter.mp hj0S).2
          have hww : 0 < w j0 * w k := mul_pos (hw j0) (hw k)
          nlinarith
        · rw [mul_zero]
      · simp only [hjk0, ↓reduceIte]
        have hgj : τ < g j0 := (mem_filter.mp hj0S).2
        have hww : 0 < w j0 * w k0 := mul_pos (hw j0) (hw k0)
        nlinarith
  -- Upper bound `∑_{Sᶜ → S} w_i w_j g_i ≤ τ * w(E(Sᶜ → S))`:
  have hle_R :
      (∑ i ∈ univ \ S, ∑ j ∈ S, if D i j then w i * w j * g i else 0) ≤
        τ * (∑ i ∈ univ \ S, ∑ j ∈ S, if D i j then w i * w j else 0) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    split_ifs
    · have hgi : g i ≤ τ := not_lt.mp fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hww : 0 < w i * w j := mul_pos (hw i) (hw j)
      nlinarith
    · rw [mul_zero]
  rw [hflux_eq]
  nlinarith

/-- **Exact Layer-Cake Monotone Positivity:**
For ANY nondecreasing function `φ : ℝ → ℝ` that is not constant on the values of `g`,
`0 < ∑ j, w j * φ (g j) * D_j`! (Zero logs, zero KL!) -/
theorem kirchhoff_monotone_rhs_pos [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    (hsc : IsStronglyConnected D) {w g φ : V → ℝ} (hw : ∀ v, 0 < w v)
    (K : KirchhoffPotential D w g)
    (hmono : ∀ u v : V, g u ≤ g v → φ u ≤ φ v)
    (hstrict : ∃ u v : V, φ u < φ v) :
    0 < ∑ j : V, w j * φ j * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) := by
  let Dbal : V → ℝ := fun j => (∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k
  have hsumD0 : ∑ j : V, w j * Dbal j = 0 := by
    have h1 : (∑ j : V, w j * ∑ i ∈ inN D j, w i) = ∑ j : V, w j * ∑ k ∈ outN D j, w k := by
      have ha : ∀ j : V, w j * ∑ i ∈ inN D j, w i = ∑ i : V, if D i j then w i * w j else 0 := fun j => by
        rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
      have hb : ∀ i : V, w i * ∑ j ∈ outN D i, w j = ∑ j : V, if D i j then w i * w j else 0 := fun i => by
        rw [mul_sum, outN, sum_filter]
      simp_rw [ha, hb]; rw [sum_comm]
    simp_rw [Dbal, mul_sub, sum_sub_distrib, h1, sub_self]
  -- Because `φ` is a nondecreasing function of `g`, every superlevel `{j | c < φ j}` IS a superlevel `{j | τ < g j}`!
  have hcut_phi : ∀ c : ℝ, (∃ u : V, φ u ≤ c) → (∃ v : V, c < φ v) →
      0 < ∑ j ∈ univ.filter (fun j => c < φ j), w j * Dbal j := by
    intro c ⟨u0, hu0⟩ ⟨v0, hv0⟩
    let L : Finset V := univ.filter fun j => φ j ≤ c
    have hLne : L.Nonempty := ⟨u0, mem_filter.mpr ⟨mem_univ _, hu0⟩⟩
    obtain ⟨uMax, huMaxL, hmaxL⟩ := exists_max_image L g hLne
    let τ : ℝ := g uMax
    have hset_eq : univ.filter (fun j => c < φ j) = univ.filter (fun j => τ < g j) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hj_gt
        by_contra! hle
        have hphi_le : φ j ≤ φ uMax := hmono j uMax hle
        have huMax_le : φ uMax ≤ c := (mem_filter.mp huMaxL).2
        linarith
      · intro hg_gt
        by_contra! hphi_le
        have hjL : j ∈ L := mem_filter.mpr ⟨mem_univ _, hphi_le⟩
        have hle := hmaxL j hjL
        linarith
    rw [hset_eq]
    have hv0_gt : τ < g v0 := by
      have : v0 ∈ univ.filter (fun j => c < φ j) := mem_filter.mpr ⟨mem_univ _, hv0⟩
      rw [hset_eq] at this
      exact (mem_filter.mp this).2
    exact kirchhoff_superlevel_flux_pos hsc hw K ⟨uMax, le_rfl⟩ ⟨v0, hv0_gt⟩
  -- Telescoping over the sorted distinct values `c₀ < c₁ < ... < c_k` of `φ`:
  let Svals : Finset ℝ := univ.image φ
  have hSvals_ne : Svals.Nonempty := univ_nonempty.image φ
  -- Prove by strong induction on `Svals.card` for any `φ'`:
  suffices hgen : ∀ (n : ℕ) (ψ : V → ℝ),
      (univ.image ψ).card = n →
      (∀ c : ℝ, (∃ u : V, ψ u ≤ c) → (∃ v : V, c < ψ v) →
        0 < ∑ j ∈ univ.filter (fun j => c < ψ j), w j * Dbal j) →
      (∃ u v : V, ψ u < ψ v) →
      0 < ∑ j : V, w j * ψ j * Dbal j from hgen Svals.card φ rfl hcut_phi hstrict
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ψ hcard hcut ⟨u1, v1, huv1⟩
    obtain ⟨uMin, _, hmin⟩ := exists_min_image univ ψ univ_nonempty
    let c0 : ℝ := ψ uMin
    let T : Finset V := univ.filter fun j => c0 < ψ j
    have hTne : T.Nonempty := ⟨v1, mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (hmin u1 (mem_univ _)) huv1⟩⟩
    obtain ⟨vNext, hvNextT, hnext⟩ := exists_min_image T ψ hTne
    let c1 : ℝ := ψ vNext
    have hc01 : c0 < c1 := (mem_filter.mp hvNextT).2
    -- Split `ψ = c0 + (c1 - c0) * 1_T + ψ'`, where `ψ' j = max 0 (ψ j - c1)` has strictly fewer values!
    let ψ' : V → ℝ := fun j => if c0 < ψ j then ψ j - c1 else 0
    have hdecomp : ∀ j : V, ψ j = c0 + (if c0 < ψ j then (c1 - c0) else 0) + ψ' j := fun j => by
      dsimp only [ψ']
      split_ifs with h
      · ring
      · have hle := hmin j (mem_univ j)
        have heq : ψ j = c0 := le_antisymm (not_lt.mp h) hle
        linarith
    have hsum_split : (∑ j : V, w j * ψ j * Dbal j) =
        (c1 - c0) * (∑ j ∈ T, w j * Dbal j) + ∑ j : V, w j * ψ' j * Dbal j := by
      have hpt : ∀ j : V, w j * ψ j * Dbal j =
          c0 * (w j * Dbal j) + (if c0 < ψ j then (c1 - c0) * (w j * Dbal j) else 0) +
          w j * ψ' j * Dbal j := fun j => by
        by_cases h : c0 < ψ j
        · have hd := hdecomp j
          simp only [h, ↓reduceIte] at hd ⊢
          rw [hd]; ring
        · have hd := hdecomp j
          simp only [h, ↓reduceIte] at hd ⊢
          rw [hd]; ring
      simp_rw [hpt, sum_add_distrib, ← mul_sum, hsumD0, mul_zero, zero_add]
      congr 1
      rw [← sum_filter, mul_sum]
    have hstep_pos : 0 < (c1 - c0) * (∑ j ∈ T, w j * Dbal j) :=
      mul_pos (sub_pos.mpr hc01) (hcut c0 ⟨uMin, le_rfl⟩ ⟨vNext, hc01⟩)
    rw [hsum_split]
    by_cases hrem : ∃ u v : V, ψ' u < ψ' v
    · have hcard_lt : (univ.image ψ').card < n := by
        rw [← hcard]
        -- Map `ψ j ↦ ψ' j`: both `c0` and `c1` collapse to `0`!
        let f : ℝ → ℝ := fun x => if c0 < x then x - c1 else 0
        have himg : univ.image ψ' = (univ.image ψ).image f := by
          ext y; simp only [mem_image, mem_univ, true_and, ψ', f]
          constructor
          · rintro ⟨j, rfl⟩; exact ⟨ψ j, ⟨j, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
        rw [himg]
        have hc0_mem : c0 ∈ univ.image ψ := mem_image_of_mem ψ (mem_univ uMin)
        have hc1_mem : c1 ∈ univ.image ψ := mem_image_of_mem ψ (mem_univ vNext)
        have hf_eq : f c0 = f c1 := by simp [f, hc01]
        have hsub : (univ.image ψ).image f ⊆ ((univ.image ψ).erase c0).image f := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
          by_cases hx0 : x = c0
          · subst hx0; exact mem_image.mpr ⟨c1, mem_erase.mpr ⟨hc01.ne', hc1_mem⟩, hf_eq.symm⟩
          · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hx0, hx⟩, rfl⟩
        refine (card_le_card hsub).trans_lt ?_
        exact (card_image_le).trans_lt (card_erase_lt_of_mem hc0_mem)
      have hcut' : ∀ c : ℝ, (∃ u : V, ψ' u ≤ c) → (∃ v : V, c < ψ' v) →
          0 < ∑ j ∈ univ.filter (fun j => c < ψ' j), w j * Dbal j := by
        intro c ⟨u, hu⟩ ⟨v, hv⟩
        have hψ'_nn : ∀ j : V, 0 ≤ ψ' j := fun j => by
          dsimp only [ψ']; split_ifs with h
          · exact sub_nonneg.mpr (hnext j (mem_filter.mpr ⟨mem_univ _, h⟩))
          · exact le_rfl
        have hc_nn : 0 ≤ c := le_trans (hψ'_nn u) hu
        have hset_eq : univ.filter (fun j => c < ψ' j) = univ.filter (fun j => c + c1 < ψ j) := by
          ext j; simp only [mem_filter, mem_univ, true_and, ψ']
          split_ifs with h
          · constructor <;> intro h1 <;> linarith
          · constructor
            · intro h1; linarith
            · intro h1; linarith
        rw [hset_eq]
        have hu_le : ψ u ≤ c + c1 := by
          dsimp only [ψ'] at hu; split_ifs at hu <;> linarith
        have hv_gt : c + c1 < ψ v := by
          have : v ∈ univ.filter (fun j => c < ψ' j) := mem_filter.mpr ⟨mem_univ _, hv⟩
          rw [hset_eq] at this; exact (mem_filter.mp this).2
        exact hcut (c + c1) ⟨u, hu_le⟩ ⟨v, hv_gt⟩
      linarith [ih _ hcard_lt ψ' rfl hcut' hrem]
    · push Not at hrem
      have hconst' : ∀ j : V, ψ' j = 0 := fun j => by
        have h0 : ψ' uMin = 0 := by simp [ψ', c0]
        linarith [hrem j uMin, hrem uMin j]
      have hzero : ∑ j : V, w j * ψ' j * Dbal j = 0 :=
        sum_eq_zero fun j _ => by rw [hconst' j, mul_zero, zero_mul]
      linarith

omit [DecidableEq V] in
/-- **1-Line Exact Kirchhoff Dirichlet Energy Identity:**
For ANY Kirchhoff potential `g` (`w(outN j) * g j = ∑_{i ∈ inN j} w i * g i`),
$$\sum_{j \in V} w_j g_j^2 D_j \;=\; \sum_{i \to j} w_i w_j (g_j - g_i)^2!!$$ -/
theorem kirchhoff_dirichlet_energy {D : V → V → Prop} [DecidableRel D] {w g : V → ℝ}
    (K : KirchhoffPotential D w g) :
    (∑ j : V, w j * (g j) ^ 2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) =
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * (g j - g i) ^ 2 := by
  have hcross : (∑ i : V, w i * ∑ j ∈ outN D i, w j * g i * g j) =
      ∑ j : V, w j * (g j) ^ 2 * ∑ k ∈ outN D j, w k := by
    have ha : ∀ i : V, w i * ∑ j ∈ outN D i, w j * g i * g j =
        ∑ j : V, if D i j then w i * w j * g i * g j else 0 := fun i => by
      rw [mul_sum, outN, sum_filter]; refine sum_congr rfl fun j _ => by split_ifs <;> ring
    have hb : ∀ j : V, w j * g j * ∑ i ∈ inN D j, w i * g i =
        ∑ i : V, if D i j then w i * w j * g i * g j else 0 := fun j => by
      rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
    have hswap : (∑ i : V, w i * ∑ j ∈ outN D i, w j * g i * g j) =
        ∑ j : V, w j * g j * ∑ i ∈ inN D j, w i * g i := by
      simp_rw [ha, hb]; rw [sum_comm]
    rw [hswap]
    refine sum_congr rfl fun j _ => by rw [← K.eq j]; ring
  have hI : (∑ i : V, w i * ∑ j ∈ outN D i, w j * (g j) ^ 2) =
      ∑ j : V, w j * (g j) ^ 2 * ∑ i ∈ inN D j, w i := by
    have ha : ∀ i : V, w i * ∑ j ∈ outN D i, w j * (g j) ^ 2 =
        ∑ j : V, if D i j then w i * w j * (g j) ^ 2 else 0 := fun i => by
      rw [mul_sum, outN, sum_filter]; refine sum_congr rfl fun j _ => by split_ifs <;> ring
    have hb : ∀ j : V, w j * (g j) ^ 2 * ∑ i ∈ inN D j, w i =
        ∑ i : V, if D i j then w i * w j * (g j) ^ 2 else 0 := fun j => by
      rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
    simp_rw [ha, hb]; rw [sum_comm]
  have hO : (∑ i : V, w i * ∑ j ∈ outN D i, w j * (g i) ^ 2) =
      ∑ j : V, w j * (g j) ^ 2 * ∑ k ∈ outN D j, w k := by
    refine sum_congr rfl fun i _ => by rw [← sum_mul]; ring
  have hexp : (∑ i : V, w i * ∑ j ∈ outN D i, w j * (g j - g i) ^ 2) =
      (∑ i : V, w i * ∑ j ∈ outN D i, w j * (g j) ^ 2) -
      2 * (∑ i : V, w i * ∑ j ∈ outN D i, w j * g i * g j) +
      (∑ i : V, w i * ∑ j ∈ outN D i, w j * (g i) ^ 2) := by
    have hpt : ∀ i : V, w i * ∑ j ∈ outN D i, w j * (g j - g i) ^ 2 =
        w i * (∑ j ∈ outN D i, w j * (g j) ^ 2) -
        2 * (w i * ∑ j ∈ outN D i, w j * g i * g j) +
        w i * (∑ j ∈ outN D i, w j * (g i) ^ 2) := fun i => by
      have hin : ∑ j ∈ outN D i, w j * (g j - g i) ^ 2 =
          (∑ j ∈ outN D i, w j * (g j) ^ 2) -
          2 * (∑ j ∈ outN D i, w j * g i * g j) +
          (∑ j ∈ outN D i, w j * (g i) ^ 2) := by
        have h1 : ∀ j : V, w j * (g j - g i) ^ 2 =
            w j * (g j) ^ 2 - 2 * (w j * g i * g j) + w j * (g i) ^ 2 := fun _ => by ring
        simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [hin]; ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hexp, hI, hcross, hO]
  simp_rw [mul_sub, sum_sub_distrib]
  ring

end KirchhoffPotential

/-! ## Section 4: Master Prime-Kirchhoff Reduction of Full Literal `CH(3)` -/

section MasterPrimeKirchhoffCH3

/-- **Master Prime-Kirchhoff Reduction of Full Literal `CH(3)`:**
To prove **full literal `CH(3)`** for all `n, r` with `n ≤ 3 * r`, it suffices to prove the Pure
Arc-Only Primal inequality on every **prime, strongly connected, non-Eulerian, maximal `3`-free
`ShiftCore D w`** equipped with its greedy coverage rates `h > 2 / 3` AND its strictly positive
nonconstant Kirchhoff potential `g` (`w(outN j) * g j = ∑_{i ∈ inN j} w i * g i`, with positive
Dirichlet energy and positive superlevel cut fluxes)! -/
theorem literal_CH3_of_prime_kirchhoff_arc_primal
    (hPrimal :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) →
        ∀ h : Fin m → Fin m → ℝ,
          (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
          (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
          ∀ g : Fin m → ℝ,
            KirchhoffPotential D w g →
            (∃ u v : Fin m, g u < g v) →
            (0 < ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * (g j - g i) ^ 2) →
            ∃ γ : Fin m → ℝ, (∀ j, 0 ≤ γ j) ∧ (∑ j : Fin m, w j * γ j) = (∑ j : Fin m, w j) ∧
              (∑ i : Fin m, w i * ∑ j ∈ outN D i, w j *
                  (max (0 : ℝ) (γ j - h i j) * arcUpper D h i j +
                   max (0 : ℝ) (h i j - γ j) * (-arcLower D h i j))) ≤
                2 * ∑ j : Fin m, w j * γ j * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_pure_arc_primal fun m hm D _ w C h hH hfloor => ?_
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsc : IsStronglyConnected D := shiftCore_stronglyConnected C
  have hprime : ∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False :=
    fun M hmod h2 hlt => shiftCore_isPrime C hmod h2 (by simpa using hlt)
  have hdef : ∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1 :=
    shiftCore_exists_deficit_le_neg_one C
  obtain ⟨g, hK, ⟨u, v, huv⟩⟩ := exists_kirchhoff_potential C
  have hdir_pos : 0 < ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * (g j - g i) ^ 2 := by
    rw [← kirchhoff_dirichlet_energy hK]
    refine kirchhoff_monotone_rhs_pos hsc C.hw_pos hK (φ := fun j => (g j) ^ 2) ?_ ?_
    · intro a b hab
      exact sq_le_sq' (by linarith [hK.pos a, hK.pos b]) hab
    · exact ⟨u, v, sq_lt_sq' (by linarith [hK.pos u, hK.pos v]) huv⟩
  exact hPrimal m hm D w C hsc hprime hdef h hH hfloor g hK ⟨u, v, huv⟩ hdir_pos

end MasterPrimeKirchhoffCH3

end

/-! ## Section 5: Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.Q3KirchhoffClosure.exists_weighted_seymour_vertex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_weighted_seymour_vertex

/--
info: 'LeanCH.DirectCapstone.Q3KirchhoffClosure.shiftCore_stronglyConnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_stronglyConnected

/--
info: 'LeanCH.DirectCapstone.Q3KirchhoffClosure.shiftCore_isPrime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_isPrime

/--
info: 'LeanCH.DirectCapstone.Q3KirchhoffClosure.exists_kirchhoff_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_kirchhoff_potential

/--
info: 'LeanCH.DirectCapstone.Q3KirchhoffClosure.kirchhoff_superlevel_flux_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kirchhoff_superlevel_flux_pos

/--
info: 'LeanCH.DirectCapstone.Q3KirchhoffClosure.kirchhoff_monotone_rhs_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kirchhoff_monotone_rhs_pos

/--
info: 'LeanCH.DirectCapstone.Q3KirchhoffClosure.kirchhoff_dirichlet_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kirchhoff_dirichlet_energy

/--
info: 'LeanCH.DirectCapstone.Q3KirchhoffClosure.literal_CH3_of_prime_kirchhoff_arc_primal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_prime_kirchhoff_arc_primal

end LeanCH.DirectCapstone.Q3KirchhoffClosure
