/-
  LeanCH/DATG/NerveCollapseSpinAndJetCocycle.lean
  Stage `§5.27` Modular Leaf Module #3 (Module 38) — Grothendieck–Čech Biclique Nerve &
  Concept-Lattice Minimal-Antichain Collapse (`V50`), Spin-Twisted Double-Girth Operator &
  Bockstein Cohomology (`V51`), Elementary Tutte–MacMahon Boson–Fermion Out-Forest Identity &
  Bernstein Girth-`q` Lock (`V52`), and the `r`-Jet Integral Cocycle Depth-Obstruction Theorem &
  Exact Causal Barrier (`V53`):

  - **Part 1 — Grothendieck–Čech Biclique Nerve, Barycentric Nonnegativity, Concept-Lattice
      Collapse, & Depth-`2q` No Full-to-Full Arc (`V50`):**
    `rotaMobius_biclique_nerve_factorization`, `biclique_nerve_parent_hom`,
    `biclique_nerve_euler_mass_and_even_floor`, `barycentric_nerve_nonneg`,
    `conceptLattice_minimal_antichain_collapse`, `depth_2q_no_full_to_full_arc`.
  - **Part 2 — Spin-Twisted Walk Operator, `(2q+1)` Trace Annihilation, Repaired Wielandt
      Exclusion, & Bockstein Descent (`V51`):**
    `qfree_closed_walk_winding_one_le_2q`, `spinTwisted_doubleGirth_trace_annihilation`,
    `spinTwisted_rulingSet_trace_annihilation_2q_add_one`,
    `spinTwisted_one_not_eigenvalue_of_odd_winding`,
    `bockstein_descends_iff_prefix_rect_zero`.
  - **Part 3 — Elementary Tutte–MacMahon Out-Forest Identity & Bernstein Girth-`q` Lock (`V52`):**
    `tutteMacMahon_outForest_mvPolynomial_identity`, `ptSlice_bernstein_girth_q_lock`.
  - **Part 4 — `r`-Jet Integral Cocycle Depth-Obstruction Theorem & Exact Causal Barrier (`V53`):**
    `rJet_integral_cocycle_depth_obstruction`, `exact_causal_barrier_zero_rect`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.CompressedHostDepthAndCriterion
import Mathlib.Algebra.MvPolynomial.Basic

open scoped BigOperators Matrix Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    Part 1 — Grothendieck–Čech Biclique Nerve & Concept-Lattice Collapse (`V50`)
    ========================================================================== -/

/-- Incidence matrix `B_S (i, s) = 1` iff `F s ⊆ S i`. -/
def nerveIncidence {n h m : ℕ} (S : Fin h → Finset (Fin n)) (F : Fin m → Finset (Fin n)) :
    Matrix (Fin h) (Fin m) ℝ :=
  Matrix.of fun i s => if F s ⊆ S i then 1 else 0

/-- Binary biclique intersection adjacency matrix `A (i, j) = 1` iff `(U i ∩ T j).Nonempty`. -/
def bicliquePairAdj {n h : ℕ} (T U : Fin h → Finset (Fin n)) : Matrix (Fin h) (Fin h) ℝ :=
  Matrix.of fun i j => if (U i ∩ T j).Nonempty then 1 else 0

/-- **Grothendieck–Čech Biclique Nerve Factorization & Weinstein–Aronszajn Transfer (`V50` Thm 2.1):**
    For any finite family `F` of subsets of `Fin n`, pairs `(T_i, U_i)` (`i : Fin h`), and Möbius
    weight system `ω : Fin m → ℝ` summing over `F s ⊆ U i ∩ T j` to `1[(U i ∩ T j).Nonempty]`,
    1. Exact zero-loss factorization `A = B_U * diag(ω) * B_Tᵀ`.
    2. Exact Weinstein–Aronszajn determinant identity for every vector `z : Fin h → ℝ`:
       `det(1 - diag(z) * A) = det(1 - diag(ω) * (B_Tᵀ * diag(z) * B_U))`. -/
theorem rotaMobius_biclique_nerve_factorization {n h m : ℕ}
    (T U : Fin h → Finset (Fin n)) (F : Fin m → Finset (Fin n)) (ω : Fin m → ℝ)
    (hω : ∀ i j : Fin h,
      ∑ s ∈ Finset.univ.filter (fun s => F s ⊆ U i ∩ T j), ω s =
        if (U i ∩ T j).Nonempty then 1 else 0) :
    let B_U := nerveIncidence U F
    let B_T := nerveIncidence T F
    let A := bicliquePairAdj T U
    (A = B_U * Matrix.diagonal ω * B_Tᵀ) ∧
    (∀ z : Fin h → ℝ,
      Matrix.det (1 - Matrix.diagonal z * A) =
        Matrix.det (1 - Matrix.diagonal ω * (B_Tᵀ * Matrix.diagonal z * B_U))) := by
  intro B_U B_T A
  have hfac : A = B_U * Matrix.diagonal ω * B_Tᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [A, bicliquePairAdj, Matrix.of_apply, Matrix.mul_diagonal,
      Matrix.transpose_apply, B_U, B_T, nerveIncidence]
    rw [← hω i j, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : F s ⊆ U i
    · by_cases h2 : F s ⊆ T j
      · have h12 : F s ⊆ U i ∩ T j := Finset.subset_inter h1 h2
        simp only [h1, h2, h12, ↓reduceIte, one_mul, mul_one]
      · have h12 : ¬F s ⊆ U i ∩ T j := fun h => h2 (h.trans Finset.inter_subset_right)
        simp only [h1, h2, h12, ↓reduceIte, mul_zero]
    · have h12 : ¬F s ⊆ U i ∩ T j := fun h => h1 (h.trans Finset.inter_subset_left)
      simp only [h1, h12, ↓reduceIte, zero_mul]
  refine ⟨hfac, fun z => ?_⟩
  rw [hfac]
  have h1 : (1 : Matrix (Fin h) (Fin h) ℝ) - Matrix.diagonal z * (B_U * Matrix.diagonal ω * B_Tᵀ) =
      1 + (-(Matrix.diagonal z * B_U)) * (Matrix.diagonal ω * B_Tᵀ) := by
    simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel
  have h2 : (1 : Matrix (Fin m) (Fin m) ℝ) - Matrix.diagonal ω * (B_Tᵀ * Matrix.diagonal z * B_U) =
      1 + (Matrix.diagonal ω * B_Tᵀ) * (-(Matrix.diagonal z * B_U)) := by
    simp only [Matrix.mul_neg, Matrix.mul_assoc]; abel
  rw [h1, h2, Matrix.det_one_add_mul_comm]

/-- All-to-all nerve digraph `N(G, F)` on a family `F` of nonempty subsets of `Fin n`:
    `s → t ↔ ∀ x ∈ F s, ∀ y ∈ F t, G.adj x y = true`. -/
def nerveDigraph {n m : ℕ} (G : OrientedDigraph n) (F : Fin m → Finset (Fin n))
    (hne : ∀ s : Fin m, (F s).Nonempty) : OrientedDigraph m where
  adj := fun s t => decide (∀ x ∈ F s, ∀ y ∈ F t, G.adj x y = true)
  irrefl := fun s => by
    simp only [decide_eq_false_iff_not]
    intro h
    obtain ⟨x, hx⟩ := hne s
    have hxx := h x hx x hx
    rw [G.irrefl x] at hxx; cases hxx
  antisymm := fun s t hst => by
    simp only [decide_eq_true_eq] at hst
    simp only [decide_eq_false_iff_not]
    intro hts
    obtain ⟨x, hx⟩ := hne s
    obtain ⟨y, hy⟩ := hne t
    have hxy := hst x hx y hy
    have hyx := hts y hy x hx
    rw [G.antisymm x y hxy] at hyx; cases hyx

/-- **Biclique Nerve Parent Homomorphism & Value Monotonicity (`V50` Thm 2.1(2)):**
    Any selector `π : Fin m → Fin n` with `π s ∈ F s` defines a `DigraphHom (nerveDigraph G F hne) G`,
    reflecting `QFree(q)` and pushing forward every strict test (`β(N) ≤ β(G)`). -/
theorem biclique_nerve_parent_hom {n m : ℕ} (G : OrientedDigraph n) (F : Fin m → Finset (Fin n))
    (hne : ∀ s : Fin m, (F s).Nonempty) (π : Fin m → Fin n) (hπ : ∀ s : Fin m, π s ∈ F s) :
    Nonempty (DigraphHom (nerveDigraph G F hne) G) ∧
    (∀ q : ℕ, ¬G.hasDirectedCycleLe q → ¬(nerveDigraph G F hne).hasDirectedCycleLe q) ∧
    (∀ (b : ℝ) (w : Fin m → ℝ), PassesStrictTest (nerveDigraph G F hne).adjMat b w →
      ∃ w' : Fin n → ℝ, PassesStrictTest G.adjMat b w') := by
  let φ : DigraphHom (nerveDigraph G F hne) G :=
    { map := π
      map_adj := fun s t hst => by
        simp only [nerveDigraph, decide_eq_true_eq] at hst
        exact hst (π s) (hπ s) (π t) (hπ t) }
  exact ⟨⟨φ⟩, fun _ hfree => φ.not_hasDirectedCycleLe hfree,
    fun _ _ hw => ⟨_, hw.pushforward φ⟩⟩

/-- **Biclique Nerve Euler-Mass Conservation & Even-Simplex Floor (`V50` Thm 2.1(4)–(5)):**
    Under the Möbius nerve factorization `A = B_U * diag(ω) * B_Tᵀ`:
    1. Exact bilinear Euler mass: `∑_s ω_s (B_Tᵀ x)_s (B_Uᵀ p)_s = p · (A x)`.
    2. When `ω_s = (-1)^{|F_s| - 1}`, `A x = 1`, `∑ p = s`, and the odd-simplex mass is at least
       `1 / b_minus`, the even-simplex mass obeys `1 / b_minus - s ≤ E_even`. -/
theorem biclique_nerve_euler_mass_and_even_floor {n h m : ℕ}
    (T U : Fin h → Finset (Fin n)) (F : Fin m → Finset (Fin n)) (ω : Fin m → ℝ)
    (hω : ∀ i j : Fin h,
      ∑ s ∈ Finset.univ.filter (fun s => F s ⊆ U i ∩ T j), ω s =
        if (U i ∩ T j).Nonempty then 1 else 0)
    (x p : Fin h → ℝ) :
    let B_U := nerveIncidence U F
    let B_T := nerveIncidence T F
    let A := bicliquePairAdj T U
    let χ : ℝ := ∑ s : Fin m, ω s * (B_Tᵀ.mulVec x) s * (B_Uᵀ.mulVec p) s
    (χ = dotProduct p (A.mulVec x)) ∧
    ((∀ s : Fin m, ω s = (-1 : ℝ) ^ ((F s).card - 1) ∧ (F s).Nonempty) →
      A.mulVec x = (fun _ => 1) →
      ∀ (s_val b_minus : ℝ), (∑ i : Fin h, p i = s_val) →
      (1 / b_minus ≤ ∑ s ∈ Finset.univ.filter (fun s => Odd (F s).card),
          (B_Tᵀ.mulVec x) s * (B_Uᵀ.mulVec p) s) →
      1 / b_minus - s_val ≤ ∑ s ∈ Finset.univ.filter (fun s => Even (F s).card),
          (B_Tᵀ.mulVec x) s * (B_Uᵀ.mulVec p) s) := by
  intro B_U B_T A χ
  have hfac := (rotaMobius_biclique_nerve_factorization T U F ω hω).1
  have hχ_eq : χ = dotProduct p (A.mulVec x) := by
    dsimp only [A]; rw [hfac]
    have hRHS : dotProduct p ((B_U * Matrix.diagonal ω * B_Tᵀ).mulVec x) =
        dotProduct (B_Uᵀ.mulVec p) ((Matrix.diagonal ω).mulVec (B_Tᵀ.mulVec x)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hRHS]
    dsimp only [χ, dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mulVec_diagonal]; ring
  refine ⟨hχ_eq, fun hsign hAx s_val b_minus hp_sum hodd_lb => ?_⟩
  have hχ_s : χ = s_val := by
    rw [hχ_eq, hAx]; simp only [dotProduct, mul_one]; exact hp_sum
  have hpart : χ =
      (∑ s ∈ Finset.univ.filter (fun s => Odd (F s).card), (B_Tᵀ.mulVec x) s * (B_Uᵀ.mulVec p) s) -
      (∑ s ∈ Finset.univ.filter (fun s => Even (F s).card), (B_Tᵀ.mulVec x) s * (B_Uᵀ.mulVec p) s) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin m => Odd (F s).card)
      (fun s => ω s * (B_Tᵀ.mulVec x) s * (B_Uᵀ.mulVec p) s)).symm
    have hev_eq : Finset.univ.filter (fun s : Fin m => ¬Odd (F s).card) =
        Finset.univ.filter (fun s : Fin m => Even (F s).card) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_odd_iff_even]
    rw [hev_eq] at hsplit
    have h1 : ∑ s ∈ Finset.univ.filter (fun s => Odd (F s).card),
        ω s * (B_Tᵀ.mulVec x) s * (B_Uᵀ.mulVec p) s =
        ∑ s ∈ Finset.univ.filter (fun s => Odd (F s).card),
          (B_Tᵀ.mulVec x) s * (B_Uᵀ.mulVec p) s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hodd : Odd (F s).card := (Finset.mem_filter.mp hs).2
      have hpos : 0 < (F s).card := Finset.card_pos.mpr (hsign s).2
      have hev : Even ((F s).card - 1) := by
        rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      rw [(hsign s).1, hev.neg_one_pow, one_mul]
    have h2 : ∑ s ∈ Finset.univ.filter (fun s => Even (F s).card),
        ω s * (B_Tᵀ.mulVec x) s * (B_Uᵀ.mulVec p) s =
        -(∑ s ∈ Finset.univ.filter (fun s => Even (F s).card),
          (B_Tᵀ.mulVec x) s * (B_Uᵀ.mulVec p) s) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hev : Even (F s).card := (Finset.mem_filter.mp hs).2
      have hpos : 0 < (F s).card := Finset.card_pos.mpr (hsign s).2
      have hodd : Odd ((F s).card - 1) := by
        rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      rw [(hsign s).1, hodd.neg_one_pow]; ring
    change ∑ s : Fin m, ω s * (B_Tᵀ.mulVec x) s * (B_Uᵀ.mulVec p) s = _
    rw [hsplit, h1, h2]; ring
  linarith only [hχ_s, hpart, hodd_lb]

/-- Elementary alternating inverse-cardinality identity: for every finite set `E` and `u ∈ E`,
    `∑_{u ∈ S ⊆ E} (-1)^{|S| - 1} / |S| = 1 / |E|`. -/
lemma alternating_inv_card_sum {α : Type*} [DecidableEq α] (E : Finset α) (u : α) (hu : u ∈ E) :
    ∑ S ∈ E.powerset.filter (fun S => u ∈ S), ((-1 : ℝ) ^ (S.card - 1) / (S.card : ℝ)) =
      (1 : ℝ) / (E.card : ℝ) := by
  set m : ℕ := E.card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨u, hu⟩
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  -- Biject `{S ⊆ E | u ∈ S}` with `(E.erase u).powerset` via `T ↦ insert u T`.
  have hbij : ∑ S ∈ E.powerset.filter (fun S => u ∈ S), ((-1 : ℝ) ^ (S.card - 1) / (S.card : ℝ)) =
      ∑ T ∈ (E.erase u).powerset, ((-1 : ℝ) ^ T.card / ((T.card + 1 : ℕ) : ℝ)) := by
    refine (Finset.sum_bij (fun T _ => insert u T) ?_ ?_ ?_ ?_).symm
    · intro T hT
      have hsub : T ⊆ E.erase u := Finset.mem_powerset.mp hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset hu (hsub.trans (Finset.erase_subset u E))), Finset.mem_insert_self u T⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : u ∉ T₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h)).1 rfl
      have h2 : u ∉ T₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ h)).1 rfl
      have := congrArg (fun S => S.erase u) heq
      rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
    · intro S hS
      have hsub : S ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have huS : u ∈ S := (Finset.mem_filter.mp hS).2
      exact ⟨S.erase u, Finset.mem_powerset.mpr (Finset.erase_subset_erase u hsub),
        Finset.insert_erase huS⟩
    · intro T hT
      have huT : u ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
      rw [Finset.card_insert_of_notMem huT, Nat.add_sub_cancel]
  -- Group by `k = T.card ∈ range m`.
  have hgroup : ∑ T ∈ (E.erase u).powerset, ((-1 : ℝ) ^ T.card / ((T.card + 1 : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range m, ((Nat.choose (m - 1) k : ℝ) * ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ))) := by
    have herase_card : (E.erase u).card = m - 1 := Finset.card_erase_of_mem hu
    have hmap : ∀ T ∈ (E.erase u).powerset, T.card ∈ Finset.range m := fun T hT => by
      have hle := Finset.card_le_card (Finset.mem_powerset.mp hT)
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : (E.erase u).powerset.filter (fun T => T.card = k) = (E.erase u).powersetCard k := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
      Finset.sum_const, hfilt, Finset.card_powersetCard, herase_card, nsmul_eq_mul]
  rw [hbij, hgroup]
  -- Multiply both sides by `m` and apply the binomial theorem to `(1 + (-1))^m = 0`!
  suffices hmul : (m : ℝ) * ∑ k ∈ Finset.range m,
      ((Nat.choose (m - 1) k : ℝ) * ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ))) = 1 by
    exact (eq_div_iff hm_posR.ne').mpr (by rw [mul_comm]; exact hmul)
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range m,
      (m : ℝ) * ((Nat.choose (m - 1) k : ℝ) * ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ))) =
      -((Nat.choose m (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1)) := fun k _ => by
    have hch : (k + 1) * Nat.choose m (k + 1) = m * Nat.choose (m - 1) k := by
      have h1 := Nat.add_one_mul_choose_eq (m - 1) k
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      rw [hm1] at h1; linarith
    have hchR : ((k + 1 : ℕ) : ℝ) * (Nat.choose m (k + 1) : ℝ) = (m : ℝ) * (Nat.choose (m - 1) k : ℝ) := by
      exact_mod_cast hch
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [pow_succ]; field_simp [hk1_ne]; linarith [hchR]
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  have hbin : (0 : ℝ) = ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ) := by
    have h0 : ((-1 : ℝ) + 1) ^ m = 0 := by rw [neg_add_cancel, zero_pow hm_pos.ne']
    rw [← h0, add_pow]
  rw [Finset.sum_range_succ'] at hbin
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hbin
  have hshift : ∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1) =
      ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hshift]; linarith

/-- **Exact Barycentric Nerve Nonnegativity Collapse (`V50` Thm 2.2(1)):**
    For ANY finite family of pairs `(T_i, U_i)` and ANY nonnegative pair-weights `W : Fin h × Fin h → ℝ`,
    the raw barycentric Möbius pushforward `c̃_u` equals `∑_{u ∈ U_i ∩ T_j} W(i, j) / |U_i ∩ T_j|`,
    and is therefore **identically nonnegative** (`‖c̃_-‖₁ = 0`)! -/
theorem barycentric_nerve_nonneg {n h : ℕ} (T U : Fin h → Finset (Fin n))
    (W : Fin h × Fin h → ℝ) (hW : ∀ p : Fin h × Fin h, 0 ≤ W p) (u : Fin n) :
    let cTilde : ℝ :=
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => u ∈ S),
        ((-1 : ℝ) ^ (S.card - 1) / (S.card : ℝ)) *
          ∑ p : Fin h × Fin h, if S ⊆ U p.1 ∩ T p.2 then W p else 0
    cTilde = (∑ p : Fin h × Fin h,
        if u ∈ U p.1 ∩ T p.2 then W p / ((U p.1 ∩ T p.2).card : ℝ) else 0) ∧
    0 ≤ cTilde := by
  intro cTilde
  have heq : cTilde = ∑ p : Fin h × Fin h,
      if u ∈ U p.1 ∩ T p.2 then W p / ((U p.1 ∩ T p.2).card : ℝ) else 0 := by
    dsimp only [cTilde]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hu : u ∈ U p.1 ∩ T p.2
    · simp only [hu, ↓reduceIte]
      have hfilt : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => u ∈ S),
          ((-1 : ℝ) ^ (S.card - 1) / (S.card : ℝ)) * (if S ⊆ U p.1 ∩ T p.2 then W p else 0) =
          (∑ S ∈ (U p.1 ∩ T p.2).powerset.filter (fun S => u ∈ S),
            ((-1 : ℝ) ^ (S.card - 1) / (S.card : ℝ))) * W p := by
        rw [Finset.sum_mul]
        have hrew : ∀ S : Finset (Fin n),
            ((-1 : ℝ) ^ (S.card - 1) / (S.card : ℝ)) * (if S ⊆ U p.1 ∩ T p.2 then W p else 0) =
            if S ⊆ U p.1 ∩ T p.2 then ((-1 : ℝ) ^ (S.card - 1) / (S.card : ℝ)) * W p else 0 := fun S => by
          split_ifs <;> ring
        simp_rw [hrew, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, and_comm]
      rw [hfilt, alternating_inv_card_sum (U p.1 ∩ T p.2) u hu]; ring
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_eq_zero fun S hS => ?_
      have huS : u ∈ S := (Finset.mem_filter.mp hS).2
      have hnsub : ¬S ⊆ U p.1 ∩ T p.2 := fun hsub => hu (hsub huS)
      simp only [hnsub, ↓reduceIte, mul_zero]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Finset.sum_nonneg fun p _ => by
    split_ifs
    · exact div_nonneg (hW p) (Nat.cast_nonneg _)
    · exact le_rfl

/-- Minimal elements of `S ⊆ V(bicliqueAdj G)` under the concept-lattice order `bicliqueLeft G`. -/
noncomputable def conceptMinAntichain {n : ℕ} (G : OrientedDigraph n)
    (S : Finset (Fin (maxPairCard G))) : Finset (Fin (maxPairCard G)) :=
  S.filter fun x => ∀ y ∈ S, bicliqueLeft G y ⊆ bicliqueLeft G x → y = x

/-- Maximal elements of `S ⊆ V(bicliqueAdj G)` under the concept-lattice order `bicliqueLeft G`. -/
noncomputable def conceptMaxAntichain {n : ℕ} (G : OrientedDigraph n)
    (S : Finset (Fin (maxPairCard G))) : Finset (Fin (maxPairCard G)) :=
  S.filter fun x => ∀ y ∈ S, bicliqueLeft G x ⊆ bicliqueLeft G y → y = x

/-- **Concept-Lattice Order-Convexity & Minimal/Maximal Antichain Nerve Collapse (`V50` Thm 2.3):**
    In `R(R(G)) = bicliqueAdj (bicliqueAdj G)` over the Galois concept lattice `(R(G), ≤)` where
    `x ≤ y ↔ bicliqueLeft G x ⊆ bicliqueLeft G y`:
    1. Galois anti-isomorphism: `bicliqueLeft G x ⊆ bicliqueLeft G y ↔ bicliqueRight G y ⊆ bicliqueRight G x`.
    2. For every `i, j ∈ V(R(R(G)))`, `U_i = bicliqueRight (R(G)) i` is an up-set and
       `T_j = bicliqueLeft (R(G)) j` is a down-set.
    3. Exact adjacency collapse to minimal/maximal antichains:
       `(U_i ∩ T_j).Nonempty ↔ (conceptMinAntichain G U_i ∩ T_j).Nonempty ↔ (U_i ∩ conceptMaxAntichain G T_j).Nonempty`. -/
theorem conceptLattice_minimal_antichain_collapse {n : ℕ} (G : OrientedDigraph n) :
    (∀ x y : Fin (maxPairCard G),
      bicliqueLeft G x ⊆ bicliqueLeft G y ↔ bicliqueRight G y ⊆ bicliqueRight G x) ∧
    (∀ i j : Fin (maxPairCard (bicliqueAdj G)),
      let U_i := bicliqueRight (bicliqueAdj G) i
      let T_j := bicliqueLeft (bicliqueAdj G) j
      (∀ x y : Fin (maxPairCard G), x ∈ U_i → bicliqueLeft G x ⊆ bicliqueLeft G y → y ∈ U_i) ∧
      (∀ x y : Fin (maxPairCard G), y ∈ T_j → bicliqueLeft G x ⊆ bicliqueLeft G y → x ∈ T_j) ∧
      ((U_i ∩ T_j).Nonempty ↔ (conceptMinAntichain G U_i ∩ T_j).Nonempty) ∧
      ((U_i ∩ T_j).Nonempty ↔ (U_i ∩ conceptMaxAntichain G T_j).Nonempty)) := by
  have hgal : ∀ x y : Fin (maxPairCard G),
      bicliqueLeft G x ⊆ bicliqueLeft G y ↔ bicliqueRight G y ⊆ bicliqueRight G x := fun x y => by
    have hx := bicliqueAdj_isMax G x
    have hy := bicliqueAdj_isMax G y
    have hx1 : bicliqueRight G x = outCommon G (bicliqueLeft G x) := hx.1
    have hx2 : bicliqueLeft G x = inCommon G (bicliqueRight G x) := hx.2
    have hy1 : bicliqueRight G y = outCommon G (bicliqueLeft G y) := hy.1
    have hy2 : bicliqueLeft G y = inCommon G (bicliqueRight G y) := hy.2
    constructor
    · intro hsub u hu
      rw [hx1, mem_outCommon]; rw [hy1, mem_outCommon] at hu
      exact fun t ht => hu t (hsub ht)
    · intro hsub t ht
      rw [hy2, mem_inCommon]; rw [hx2, mem_inCommon] at ht
      exact fun u hu => ht u (hsub hu)
  have hleft_inj : ∀ x y : Fin (maxPairCard G), bicliqueLeft G x = bicliqueLeft G y → x = y := by
    intro x y hEq
    have hR : bicliqueRight G x = bicliqueRight G y :=
      Finset.Subset.antisymm ((hgal y x).mp hEq.symm.subset) ((hgal x y).mp hEq.subset)
    unfold bicliqueLeft at hEq
    unfold bicliqueRight at hR
    apply (Fintype.equivFin (MaxPairType G)).symm.injective
    apply Subtype.ext; exact Prod.ext hEq hR
  refine ⟨hgal, fun i j => ?_⟩
  intro U_i T_j
  have hUi_up : ∀ x y : Fin (maxPairCard G), x ∈ U_i → bicliqueLeft G x ⊆ bicliqueLeft G y → y ∈ U_i := by
    intro x y hx hsub
    have hmax : bicliqueRight (bicliqueAdj G) i = outCommon (bicliqueAdj G) (bicliqueLeft (bicliqueAdj G) i) :=
      (bicliqueAdj_isMax (bicliqueAdj G) i).1
    change x ∈ bicliqueRight (bicliqueAdj G) i at hx
    change y ∈ bicliqueRight (bicliqueAdj G) i
    rw [hmax, mem_outCommon] at hx ⊢
    intro t ht
    obtain ⟨w, hw⟩ := (bicliqueAdj_adj_iff G t x).mp (hx t ht)
    rw [bicliqueAdj_adj_iff]
    exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hsub (Finset.mem_inter.mp hw).2⟩⟩
  have hTj_down : ∀ x y : Fin (maxPairCard G), y ∈ T_j → bicliqueLeft G x ⊆ bicliqueLeft G y → x ∈ T_j := by
    intro x y hy hsub
    have hmax : bicliqueLeft (bicliqueAdj G) j = inCommon (bicliqueAdj G) (bicliqueRight (bicliqueAdj G) j) :=
      (bicliqueAdj_isMax (bicliqueAdj G) j).2
    change y ∈ bicliqueLeft (bicliqueAdj G) j at hy
    change x ∈ bicliqueLeft (bicliqueAdj G) j
    rw [hmax, mem_inCommon] at hy ⊢
    intro u hu
    obtain ⟨w, hw⟩ := (bicliqueAdj_adj_iff G y u).mp (hy u hu)
    rw [bicliqueAdj_adj_iff]
    exact ⟨w, Finset.mem_inter.mpr ⟨(hgal x y).mp hsub (Finset.mem_inter.mp hw).1, (Finset.mem_inter.mp hw).2⟩⟩
  refine ⟨hUi_up, hTj_down, ?_, ?_⟩
  · constructor
    · rintro ⟨w, hw⟩
      obtain ⟨hwU, hwT⟩ := Finset.mem_inter.mp hw
      let below : Finset (Fin (maxPairCard G)) :=
        U_i.filter fun x => bicliqueLeft G x ⊆ bicliqueLeft G w
      have hbelow_ne : below.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hwU, Finset.Subset.rfl⟩⟩
      obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image below (fun x => (bicliqueLeft G x).card) hbelow_ne
      obtain ⟨hmU, hm_sub_w⟩ := Finset.mem_filter.mp hm_mem
      refine ⟨m, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hmU, fun y hyU hy_sub_m => ?_⟩,
        hTj_down m w hwT hm_sub_w⟩⟩
      have hy_below : y ∈ below := Finset.mem_filter.mpr ⟨hyU, hy_sub_m.trans hm_sub_w⟩
      have hcard : (bicliqueLeft G m).card ≤ (bicliqueLeft G y).card := hm_min y hy_below
      exact hleft_inj y m (Finset.eq_of_subset_of_card_le hy_sub_m hcard)
    · rintro ⟨m, hm⟩
      obtain ⟨hm1, hm2⟩ := Finset.mem_inter.mp hm
      exact ⟨m, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hm1).1, hm2⟩⟩
  · constructor
    · rintro ⟨w, hw⟩
      obtain ⟨hwU, hwT⟩ := Finset.mem_inter.mp hw
      let above : Finset (Fin (maxPairCard G)) :=
        T_j.filter fun x => bicliqueLeft G w ⊆ bicliqueLeft G x
      have habove_ne : above.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hwT, Finset.Subset.rfl⟩⟩
      obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image above (fun x => (bicliqueLeft G x).card) habove_ne
      obtain ⟨hMT, hw_sub_M⟩ := Finset.mem_filter.mp hM_mem
      refine ⟨M, Finset.mem_inter.mpr ⟨hUi_up w M hwU hw_sub_M,
        Finset.mem_filter.mpr ⟨hMT, fun y hyT hM_sub_y => ?_⟩⟩⟩
      have hy_above : y ∈ above := Finset.mem_filter.mpr ⟨hyT, hw_sub_M.trans hM_sub_y⟩
      have hcard : (bicliqueLeft G y).card ≤ (bicliqueLeft G M).card := hM_max y hy_above
      exact hleft_inj y M (Finset.eq_of_subset_of_card_le hM_sub_y hcard).symm
    · rintro ⟨M, hM⟩
      obtain ⟨hM1, hM2⟩ := Finset.mem_inter.mp hM
      exact ⟨M, Finset.mem_inter.mpr ⟨hM1, (Finset.mem_filter.mp hM2).1⟩⟩

/-- Recursive forward (ending-walk) mask `A_v ⊆ Fin (2q + 1)` on `hostTower q hq ℓ` (`V50` §4.1). -/
noncomputable def hostFwdMask (q : ℕ) (hq : 2 ≤ q) :
    (ℓ : ℕ) → Fin (hostTowerCard q hq ℓ) → Finset (Fin (2 * q + 1))
  | 0, v => {v}
  | ℓ + 1, v => (bicliqueLeft (hostTower q hq ℓ) v).biUnion (hostFwdMask q hq ℓ)

/-- Recursive backward (starting-walk) mask `B_v ⊆ Fin (2q + 1)` on `hostTower q hq ℓ` (`V50` §4.1). -/
noncomputable def hostBwdMask (q : ℕ) (hq : 2 ≤ q) :
    (ℓ : ℕ) → Fin (hostTowerCard q hq ℓ) → Finset (Fin (2 * q + 1))
  | 0, v => {v}
  | ℓ + 1, v => (bicliqueRight (hostTower q hq ℓ) v).biUnion (hostBwdMask q hq ℓ)

private lemma hostMask_step_and_walk (q : ℕ) (hq : 2 ≤ q) :
    ∀ ℓ : ℕ,
      (∀ u v : Fin (hostTowerCard q hq ℓ), (hostTower q hq ℓ).adj u v = true →
        ∀ a ∈ hostFwdMask q hq ℓ u, ∃ a' ∈ hostFwdMask q hq ℓ v, (baseHost q hq).adj a a' = true) ∧
      (∀ u v : Fin (hostTowerCard q hq ℓ), (hostTower q hq ℓ).adj u v = true →
        ∀ b ∈ hostBwdMask q hq ℓ v, ∃ b' ∈ hostBwdMask q hq ℓ u, (baseHost q hq).adj b' b = true) ∧
      (∀ v : Fin (hostTowerCard q hq ℓ), ∀ a ∈ hostFwdMask q hq ℓ v, ∀ b ∈ hostBwdMask q hq ℓ v,
        (baseHost q hq).hasWalk ℓ a b) := by
  intro ℓ; induction ℓ with
  | zero =>
      refine ⟨fun u v huv a ha => ?_, fun u v huv b hb => ?_, fun v a ha b hb => ?_⟩
      · have ha' : a = u := Finset.mem_singleton.mp ha
        subst ha'
        exact ⟨v, Finset.mem_singleton_self v, huv⟩
      · have hb' : b = v := Finset.mem_singleton.mp hb
        subst hb'
        exact ⟨u, Finset.mem_singleton_self u, huv⟩
      · have ha' : a = v := Finset.mem_singleton.mp ha
        have hb' : b = v := Finset.mem_singleton.mp hb
        subst ha'; subst hb'; rfl
  | succ ℓ ih =>
      obtain ⟨ih_fwd, ih_bwd, ih_walk⟩ := ih
      refine ⟨fun u v huv a ha => ?_, fun u v huv b hb => ?_, fun v a ha b hb => ?_⟩
      · obtain ⟨z, hz⟩ := (bicliqueAdj_adj_iff (hostTower q hq ℓ) u v).mp huv
        obtain ⟨hzU, hzT⟩ := Finset.mem_inter.mp hz
        obtain ⟨x, hxT, hax⟩ := Finset.mem_biUnion.mp ha
        have hxz : (hostTower q hq ℓ).adj x z = true :=
          bicliqueAdj_complete (hostTower q hq ℓ) u hxT hzU
        obtain ⟨a', ha'z, haa'⟩ := ih_fwd x z hxz a hax
        exact ⟨a', Finset.mem_biUnion.mpr ⟨z, hzT, ha'z⟩, haa'⟩
      · obtain ⟨z, hz⟩ := (bicliqueAdj_adj_iff (hostTower q hq ℓ) u v).mp huv
        obtain ⟨hzU, hzT⟩ := Finset.mem_inter.mp hz
        obtain ⟨y, hyU, hby⟩ := Finset.mem_biUnion.mp hb
        have hzy : (hostTower q hq ℓ).adj z y = true :=
          bicliqueAdj_complete (hostTower q hq ℓ) v hzT hyU
        obtain ⟨b', hb'z, hb'b⟩ := ih_bwd z y hzy b hby
        exact ⟨b', Finset.mem_biUnion.mpr ⟨z, hzU, hb'z⟩, hb'b⟩
      · obtain ⟨x, hxT, hax⟩ := Finset.mem_biUnion.mp ha
        obtain ⟨y, hyU, hby⟩ := Finset.mem_biUnion.mp hb
        have hxy : (hostTower q hq ℓ).adj x y = true :=
          bicliqueAdj_complete (hostTower q hq ℓ) v hxT hyU
        obtain ⟨a', ha'y, haa'⟩ := ih_fwd x y hxy a hax
        exact ⟨a', haa', ih_walk y a' ha'y b hby⟩

private lemma baseHost_hasWalk_stepSum {q : ℕ} (hq : 2 ≤ q) :
    ∀ (ℓ : ℕ) (a b : Fin (2 * q + 1)), (baseHost q hq).hasWalk ℓ a b →
      ∃ s : ℕ, ℓ ≤ s ∧ s ≤ 2 * ℓ ∧ b.val = (a.val + s) % (2 * q + 1)
  | 0, a, b, h => by
      change a = b at h; subst h
      exact ⟨0, le_rfl, le_rfl, by rw [add_zero, Nat.mod_eq_of_lt a.isLt]⟩
  | ℓ + 1, a, b, ⟨w, haw, hwb⟩ => by
      simp only [baseHost, decide_eq_true_eq] at haw
      set d := (w.val + (2 * q + 1) - a.val) % (2 * q + 1)
      have hd : d = 1 ∨ d = 2 := haw
      have hw_eq : w.val = (a.val + d) % (2 * q + 1) := by
        have ha := a.isLt; have hw := w.isLt
        by_cases hle : a.val ≤ w.val
        · have hd_eq : d = w.val - a.val := by
            dsimp [d]
            rw [show w.val + (2 * q + 1) - a.val = (w.val - a.val) + (2 * q + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hd_eq, show a.val + (w.val - a.val) = w.val by omega, Nat.mod_eq_of_lt hw]
        · have hd_eq : d = w.val + (2 * q + 1) - a.val := by
            dsimp [d]; exact Nat.mod_eq_of_lt (by omega)
          rw [hd_eq, show a.val + (w.val + (2 * q + 1) - a.val) = w.val + (2 * q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hw]
      obtain ⟨s, hs1, hs2, hb_eq⟩ := baseHost_hasWalk_stepSum hq ℓ w b hwb
      refine ⟨d + s, by omega, by omega, ?_⟩
      rw [hb_eq, hw_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

/-- **All-`q` Mask-Sum Bound at `2q - 1` & No Full-to-Full Arc Theorem in `G_{2q}` (`V50` Thm 4.1):**
    For every `q ≥ 3`:
    1. Every vertex `v ∈ V(G_{2q - 1})` obeys `|A_v| + |B_v| ≤ 2q + 1`.
    2. Defining `F⁺ := {u ∈ V(G_{2q}) | A_u = univ}` and `F⁻ := {w ∈ V(G_{2q}) | B_w = univ}`,
       there are **ZERO arcs from `F⁺` to `F⁻`** in `G_{2q}`! -/
theorem depth_2q_no_full_to_full_arc {q : ℕ} (hq : 3 ≤ q) :
    let hq2 : 2 ≤ q := by omega
    (∀ v : Fin (hostTowerCard q hq2 (2 * q - 1)),
      (hostFwdMask q hq2 (2 * q - 1) v).card + (hostBwdMask q hq2 (2 * q - 1) v).card ≤ 2 * q + 1) ∧
    (∀ u w : Fin (hostTowerCard q hq2 (2 * q)),
      hostFwdMask q hq2 (2 * q) u = Finset.univ →
      hostBwdMask q hq2 (2 * q) w = Finset.univ →
      (hostTower q hq2 (2 * q)).adj u w = false) := by
  intro hq2
  have hmask_bd : ∀ v : Fin (hostTowerCard q hq2 (2 * q - 1)),
      (hostFwdMask q hq2 (2 * q - 1) v).card + (hostBwdMask q hq2 (2 * q - 1) v).card ≤ 2 * q + 1 := by
    intro v
    let shift : Fin (2 * q + 1) → Fin (2 * q + 1) :=
      fun a => ⟨(a.val + (2 * q - 2)) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩
    have hshift_inj : Function.Injective shift := by
      intro a b hab
      have hval := Fin.mk.inj hab
      have ha := a.isLt; have hb := b.isLt
      have hmod : a.val % (2 * q + 1) = b.val % (2 * q + 1) := by
        have h1 : ((a.val + (2 * q - 2)) % (2 * q + 1) + 3) % (2 * q + 1) =
            ((b.val + (2 * q - 2)) % (2 * q + 1) + 3) % (2 * q + 1) := by rw [hval]
        rw [Nat.mod_add_mod, Nat.mod_add_mod,
          show a.val + (2 * q - 2) + 3 = a.val + (2 * q + 1) by omega,
          show b.val + (2 * q - 2) + 3 = b.val + (2 * q + 1) by omega,
          Nat.add_mod_right, Nat.add_mod_right] at h1
        exact h1
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
      exact Fin.ext hmod
    have hdisj : Disjoint ((hostFwdMask q hq2 (2 * q - 1) v).image shift)
        (hostBwdMask q hq2 (2 * q - 1) v) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb1
      have hwalk := (hostMask_step_and_walk q hq2 (2 * q - 1)).2.2 v a ha _ hb2
      obtain ⟨s, hs1, hs2, hmod⟩ := baseHost_hasWalk_stepSum hq2 (2 * q - 1) a (shift a) hwalk
      dsimp only [shift] at hmod
      -- `a + s ≡ a + (2q - 2) (mod 2q + 1)` with `2q - 1 ≤ s ≤ 4q - 2`, impossible!
      have hdiff : ((a.val + s) % (2 * q + 1) + (2 * q + 1 - a.val)) % (2 * q + 1) =
          ((a.val + (2 * q - 2)) % (2 * q + 1) + (2 * q + 1 - a.val)) % (2 * q + 1) := by
        rw [← hmod]
      have haLt := a.isLt
      rw [Nat.mod_add_mod, Nat.mod_add_mod,
        show a.val + s + (2 * q + 1 - a.val) = s + (2 * q + 1) by omega,
        show a.val + (2 * q - 2) + (2 * q + 1 - a.val) = (2 * q - 2) + (2 * q + 1) by omega,
        Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 2 * q - 2 < 2 * q + 1)] at hdiff
      by_cases hs_lt : s < 2 * q + 1
      · rw [Nat.mod_eq_of_lt hs_lt] at hdiff; omega
      · rw [show s = (s - (2 * q + 1)) + (2 * q + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hdiff; omega
    have hunion := Finset.card_le_card (Finset.subset_univ
      ((hostFwdMask q hq2 (2 * q - 1) v).image shift ∪ hostBwdMask q hq2 (2 * q - 1) v))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hshift_inj,
      Finset.card_univ, Fintype.card_fin] at hunion
    exact hunion
  refine ⟨hmask_bd, fun u w hu hw => ?_⟩
  rw [Bool.eq_false_iff]
  intro huv
  -- Rewrite `2 * q` as `(2 * q - 1) + 1` cleanly via `h2q`.
  have h2q : 2 * q = (2 * q - 1) + 1 := by omega
  -- Transport `u, w, hu, hw, huv` across `h2q` via `subst`? Even cleaner: specialize on `ℓ = 2 * q - 1`!
  have hmain : ∀ (ℓ : ℕ) (hℓ : ℓ = 2 * q - 1)
      (u' w' : Fin (hostTowerCard q hq2 (ℓ + 1))),
      hostFwdMask q hq2 (ℓ + 1) u' = Finset.univ →
      hostBwdMask q hq2 (ℓ + 1) w' = Finset.univ →
      ¬(hostTower q hq2 (ℓ + 1)).adj u' w' = true := by
    rintro ℓ rfl u' w' hu' hw' huv'
    obtain ⟨v, hv⟩ := (bicliqueAdj_adj_iff (hostTower q hq2 (2 * q - 1)) u' w').mp huv'
    obtain ⟨hvU, hvT⟩ := Finset.mem_inter.mp hv
    -- Step 1: Every `a : Fin (2*q+1)` has `∃ a' ∈ A_v, G_0.adj a a'`, forcing `|A_v| ≥ q + 1`!
    have hAv_cover : ∀ a : Fin (2 * q + 1),
        ∃ a' ∈ hostFwdMask q hq2 (2 * q - 1) v, (baseHost q hq2).adj a a' = true := fun a => by
      have ha : a ∈ hostFwdMask q hq2 ((2 * q - 1) + 1) u' := hu' ▸ Finset.mem_univ a
      obtain ⟨x, hxT, hax⟩ := Finset.mem_biUnion.mp ha
      have hxv : (hostTower q hq2 (2 * q - 1)).adj x v = true :=
        bicliqueAdj_complete (hostTower q hq2 (2 * q - 1)) u' hxT hvU
      exact (hostMask_step_and_walk q hq2 (2 * q - 1)).1 x v hxv a hax
    have hBv_cover : ∀ b : Fin (2 * q + 1),
        ∃ b' ∈ hostBwdMask q hq2 (2 * q - 1) v, (baseHost q hq2).adj b' b = true := fun b => by
      have hb : b ∈ hostBwdMask q hq2 ((2 * q - 1) + 1) w' := hw' ▸ Finset.mem_univ b
      obtain ⟨y, hyU, hby⟩ := Finset.mem_biUnion.mp hb
      have hvy : (hostTower q hq2 (2 * q - 1)).adj v y = true :=
        bicliqueAdj_complete (hostTower q hq2 (2 * q - 1)) w' hvT hyU
      exact (hostMask_step_and_walk q hq2 (2 * q - 1)).2.1 v y hvy b hby
    let inc : Fin (2 * q + 1) → Fin (2 * q + 1) :=
      fun r => ⟨(r.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩
    have hinc_inj : Function.Injective inc := by
      intro r₁ r₂ heq
      have hval := Fin.mk.inj heq
      have h1 := r₁.isLt; have h2 := r₂.isLt
      have hmod : ((r₁.val + 1) % (2 * q + 1) + 2 * q) % (2 * q + 1) =
          ((r₂.val + 1) % (2 * q + 1) + 2 * q) % (2 * q + 1) := by rw [hval]
      rw [Nat.mod_add_mod, Nat.mod_add_mod,
        show r₁.val + 1 + 2 * q = r₁.val + (2 * q + 1) by omega,
        show r₂.val + 1 + 2 * q = r₂.val + (2 * q + 1) by omega,
        Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      exact Fin.ext hmod
    -- Independent-set bound on `C_{2q+1}`: `Y ∩ inc(Y) = ∅ → |Y| ≤ q`, so `|X| ≥ q + 1`!
    have hind_bound : ∀ X : Finset (Fin (2 * q + 1)),
        (∀ r : Fin (2 * q + 1), r ∈ X ∨ inc r ∈ X) → q + 1 ≤ X.card := fun X hX => by
      let Y := Finset.univ \ X
      have hdisj : Disjoint Y (Y.image inc) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨r, hrY, rfl⟩ := Finset.mem_image.mp hy2
        have hr_not : r ∉ X := (Finset.mem_sdiff.mp hrY).2
        have hinc_not : inc r ∉ X := (Finset.mem_sdiff.mp hy1).2
        rcases hX r with h | h
        · exact hr_not h
        · exact hinc_not h
      have hle := Finset.card_le_card (Finset.subset_univ (Y ∪ Y.image inc))
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinc_inj,
        Finset.card_univ, Fintype.card_fin] at hle
      have hY_card : Y.card = 2 * q + 1 - X.card := by
        have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
        simp only [Finset.card_univ, Fintype.card_fin] at hsum
        dsimp [Y]; omega
      have hX_le : X.card ≤ 2 * q + 1 := by
        simpa using Finset.card_le_card (Finset.subset_univ X)
      omega
    -- Elementary characterization of `baseHost` arcs: `b.val = (a.val + 1) % p ∨ b.val = (a.val + 2) % p`.
    have hbase_val : ∀ a b : Fin (2 * q + 1), (baseHost q hq2).adj a b = true →
        b.val = (a.val + 1) % (2 * q + 1) ∨ b.val = (a.val + 2) % (2 * q + 1) := by
      intro a b hab
      simp only [baseHost, decide_eq_true_eq] at hab
      have ha := a.isLt; have hb := b.isLt
      have hstep : ∀ d : ℕ, d < 2 * q + 1 → (b.val + (2 * q + 1) - a.val) % (2 * q + 1) = d →
          b.val = (a.val + d) % (2 * q + 1) := fun d hd h => by
        by_cases hle : a.val ≤ b.val
        · rw [show b.val + (2 * q + 1) - a.val = (b.val - a.val) + (2 * q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
          rw [show a.val + d = b.val by omega, Nat.mod_eq_of_lt hb]
        · rw [Nat.mod_eq_of_lt (by omega)] at h
          rw [show a.val + d = b.val + (2 * q + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      rcases hab with h1 | h2
      · exact Or.inl (hstep 1 (by omega) h1)
      · exact Or.inr (hstep 2 (by omega) h2)
    have hAv_ge : q + 1 ≤ (hostFwdMask q hq2 (2 * q - 1) v).card := by
      apply hind_bound
      intro r
      let a : Fin (2 * q + 1) := ⟨(r.val + 2 * q) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩
      obtain ⟨a', ha', haa'⟩ := hAv_cover a
      have hr := r.isLt
      rcases hbase_val a a' haa' with h1 | h2
      · left
        have heq : a' = r := by
          apply Fin.ext; rw [h1]; dsimp [a]
          rw [Nat.mod_add_mod, show r.val + 2 * q + 1 = r.val + (2 * q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        rwa [← heq]
      · right
        have heq : a' = inc r := by
          apply Fin.ext; rw [h2]; dsimp [a, inc]
          rw [Nat.mod_add_mod, show r.val + 2 * q + 2 = (r.val + 1) + (2 * q + 1) by omega,
            Nat.add_mod_right]
        rwa [← heq]
    have hBv_ge : q + 1 ≤ (hostBwdMask q hq2 (2 * q - 1) v).card := by
      apply hind_bound
      intro r
      let b : Fin (2 * q + 1) := ⟨(r.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩
      obtain ⟨b', hb', hb'b⟩ := hBv_cover b
      have hr := r.isLt; have hb'Lt := b'.isLt
      have hcancel : ∀ d : ℕ, d ≤ 2 → (r.val + 2) % (2 * q + 1) = (b'.val + d) % (2 * q + 1) →
          b'.val = (r.val + (2 - d)) % (2 * q + 1) := fun d hd heq => by
        have hadd : ((r.val + 2) % (2 * q + 1) + (2 * q + 1 - d)) % (2 * q + 1) =
            ((b'.val + d) % (2 * q + 1) + (2 * q + 1 - d)) % (2 * q + 1) := by rw [heq]
        rw [Nat.mod_add_mod, Nat.mod_add_mod,
          show b'.val + d + (2 * q + 1 - d) = b'.val + (2 * q + 1) by omega,
          show r.val + 2 + (2 * q + 1 - d) = (r.val + (2 - d)) + (2 * q + 1) by omega,
          Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hb'Lt] at hadd
        exact hadd.symm
      rcases hbase_val b' b hb'b with h1 | h2
      · right
        have heq : b' = inc r := Fin.ext (hcancel 1 (by omega) h1)
        rwa [← heq]
      · left
        have heq : b' = r := by
          have hv := hcancel 2 le_rfl h2
          rw [Nat.sub_self, add_zero, Nat.mod_eq_of_lt hr] at hv
          exact Fin.ext hv
        rwa [← heq]
    have hbd := hmask_bd v
    omega
  have hmain' : ∀ (m : ℕ), m = (2 * q - 1) + 1 →
      ∀ (u' w' : Fin (hostTowerCard q hq2 m)),
        hostFwdMask q hq2 m u' = Finset.univ →
        hostBwdMask q hq2 m w' = Finset.univ →
        ¬(hostTower q hq2 m).adj u' w' = true := by
    rintro m rfl u' w' hu' hw' huv'; exact hmain (2 * q - 1) rfl u' w' hu' hw' huv'
  exact hmain' (2 * q) h2q u w hu hw huv

/-! ==========================================================================
    Part 2 — Spin-Twisted Walk Operator & Bockstein Cohomology (`V51`)
    ========================================================================== -/

private lemma walkK_ext {n k : ℕ} {F : OrientedDigraph n} {w₁ w₂ : WalkK F k}
    (h : w₁.vert = w₂.vert) : w₁ = w₂ := by
  cases w₁; cases w₂; congr

private def walkSnoc' {n k : ℕ} {F : OrientedDigraph n} (w : WalkK F k) {u : Fin n}
    (he : F.adj (w.vert ⟨k, Nat.lt_succ_self k⟩) u = true) : WalkK F (k + 1) where
  vert := fun i => if h : i.val ≤ k then w.vert ⟨i.val, Nat.lt_succ_of_le h⟩ else u
  step := fun i => by
    have h1 : i.castSucc.val ≤ k := Nat.le_of_lt_succ i.isLt
    simp only [h1, ↓reduceDIte]
    by_cases h2 : i.succ.val ≤ k
    · simp only [h2, ↓reduceDIte]; exact w.step ⟨i.val, by simp at h2; omega⟩
    · simp only [h2, ↓reduceDIte]
      have hi : i.val = k := by simp at h2; omega
      have : (⟨i.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext hi
      rw [this]; exact he

private def walkCons' {n k : ℕ} {F : OrientedDigraph n} (w : WalkK F k) {u : Fin n}
    (he : F.adj u (w.vert 0) = true) : WalkK F (k + 1) where
  vert := fun i => Fin.cases u w.vert i
  step := fun i => by
    cases i using Fin.cases with
    | zero => exact he
    | succ j => exact w.step j

private def walkTrunc' {n k : ℕ} {F : OrientedDigraph n} (w : WalkK F (k + 1)) : WalkK F k where
  vert := fun i => w.vert i.castSucc
  step := fun i => w.step i.castSucc

/-- Periodic `k`-window starting at index `t` along a closed `m`-walk `W` (`hm : 0 < m`). -/
def periodicWindow {n m : ℕ} {F : OrientedDigraph n} (W : WalkK F m) (hm : 0 < m)
    (hclosed : W.vert ⟨m, Nat.lt_succ_self m⟩ = W.vert 0) (k : ℕ) (t : ℕ) : WalkK F k where
  vert := fun i => W.vert ⟨(t + i.val) % m, Nat.lt_succ_of_lt (Nat.mod_lt _ hm)⟩
  step := fun i => by
    set r := (t + i.val) % m
    have hr_lt : r < m := Nat.mod_lt _ hm
    have hs := W.step ⟨r, hr_lt⟩
    change F.adj (W.vert ⟨r, Nat.lt_succ_of_lt hr_lt⟩)
      (W.vert ⟨(t + (i.val + 1)) % m, Nat.lt_succ_of_lt (Nat.mod_lt _ hm)⟩) = true
    have hnext : (t + (i.val + 1)) % m = (r + 1) % m := by
      rw [← add_assoc, Nat.add_mod, Nat.add_mod r 1 m, Nat.mod_mod]
    have hcast : (⟨r, Nat.lt_succ_of_lt hr_lt⟩ : Fin (m + 1)) = (⟨r, hr_lt⟩ : Fin m).castSucc := rfl
    by_cases hlast : r + 1 < m
    · have hmod : (t + (i.val + 1)) % m = r + 1 := by rw [hnext, Nat.mod_eq_of_lt hlast]
      have hsucc : (⟨(t + (i.val + 1)) % m, Nat.lt_succ_of_lt (Nat.mod_lt _ hm)⟩ : Fin (m + 1)) =
          (⟨r, hr_lt⟩ : Fin m).succ := Fin.ext hmod
      rw [hcast, hsucc]; exact hs
    · have hrm : r + 1 = m := by omega
      have hmod : (t + (i.val + 1)) % m = 0 := by rw [hnext, hrm, Nat.mod_self]
      have hstep_m : W.vert (⟨r, hr_lt⟩ : Fin m).succ = W.vert 0 := by
        rw [show (⟨r, hr_lt⟩ : Fin m).succ = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext hrm]; exact hclosed
      rw [hstep_m] at hs
      have hsucc : (⟨(t + (i.val + 1)) % m, Nat.lt_succ_of_lt (Nat.mod_lt _ hm)⟩ : Fin (m + 1)) = 0 :=
        Fin.ext hmod
      rw [hcast, hsucc]; exact hs

lemma periodicWindow_shift {n m : ℕ} {F : OrientedDigraph n} (W : WalkK F m) (hm : 0 < m)
    (hclosed : W.vert ⟨m, Nat.lt_succ_self m⟩ = W.vert 0) (k t : ℕ) :
    IsWalkShift (periodicWindow W hm hclosed k t) (periodicWindow W hm hclosed k (t + 1)) := by
  refine ⟨periodicWindow W hm hclosed (k + 1) t, fun _ => rfl, fun i => ?_⟩
  dsimp [periodicWindow]
  congr 1; apply Fin.ext; dsimp; congr 1; omega

lemma periodicWindow_mod {n m : ℕ} {F : OrientedDigraph n} (W : WalkK F m) (hm : 0 < m)
    (hclosed : W.vert ⟨m, Nat.lt_succ_self m⟩ = W.vert 0) (k t : ℕ) :
    periodicWindow W hm hclosed k (t % m) = periodicWindow W hm hclosed k t := by
  apply walkK_ext; funext i; dsimp [periodicWindow]
  congr 1; apply Fin.ext; dsimp
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Total integer step sum around a closed `m`-walk `W` under `c : WalkK F k → Fin (2q + 1)`. -/
def closedWalkStepSum {n q k m : ℕ} {F : OrientedDigraph n}
    (c : WalkK F k → Fin (2 * q + 1)) (W : WalkK F m) (hm : 0 < m)
    (hclosed : W.vert ⟨m, Nat.lt_succ_self m⟩ = W.vert 0) : ℤ :=
  ∑ j : Fin m, circleStep q (c (periodicWindow W hm hclosed k j.val))
    (c (periodicWindow W hm hclosed k (j.val + 1)))

/-- Integer winding number `wind_c(W) = closedWalkStepSum / (2q + 1)` around a closed walk `W`. -/
def closedWalkWind {n q k m : ℕ} {F : OrientedDigraph n}
    (c : WalkK F k → Fin (2 * q + 1)) (W : WalkK F m) (hm : 0 < m)
    (hclosed : W.vert ⟨m, Nat.lt_succ_self m⟩ = W.vert 0) : ℤ :=
  closedWalkStepSum c W hm hclosed / ((2 * q + 1 : ℕ) : ℤ)

/-- Wrap indicator `wrap(a, b) ∈ {0, 1}`: `1` iff `a + circleStep(a, b) ≥ 2q + 1`. -/
def circleWrap (q : ℕ) (a b : Fin (2 * q + 1)) : ℤ :=
  if ((2 * q + 1 : ℕ) : ℤ) ≤ (a.val : ℤ) + circleStep q a b then 1 else 0

lemma circleWrap_eq_sub {q : ℕ} (hq : 2 ≤ q) {a b : Fin (2 * q + 1)}
    (hab : (baseHost q hq).adj a b = true) :
    (a.val : ℤ) + circleStep q a b - (b.val : ℤ) = ((2 * q + 1 : ℕ) : ℤ) * circleWrap q a b := by
  have hdvd := circleStep_mod hq hab
  have hbd := circleStep_bounds q a b
  have haZ : (a.val : ℤ) < ((2 * q + 1 : ℕ) : ℤ) := by exact_mod_cast a.isLt
  have hbZ : (b.val : ℤ) < ((2 * q + 1 : ℕ) : ℤ) := by exact_mod_cast b.isLt
  have hp_pos : (5 : ℤ) ≤ ((2 * q + 1 : ℕ) : ℤ) := by omega
  obtain ⟨r, hr⟩ := hdvd
  unfold circleWrap
  split_ifs with hge
  · have hr_eq : r = -1 := by nlinarith
    rw [hr_eq] at hr; linarith
  · have hr_eq : r = 0 := by nlinarith
    rw [hr_eq] at hr; linarith

lemma closedWalkStepSum_eq_mul_wrap {n q k m : ℕ} (hq : 2 ≤ q) {F : OrientedDigraph n}
    (c : WalkK F k → Fin (2 * q + 1)) (hc : IsWalkHom F (baseHost q hq) k c)
    (W : WalkK F m) (hm : 0 < m) (hclosed : W.vert ⟨m, Nat.lt_succ_self m⟩ = W.vert 0) :
    closedWalkStepSum c W hm hclosed =
      ((2 * q + 1 : ℕ) : ℤ) * ∑ j : Fin m,
        circleWrap q (c (periodicWindow W hm hclosed k j.val))
          (c (periodicWindow W hm hclosed k (j.val + 1))) := by
  -- Telescope `∑_j (c(W_j) - c(W_{j+1})) = 0`!
  let val (t : ℕ) : ℤ := ((c (periodicWindow W hm hclosed k t)).val : ℤ)
  have hval_m : val m = val 0 := by
    dsimp [val]; rw [← periodicWindow_mod W hm hclosed k m, Nat.mod_self]
  have htel : ∑ j : Fin m, (val j.val - val (j.val + 1)) = 0 := by
    have hsum : ∀ t : ℕ, ∑ j ∈ Finset.range t, (val j - val (j + 1)) = val 0 - val t := fun t => by
      induction t with
      | zero => simp
      | succ t iht => rw [Finset.sum_range_succ, iht]; ring
    rw [Fin.sum_univ_eq_sum_range (fun j => val j - val (j + 1)), hsum m, hval_m, sub_self]
  have hpt : ∀ j : Fin m,
      circleStep q (c (periodicWindow W hm hclosed k j.val))
        (c (periodicWindow W hm hclosed k (j.val + 1))) + (val j.val - val (j.val + 1)) =
      ((2 * q + 1 : ℕ) : ℤ) * circleWrap q (c (periodicWindow W hm hclosed k j.val))
        (c (periodicWindow W hm hclosed k (j.val + 1))) := fun j => by
    have hadj := hc _ _ (periodicWindow_shift W hm hclosed k j.val)
    have h1 := circleWrap_eq_sub hq hadj
    dsimp [val]; push_cast at h1 ⊢; linarith only [h1]
  have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hpt j)
  rw [Finset.sum_add_distrib, htel, add_zero, ← Finset.mul_sum] at htot
  exact htot

/-- **Exact Winding-1 Rigidity for All Short Closed Walks `q + 1 ≤ m ≤ 2q` (`V51` Thm 2.1):**
    For any `q ≥ 2`, `k ≥ 0`, any `k`-walk coloring `c : WalkK F k → Fin (2q + 1)` into `baseHost q hq`,
    and ANY closed `m`-walk `W` in `F` of length `q + 1 ≤ m ≤ 2q`, the exact step sum is `2q + 1`,
    i.e., `closedWalkWind c W = 1`, independent of `c` and `k`! -/
theorem qfree_closed_walk_winding_one_le_2q {n q k m : ℕ} (hq : 2 ≤ q) {F : OrientedDigraph n}
    (c : WalkK F k → Fin (2 * q + 1)) (hc : IsWalkHom F (baseHost q hq) k c)
    (W : WalkK F m) (hm1 : q + 1 ≤ m) (hm2 : m ≤ 2 * q)
    (hclosed : W.vert ⟨m, Nat.lt_succ_self m⟩ = W.vert 0) :
    let hm : 0 < m := by omega
    closedWalkStepSum c W hm hclosed = ((2 * q + 1 : ℕ) : ℤ) ∧
    closedWalkWind c W hm hclosed = 1 := by
  intro hm
  have hwrap := closedWalkStepSum_eq_mul_wrap hq c hc W hm hclosed
  set w : ℤ := ∑ j : Fin m, circleWrap q (c (periodicWindow W hm hclosed k j.val))
    (c (periodicWindow W hm hclosed k (j.val + 1)))
  have hlo : (m : ℤ) ≤ closedWalkStepSum c W hm hclosed := by
    calc (m : ℤ) = ∑ _j : Fin m, (1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => (circleStep_bounds q _ _).1
  have hhi : closedWalkStepSum c W hm hclosed ≤ 2 * (m : ℤ) := by
    calc _ ≤ ∑ _j : Fin m, (2 : ℤ) := Finset.sum_le_sum fun j _ => (circleStep_bounds q _ _).2
      _ = 2 * (m : ℤ) := by simp [mul_comm]
  have hm1Z : (q : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast hm1
  have hm2Z : (m : ℤ) ≤ 2 * (q : ℤ) := by exact_mod_cast hm2
  have hpZ : ((2 * q + 1 : ℕ) : ℤ) = 2 * (q : ℤ) + 1 := by push_cast; ring
  rw [hpZ] at hwrap
  have hw_eq : w = 1 := by nlinarith
  have hstep : closedWalkStepSum c W hm hclosed = ((2 * q + 1 : ℕ) : ℤ) := by
    rw [hwrap, hw_eq, mul_one, ← hpZ]
  refine ⟨hstep, ?_⟩
  unfold closedWalkWind
  rw [hstep, Int.ediv_self (by omega)]

/-- Canonical equivalence indexing `WalkK F k` by `Fin (walkKCard F k)`. -/
noncomputable def walkKOfFin {n k : ℕ} (F : OrientedDigraph n) (idx : Fin (walkKCard F k)) : WalkK F k :=
  let e : Fin (walkKCard F k) ≃
      { f : Fin (k + 1) → Fin n // ∀ i : Fin k, F.adj (f i.castSucc) (f i.succ) = true } :=
    (Fintype.equivFin _).symm
  ⟨(e idx).1, (e idx).2⟩

/-- Spin-twisted walk operator `P_hat(u, v) = (-1)^{wrap(c(u), c(v))} * P(u, v)` on `L^k(F)`. -/
noncomputable def spinTwistedOp {n q k : ℕ} (F : OrientedDigraph n)
    (c : WalkK F k → Fin (2 * q + 1))
    (P : Matrix (Fin (walkKCard F k)) (Fin (walkKCard F k)) ℝ) :
    Matrix (Fin (walkKCard F k)) (Fin (walkKCard F k)) ℝ :=
  Matrix.of fun u v =>
    (-1 : ℝ) ^ (circleWrap q (c (walkKOfFin F u)) (c (walkKOfFin F v))).toNat * P u v

private lemma matrix_pow_apply_eq_sum_walks {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) : ∀ (m : ℕ) (u v : α),
    (M ^ (m + 1)) u v =
      ∑ f : Fin m → α,
        M u (if h : 0 < m then f ⟨0, h⟩ else v) *
        ∏ j : Fin m, M (f j) (if h : j.val + 1 < m then f ⟨j.val + 1, h⟩ else v) := by
  intro m
  induction m with
  | zero =>
      intro u v
      simp only [zero_add, pow_one, lt_self_iff_false, ↓reduceDIte, Finset.univ_eq_empty,
        Finset.prod_empty, mul_one, Fintype.sum_unique]
  | succ m ih =>
      intro u v
      rw [pow_succ', Matrix.mul_apply]
      have hrew : ∀ w : α, (M ^ (m + 1)) w v =
          ∑ g : Fin m → α, M w (if h : 0 < m then g ⟨0, h⟩ else v) *
            ∏ j : Fin m, M (g j) (if h : j.val + 1 < m then g ⟨j.val + 1, h⟩ else v) :=
        fun w => ih w v
      simp_rw [hrew, Finset.mul_sum]
      let e : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) :=
        { toFun := fun ⟨w, g⟩ i => Fin.cases w g i
          invFun := fun f => (f 0, fun j => f j.succ)
          left_inv := fun ⟨w, g⟩ => by simp
          right_inv := fun f => by funext i; cases i using Fin.cases <;> simp }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun ⟨w, g⟩ _ => ?_
      change M u w * (M w (if h : 0 < m then g ⟨0, h⟩ else v) *
          ∏ j : Fin m, M (g j) (if h : j.val + 1 < m then g ⟨j.val + 1, h⟩ else v)) =
        M u (if h : 0 < m + 1 then Fin.cases w g ⟨0, h⟩ else v) *
          ∏ j : Fin (m + 1), M (Fin.cases w g j) (if h : j.val + 1 < m + 1 then Fin.cases w g ⟨j.val + 1, h⟩ else v)
      rw [dite_eq_left (Nat.zero_lt_succ m), Fin.prod_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      congr 2
      · by_cases hm : 0 < m
        · have h1 : (0 : Fin (m + 1)).val + 1 < m + 1 := by simp; omega
          simp only [hm, h1, ↓reduceDIte]
          have : (⟨(0 : Fin (m + 1)).val + 1, h1⟩ : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).succ := rfl
          rw [this, Fin.cases_succ]
        · have h1 : ¬((0 : Fin (m + 1)).val + 1 < m + 1) := by simp; omega
          simp only [hm, h1, ↓reduceDIte]
      · refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j.val + 1 < m
        · have hj' : j.succ.val + 1 < m + 1 := by simp; omega
          simp only [hj, hj', ↓reduceDIte]
          have : (⟨j.succ.val + 1, hj'⟩ : Fin (m + 1)) = (⟨j.val + 1, hj⟩ : Fin m).succ := Fin.ext rfl
          rw [this, Fin.cases_succ]
        · have hj' : ¬(j.succ.val + 1 < m + 1) := by simp; omega
          simp only [hj, hj', ↓reduceDIte]

private lemma spinTwisted_trace_add_eq_zero_of_odd_wind {n q k m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    {F : OrientedDigraph n} (c : WalkK F k → Fin (2 * q + 1))
    (_hc : IsWalkHom F (baseHost q hq) k c)
    (P : Matrix (Fin (walkKCard F k)) (Fin (walkKCard F k)) ℝ)
    (hsupp : ∀ u v, P u v ≠ 0 → IsWalkShift (walkKOfFin F u) (walkKOfFin F v))
    (hodd_or_none : ∀ (W : WalkK F m) (hclosed : W.vert ⟨m, Nat.lt_succ_self m⟩ = W.vert 0),
      Odd (∑ j : Fin m, (circleWrap q (c (periodicWindow W (by omega) hclosed k j.val))
        (c (periodicWindow W (by omega) hclosed k (j.val + 1)))).toNat)) :
    Matrix.trace (P ^ m) + Matrix.trace (spinTwistedOp F c P ^ m) = 0 := by
  cases m with
  | zero => omega
  | succ m' =>
  simp only [Matrix.trace, Matrix.diag_apply, matrix_pow_apply_eq_sum_walks]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun f _ => ?_
  -- Define the cyclic `(m'+1)`-sequence of `WalkK F k` vertices `seq t`.
  let seq (t : ℕ) : Fin (walkKCard F k) :=
    if h : t % (m' + 1) = 0 then u else f ⟨t % (m' + 1) - 1, by have := Nat.mod_lt t (by omega : 0 < m' + 1); omega⟩
  have hprod_eq : ∀ M : Matrix (Fin (walkKCard F k)) (Fin (walkKCard F k)) ℝ,
      M u (if h : 0 < m' then f ⟨0, h⟩ else u) *
        ∏ j : Fin m', M (f j) (if h : j.val + 1 < m' then f ⟨j.val + 1, h⟩ else u) =
      ∏ t : Fin (m' + 1), M (seq t.val) (seq (t.val + 1)) := fun M => by
    rw [Fin.prod_univ_succ]
    congr 1
    · have hs0 : seq 0 = u := by simp [seq]
      have hs1 : seq 1 = if h : 0 < m' then f ⟨0, h⟩ else u := by
        dsimp [seq]
        by_cases h0 : 0 < m'
        · have h1 : 1 % (m' + 1) = 1 := Nat.mod_eq_of_lt (by omega)
          simp [h1, h0]
        · have hm0 : m' = 0 := by omega
          subst hm0; simp
      change M u (if h : 0 < m' then f ⟨0, h⟩ else u) = M (seq 0) (seq 1)
      rw [hs0, hs1]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hsj : seq j.succ.val = f j := by
        dsimp [seq]
        have hmod : (j.val + 1) % (m' + 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp [hmod]
      have hsn : seq (j.succ.val + 1) = if h : j.val + 1 < m' then f ⟨j.val + 1, h⟩ else u := by
        dsimp [seq]
        by_cases hj : j.val + 1 < m'
        · have hmod : (j.val + 1 + 1) % (m' + 1) = j.val + 2 := Nat.mod_eq_of_lt (by omega)
          simp [hmod, hj]
        · have hjm : j.val + 1 = m' := by omega
          have hmod : (j.val + 1 + 1) % (m' + 1) = 0 := by rw [hjm, Nat.mod_self]
          simp [hmod, hj]
      rw [hsj, hsn]
  rw [hprod_eq P, hprod_eq (spinTwistedOp F c P)]
  by_cases hzero : ∃ t : Fin (m' + 1), P (seq t.val) (seq (t.val + 1)) = 0
  · obtain ⟨t0, ht0⟩ := hzero
    have h1 : ∏ t : Fin (m' + 1), P (seq t.val) (seq (t.val + 1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t0) ht0
    have h2 : ∏ t : Fin (m' + 1), spinTwistedOp F c P (seq t.val) (seq (t.val + 1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t0) (by simp [spinTwistedOp, ht0])
    rw [h1, h2, add_zero]
  · push Not at hzero
    have hshift : ∀ t : ℕ, IsWalkShift (walkKOfFin F (seq t)) (walkKOfFin F (seq (t + 1))) := fun t => by
      have ht_mod : seq t = seq (t % (m' + 1)) := by dsimp [seq]; simp
      have ht1_mod : seq (t + 1) = seq ((t % (m' + 1)) + 1) := by
        have hmod : (t + 1) % (m' + 1) = (t % (m' + 1) + 1) % (m' + 1) :=
          (Nat.mod_add_mod t (m' + 1) 1).symm
        dsimp only [seq]; simp only [hmod]
      rw [ht_mod, ht1_mod]
      exact hsupp _ _ (hzero ⟨t % (m' + 1), Nat.mod_lt _ (Nat.zero_lt_succ m')⟩)
    -- Build the closed `(m'+1)`-walk `W` in `F` whose periodic `k`-windows ARE `walkKOfFin F (seq t)`!
    let W : WalkK F (m' + 1) :=
      { vert := fun i => (walkKOfFin F (seq i.val)).vert 0
        step := fun i => by
          obtain ⟨w, hw1, hw2⟩ := hshift i.val
          have h1 := hw1 0; have h2 := hw2 0
          change F.adj ((walkKOfFin F (seq i.val)).vert 0) ((walkKOfFin F (seq (i.val + 1))).vert 0) = true
          rw [h1, h2]; exact w.step 0 }
    have hclosed : W.vert ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ = W.vert 0 := by
      dsimp [W, seq]; simp
    have hwin_eq : ∀ t : ℕ, periodicWindow W (Nat.zero_lt_succ m') hclosed k t = walkKOfFin F (seq t) := by
      intro t; apply walkK_ext; funext i
      -- Prove `(walkKOfFin F (seq t)).vert i = (walkKOfFin F (seq (t + i.val))).vert 0` by induction on `i.val`!
      have hrec : ∀ (d : ℕ) (hd : d ≤ k) (s : ℕ),
          (walkKOfFin F (seq (s + d))).vert 0 = (walkKOfFin F (seq s)).vert ⟨d, by omega⟩ := fun d => by
        induction d with
        | zero => intro _ _; rfl
        | succ d ihd =>
            intro hd s
            obtain ⟨w, hw1, hw2⟩ := hshift s
            have h1 := ihd (by omega) (s + 1)
            rw [show s + 1 + d = s + (d + 1) by omega] at h1
            rw [h1, hw2 ⟨d, by omega⟩,
              show (⟨d, by omega⟩ : Fin (k + 1)).succ = (⟨d + 1, by omega⟩ : Fin (k + 1)).castSucc from Fin.ext rfl,
              ← hw1 ⟨d + 1, by omega⟩]
      dsimp [periodicWindow, W]
      have hseq_mod : seq ((t + i.val) % (m' + 1)) = seq (t + i.val) := by dsimp [seq]; simp
      rw [hseq_mod, hrec i.val (Nat.le_of_lt_succ i.isLt) t]
    -- Factor out the product of spin signs `(-1)^{∑ wrap}`!
    have hspin : ∏ t : Fin (m' + 1), spinTwistedOp F c P (seq t.val) (seq (t.val + 1)) =
        (-1 : ℝ) ^ (∑ t : Fin (m' + 1),
          (circleWrap q (c (walkKOfFin F (seq t.val))) (c (walkKOfFin F (seq (t.val + 1))))).toNat) *
        ∏ t : Fin (m' + 1), P (seq t.val) (seq (t.val + 1)) := by
      simp only [spinTwistedOp, Matrix.of_apply, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hspin]
    have hodd := hodd_or_none W hclosed
    simp_rw [hwin_eq] at hodd
    rw [hodd.neg_one_pow]; ring

/-- **Spin-Twisted Double-Girth Trace Annihilation (`V51` Thm 2.1):**
    On ANY `QFree(q)` digraph `F` (`q ≥ 2`), ANY `k`-walk coloring `c : WalkK F k → Fin (2q + 1)`
    into `baseHost q hq`, and ANY transition operator `P` supported on `L^k(F)`:
    `tr(P^m) + tr(P_hat^m) = 0` for EVERY `1 ≤ m ≤ 2q`! -/
theorem spinTwisted_doubleGirth_trace_annihilation {n q k : ℕ} (hq : 2 ≤ q)
    {F : OrientedDigraph n} (hfree : ¬F.hasDirectedCycleLe q)
    (c : WalkK F k → Fin (2 * q + 1)) (hc : IsWalkHom F (baseHost q hq) k c)
    (P : Matrix (Fin (walkKCard F k)) (Fin (walkKCard F k)) ℝ)
    (hsupp : ∀ u v, P u v ≠ 0 → IsWalkShift (walkKOfFin F u) (walkKOfFin F v))
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * q) :
    Matrix.trace (P ^ m) + Matrix.trace (spinTwistedOp F c P ^ m) = 0 := by
  refine spinTwisted_trace_add_eq_zero_of_odd_wind hq hm1 c hc P hsupp fun W hclosed => ?_
  by_cases hmq : m ≤ q
  · -- Contradiction: `W` yields a closed walk of length `1 ≤ m ≤ q` in `F`!
    exfalso
    have hwalk : ∀ (t : ℕ) (ht : t ≤ m), F.hasWalk t (W.vert 0) (W.vert ⟨t, by omega⟩) := fun t => by
      induction t with
      | zero => intro _; rfl
      | succ t iht =>
          intro ht
          exact F.hasWalk_trans (iht (by omega)) ⟨W.vert ⟨t + 1, by omega⟩, W.step ⟨t, by omega⟩, rfl⟩
    have hcyc := hwalk m le_rfl
    rw [hclosed] at hcyc
    exact hfree ⟨m, hm1, hmq, W.vert 0, hcyc⟩
  · have hstep := (qfree_closed_walk_winding_one_le_2q hq c hc W (by omega) hm2 hclosed).1
    have hwrap := closedWalkStepSum_eq_mul_wrap hq c hc W (by omega) hclosed
    have hsum1 : ∑ j : Fin m, circleWrap q (c (periodicWindow W (by omega) hclosed k j.val))
        (c (periodicWindow W (by omega) hclosed k (j.val + 1))) = 1 := by
      have hp : (0 : ℤ) < ((2 * q + 1 : ℕ) : ℤ) := by omega
      nlinarith only [hstep, hwrap, hp]
    have htoNat : ((∑ j : Fin m, (circleWrap q (c (periodicWindow W (by omega) hclosed k j.val))
        (c (periodicWindow W (by omega) hclosed k (j.val + 1)))).toNat : ℕ) : ℤ) = 1 := by
      rw [Nat.cast_sum, ← hsum1]
      refine Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (by unfold circleWrap; split_ifs <;> omega)
    have hnat1 : ∑ j : Fin m, (circleWrap q (c (periodicWindow W (by omega) hclosed k j.val))
        (c (periodicWindow W (by omega) hclosed k (j.val + 1)))).toNat = 1 := by
      exact_mod_cast htoNat
    rw [hnat1]; exact odd_one

/-- **Spin-Twisted `(2q + 1)`-Order Trace Annihilation on Ruling-Set Colorings (`V51` Thm 2.2):**
    If `c` obeys the ruling-set no-all-step-2 condition (every closed `(2q + 1)`-walk contains at least
    one step of length `1`), then trace annihilation upgrades unconditionally to `1 ≤ m ≤ 2q + 1`! -/
theorem spinTwisted_rulingSet_trace_annihilation_2q_add_one {n q k : ℕ} (hq : 2 ≤ q)
    {F : OrientedDigraph n} (hfree : ¬F.hasDirectedCycleLe q)
    (c : WalkK F k → Fin (2 * q + 1)) (hc : IsWalkHom F (baseHost q hq) k c)
    (hruling : ∀ (W : WalkK F (2 * q + 1)) (hclosed : W.vert ⟨2 * q + 1, Nat.lt_succ_self _⟩ = W.vert 0),
      ∃ j : Fin (2 * q + 1),
        circleStep q (c (periodicWindow W (by omega) hclosed k j.val))
          (c (periodicWindow W (by omega) hclosed k (j.val + 1))) = 1)
    (P : Matrix (Fin (walkKCard F k)) (Fin (walkKCard F k)) ℝ)
    (hsupp : ∀ u v, P u v ≠ 0 → IsWalkShift (walkKOfFin F u) (walkKOfFin F v))
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * q + 1) :
    Matrix.trace (P ^ m) + Matrix.trace (spinTwistedOp F c P ^ m) = 0 := by
  by_cases hle : m ≤ 2 * q
  · exact spinTwisted_doubleGirth_trace_annihilation hq hfree c hc P hsupp hm1 hle
  · have hmeq : m = 2 * q + 1 := by omega
    subst hmeq
    refine spinTwisted_trace_add_eq_zero_of_odd_wind hq (by omega) c hc P hsupp fun W hclosed => ?_
    obtain ⟨j0, hj0⟩ := hruling W hclosed
    have hwrap := closedWalkStepSum_eq_mul_wrap hq c hc W (by omega) hclosed
    set w : ℤ := ∑ j : Fin (2 * q + 1),
      circleWrap q (c (periodicWindow W (by omega) hclosed k j.val))
        (c (periodicWindow W (by omega) hclosed k (j.val + 1)))
    have hlo : ((2 * q + 1 : ℕ) : ℤ) ≤ closedWalkStepSum c W (by omega) hclosed := by
      calc ((2 * q + 1 : ℕ) : ℤ) = ∑ _j : Fin (2 * q + 1), (1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => (circleStep_bounds q _ _).1
    have hhi : closedWalkStepSum c W (by omega) hclosed < 2 * ((2 * q + 1 : ℕ) : ℤ) := by
      calc closedWalkStepSum c W (by omega) hclosed
          < ∑ _j : Fin (2 * q + 1), (2 : ℤ) :=
            Finset.sum_lt_sum (fun j _ => (circleStep_bounds q _ _).2) ⟨j0, Finset.mem_univ j0, by omega⟩
        _ = 2 * ((2 * q + 1 : ℕ) : ℤ) := by simp [mul_comm]
    have hw1 : w = 1 := by nlinarith
    have htoNat : ((∑ j : Fin (2 * q + 1), (circleWrap q (c (periodicWindow W (by omega) hclosed k j.val))
        (c (periodicWindow W (by omega) hclosed k (j.val + 1)))).toNat : ℕ) : ℤ) = 1 := by
      rw [Nat.cast_sum, ← hw1]
      refine Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (by unfold circleWrap; split_ifs <;> omega)
    have hnat1 : ∑ j : Fin (2 * q + 1), (circleWrap q (c (periodicWindow W (by omega) hclosed k j.val))
        (c (periodicWindow W (by omega) hclosed k (j.val + 1)))).toNat = 1 := by
      exact_mod_cast htoNat
    rw [hnat1]; exact odd_one

/-- **Repaired Wielandt Perron-Exclusion Theorem (`V51` Thm 2.3):**
    For ANY strongly connected row-stochastic matrix `P` (`m > 0`) and ANY `±1`-sign twist `ε`,
    if there exists a positive-weight closed walk with odd winding (`∏ ε = -1`), then `1` is NOT
    an eigenvalue of the sign-twisted matrix `P_hat(i, j) = ε(i, j) * P(i, j)`. -/
theorem spinTwisted_one_not_eigenvalue_of_odd_winding {m : ℕ} (hm : 0 < m)
    (P : Matrix (Fin m) (Fin m) ℝ) (hP_nn : ∀ i j, 0 ≤ P i j) (hP_row : ∀ i, ∑ j, P i j = 1)
    (hSC : ∀ i j : Fin m, ∃ (L : ℕ) (p : Fin (L + 1) → Fin m),
      p 0 = i ∧ p ⟨L, Nat.lt_succ_self L⟩ = j ∧ ∀ t : Fin L, 0 < P (p t.castSucc) (p t.succ))
    (ε : Fin m → Fin m → ℝ) (hε : ∀ i j, ε i j = 1 ∨ ε i j = -1)
    (L : ℕ) (γ : Fin (L + 1) → Fin m) (hγ_closed : γ ⟨L, Nat.lt_succ_self L⟩ = γ 0)
    (hγ_pos : ∀ t : Fin L, 0 < P (γ t.castSucc) (γ t.succ))
    (hγ_odd : ∏ t : Fin L, ε (γ t.castSucc) (γ t.succ) = -1) :
    let Phat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => ε i j * P i j
    ∀ x : Fin m → ℝ, Phat.mulVec x = x → x = 0 := by
  intro Phat x hx
  by_contra hx_ne
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) hne
  set M : ℝ := |x i₀|
  have hM_pos : 0 < M := by
    have : ∃ i, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx_ne (funext hall)
    obtain ⟨i, hi⟩ := this
    exact lt_of_lt_of_le (abs_pos.mpr hi) (hi₀_max i (Finset.mem_univ i))
  -- Key step propagation: if `|x i| = M` and `0 < P i j`, then `x j = ε i j * x i` and `|x j| = M`!
  have hprop : ∀ i j : Fin m, |x i| = M → 0 < P i j → x j = ε i j * x i ∧ |x j| = M := by
    intro i j hiM hPij
    have hε2 : ∀ a b, ε a b * ε a b = 1 := fun a b => by rcases hε a b with h | h <;> rw [h] <;> norm_num
    have habs_ε : ∀ a b, |ε a b| = 1 := fun a b => by rcases hε a b with h | h <;> rw [h] <;> norm_num
    have hrow_eq : ∑ k : Fin m, P i k * (ε i k * x k) = x i := by
      have h1 := congrFun hx i
      simp only [Phat, Matrix.mulVec, dotProduct, Matrix.of_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun k _ => by ring
    have hle_M : ∀ k : Fin m, |ε i k * x k| ≤ M := fun k => by
      rw [abs_mul, habs_ε, one_mul]; exact hi₀_max k (Finset.mem_univ k)
    rcases eq_or_eq_neg_of_abs_eq hiM with hpos | hneg
    · -- `x i = M`: `∑_k P i k * (M - ε i k * x k) = 0`!
      have hsum0 : ∑ k : Fin m, P i k * (M - ε i k * x k) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP_row i, one_mul, hrow_eq, hpos, sub_self]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (hP_nn i k) (by linarith [(abs_le.mp (hle_M k)).2])).mp hsum0 j (Finset.mem_univ j)
      have hεxj : ε i j * x j = M := by
        rcases mul_eq_zero.mp hterm0 with h | h
        · linarith
        · linarith
      have hxj : x j = ε i j * x i := by
        rw [hpos, ← hεxj, ← mul_assoc, hε2 i j, one_mul]
      exact ⟨hxj, by rw [hxj, abs_mul, habs_ε, one_mul, hiM]⟩
    · -- `x i = -M`: `∑_k P i k * (M + ε i k * x k) = 0`!
      have hsum0 : ∑ k : Fin m, P i k * (M + ε i k * x k) = 0 := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP_row i, one_mul, hrow_eq, hneg]; ring
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (hP_nn i k) (by linarith [(abs_le.mp (hle_M k)).1])).mp hsum0 j (Finset.mem_univ j)
      have hεxj : ε i j * x j = -M := by
        rcases mul_eq_zero.mp hterm0 with h | h
        · linarith
        · linarith
      have hxj : x j = ε i j * x i := by
        rw [hneg, ← hεxj, ← mul_assoc, hε2 i j, one_mul]
      exact ⟨hxj, by rw [hxj, abs_mul, habs_ε, one_mul, hiM]⟩
  -- Propagate `|x| = M` from `i₀` to `γ 0` via strong connectivity!
  obtain ⟨K, p, hp0, hpK, hp_pos⟩ := hSC i₀ (γ 0)
  have hreach : ∀ t : Fin (K + 1), |x (p t)| = M := by
    intro ⟨t, ht⟩
    induction t with
    | zero => change |x (p 0)| = M; rw [hp0]
    | succ t iht =>
        have hprev := iht (by omega)
        exact (hprop (p ⟨t, by omega⟩) (p ⟨t + 1, ht⟩) hprev (hp_pos ⟨t, by omega⟩)).2
  have hγ0_M : |x (γ 0)| = M := by rw [← hpK]; exact hreach ⟨K, Nat.lt_succ_self K⟩
  -- Propagate `x (γ t) = (∏_{j < t} ε(γ j, γ(j+1))) * x (γ 0)` around `γ`!
  have hloop : ∀ (t : ℕ) (ht : t ≤ L),
      x (γ ⟨t, by omega⟩) = (∏ j ∈ Finset.range t,
        if hj : j < L then ε (γ ⟨j, by omega⟩) (γ ⟨j + 1, by omega⟩) else 1) * x (γ 0) ∧
      |x (γ ⟨t, by omega⟩)| = M := fun t => by
    induction t with
    | zero => intro _; simp [hγ0_M]
    | succ t iht =>
        intro ht
        obtain ⟨hx_t, hM_t⟩ := iht (by omega)
        have hstep := hprop (γ ⟨t, by omega⟩) (γ ⟨t + 1, by omega⟩) hM_t (hγ_pos ⟨t, by omega⟩)
        refine ⟨?_, hstep.2⟩
        rw [hstep.1, hx_t, Finset.prod_range_succ, dite_eq_left (by omega : t < L)]; ring
  have hL := (hloop L le_rfl).1
  have hprod_eq : (∏ j ∈ Finset.range L,
      if hj : j < L then ε (γ ⟨j, by omega⟩) (γ ⟨j + 1, by omega⟩) else 1) =
      ∏ t : Fin L, ε (γ t.castSucc) (γ t.succ) := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun t _ => by rw [dite_eq_left t.isLt]; rfl
  rw [hγ_closed, hprod_eq, hγ_odd] at hL
  have hxγ0 : x (γ 0) = 0 := by linarith
  rw [hxγ0, abs_zero] at hγ0_M
  linarith

/-- Truncate a `k`-walk `f` to its `r`-edge prefix (`hr : r ≤ k`). -/
def walkPrefix {n k r : ℕ} {F : OrientedDigraph n} (hr : r ≤ k) (f : WalkK F k) : WalkK F r where
  vert := fun i => f.vert ⟨i.val, by omega⟩
  step := fun i => f.step ⟨i.val, by omega⟩

private def walkAppend' {n : ℕ} {F : OrientedDigraph n} {t₁ t₂ : ℕ}
    (w₁ : WalkK F t₁) (w₂ : WalkK F t₂)
    (hmid : w₁.vert ⟨t₁, Nat.lt_succ_self t₁⟩ = w₂.vert 0) : WalkK F (t₁ + t₂) where
  vert := fun i => if h : i.val ≤ t₁ then w₁.vert ⟨i.val, by omega⟩ else w₂.vert ⟨i.val - t₁, by omega⟩
  step := fun i => by
    by_cases h1 : i.val + 1 ≤ t₁
    · simp only [Fin.val_castSucc, Fin.val_succ, show i.val ≤ t₁ by omega, h1, ↓reduceDIte]
      exact w₁.step ⟨i.val, by omega⟩
    · by_cases h2 : i.val ≤ t₁
      · have heq : i.val = t₁ := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, heq, le_refl, show ¬(t₁ + 1 ≤ t₁) by omega, ↓reduceDIte]
        have hw1 : w₁.vert ⟨t₁, by omega⟩ = w₂.vert 0 := hmid
        rw [hw1]
        have hs := w₂.step ⟨0, by omega⟩
        have hsucc : (⟨t₁ + 1 - t₁, by omega⟩ : Fin (t₂ + 1)) = (⟨0, by omega⟩ : Fin t₂).succ :=
          Fin.ext (by dsimp; omega)
        rw [hsucc]; exact hs
      · simp only [Fin.val_castSucc, Fin.val_succ, h2, show ¬(i.val + 1 ≤ t₁) by omega, ↓reduceDIte]
        have hs := w₂.step ⟨i.val - t₁, by omega⟩
        have hcast : (⟨i.val - t₁, by omega⟩ : Fin (t₂ + 1)) = (⟨i.val - t₁, by omega⟩ : Fin t₂).castSucc := rfl
        have hsucc : (⟨i.val + 1 - t₁, by omega⟩ : Fin (t₂ + 1)) = (⟨i.val - t₁, by omega⟩ : Fin t₂).succ :=
          Fin.ext (by dsimp; omega)
        rw [hcast, hsucc]; exact hs

private lemma slideWindow_vert {n k : ℕ} {F : OrientedDigraph n}
    (h f : WalkK F k) (hmid : h.vert ⟨k, Nat.lt_succ_self k⟩ = f.vert 0) (j : Fin (k + 1)) (i : Fin (k + 1)) :
    (slideWindow h f hmid j).vert i =
      if hle : j.val + i.val ≤ k then h.vert ⟨j.val + i.val, by omega⟩
      else f.vert ⟨j.val + i.val - k, by omega⟩ := rfl

private lemma walkStepShift_id {n q k : ℕ} {F : OrientedDigraph n}
    (c : WalkK F k → Fin (2 * q + 1)) {v w : Fin n}
    (h f : WalkK F k) (hh : h.vert ⟨k, Nat.lt_succ_self k⟩ = v)
    (hf : f.vert 0 = w) (he : F.adj v w = true) :
    let h_e : WalkK F k :=
      let hs := walkSnoc' h (hh.symm ▸ he)
      ⟨fun i => hs.vert i.succ, fun i => hs.step i.succ⟩
    let ef : WalkK F k := walkTrunc' (walkCons' f (hf.symm ▸ he))
    circleStep q (c h) (c h_e) +
      windowStepSum c h_e f (by dsimp [h_e, walkSnoc']; rw [dite_eq_right (by omega)]; exact hf.symm) =
    windowStepSum c h ef hh + circleStep q (c ef) (c f) := by
  intro h_e ef
  have hhef : h.vert ⟨k, Nat.lt_succ_self k⟩ = ef.vert 0 := hh
  let hf1 := walkAppend' (walkSnoc' h (hh.symm ▸ he)) f (by dsimp [walkSnoc']; rw [dite_eq_right (by omega)]; exact hf.symm)
  let W (j : Fin (k + 2)) : WalkK F k :=
    { vert := fun i => hf1.vert ⟨j.val + i.val, by omega⟩
      step := fun i => by
        have hs := hf1.step ⟨j.val + i.val, by omega⟩
        have h1 : (⟨j.val + i.val, by omega⟩ : Fin (k + 1 + k)).castSucc = ⟨j.val + i.val, by omega⟩ := rfl
        have h2 : (⟨j.val + i.val, by omega⟩ : Fin (k + 1 + k)).succ = ⟨j.val + (i.val + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [h1, h2] at hs }
  have hW_left : ∀ j : Fin (k + 1),
      W j.succ = slideWindow h_e f (by dsimp [h_e, walkSnoc']; rw [dite_eq_right (by omega)]; exact hf.symm) j := by
    intro j; apply walkK_ext; funext i
    rw [slideWindow_vert]
    dsimp [W, hf1, walkAppend', h_e, walkSnoc']
    by_cases h1 : j.val + i.val ≤ k
    · simp only [h1, show j.val + 1 + i.val ≤ k + 1 by omega, ↓reduceDIte]
      by_cases h2 : j.val + i.val + 1 ≤ k
      · simp only [h2, show j.val + 1 + i.val ≤ k by omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [h2, show ¬(j.val + 1 + i.val ≤ k) by omega, ↓reduceDIte]
    · simp only [h1, show ¬(j.val + 1 + i.val ≤ k + 1) by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
  have hW_right : ∀ j : Fin (k + 1), W j.castSucc = slideWindow h ef hhef j := by
    intro j; apply walkK_ext; funext i
    rw [slideWindow_vert h ef hhef j i]
    dsimp [W, hf1, walkAppend', ef, walkTrunc', walkCons', walkSnoc']
    by_cases h1 : j.val + i.val ≤ k
    · simp only [h1, show j.val + i.val ≤ k + 1 by omega, ↓reduceDIte]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val + i.val ≤ k + 1
      · have heq : j.val + i.val = k + 1 := by omega
        simp only [heq, le_refl, ↓reduceDIte]
        have hfin : (⟨k + 1 - k, by omega⟩ : Fin (k + 2)) = (0 : Fin (k + 1)).succ := Fin.ext (by simp)
        rw [hfin, Fin.cases_succ, hf]
      · simp only [h2, ↓reduceDIte]
        have hfin : (⟨j.val + i.val - k, by omega⟩ : Fin (k + 2)) = (⟨j.val + i.val - k - 1, by omega⟩ : Fin (k + 1)).succ :=
          Fin.ext (by dsimp; omega)
        rw [hfin, Fin.cases_succ]; exact congrArg f.vert (Fin.ext (by dsimp; omega))
  have hW0 : W 0 = h := by
    rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, hW_right 0]
    apply walkK_ext; funext i; rw [slideWindow_vert h ef hhef 0 i]; simp [show i.val ≤ k by omega]
  have hW1 : W ⟨1, by omega⟩ = h_e := by
    rw [show (⟨1, by omega⟩ : Fin (k + 2)) = (0 : Fin (k + 1)).succ from rfl, hW_left 0]
    apply walkK_ext; funext i; rw [slideWindow_vert]; simp [show i.val ≤ k by omega]
  have hWk : W ⟨k, by omega⟩ = ef := by
    rw [show (⟨k, by omega⟩ : Fin (k + 2)) = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc from rfl,
      hW_right ⟨k, Nat.lt_succ_self k⟩]
    apply walkK_ext; funext i; rw [slideWindow_vert h ef hhef ⟨k, Nat.lt_succ_self k⟩ i]
    by_cases hi : i.val = 0
    · simp only [hi, add_zero, le_refl, ↓reduceDIte]
      have h0 : i = 0 := Fin.ext hi
      exact hhef.trans (congrArg ef.vert h0.symm)
    · simp only [show ¬(k + i.val ≤ k) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hWk1 : W ⟨k + 1, by omega⟩ = f := by
    rw [show (⟨k + 1, by omega⟩ : Fin (k + 2)) = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ from rfl,
      hW_left ⟨k, Nat.lt_succ_self k⟩]
    apply walkK_ext; funext i; rw [slideWindow_vert]
    by_cases hi : i.val = 0
    · simp only [hi, add_zero, le_refl, ↓reduceDIte]
      have h0 : i = 0 := Fin.ext hi
      dsimp [h_e, walkSnoc']; rw [dite_eq_right (by omega)]
      exact hf.symm.trans (congrArg f.vert h0.symm)
    · simp only [show ¬(k + i.val ≤ k) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  let term (j : Fin (k + 1)) : ℤ := circleStep q (c (W j.castSucc)) (c (W j.succ))
  have hLHS : ∑ j : Fin (k + 1), term j =
      circleStep q (c h) (c h_e) +
        windowStepSum c h_e f (by dsimp [h_e, walkSnoc']; rw [dite_eq_right (by omega)]; exact hf.symm) := by
    rw [Fin.sum_univ_succ]
    congr 1
    · dsimp [term]
      have h1fin : (1 : Fin (k + 2)) = ⟨1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega : (1 : ℕ) < k + 2))
      rw [h1fin, hW0, hW1]
    · unfold windowStepSum; exact Finset.sum_congr rfl fun j _ => by dsimp [term]; rw [hW_left, hW_left]
  have hRHS : ∑ j : Fin (k + 1), term j = windowStepSum c h ef hh + circleStep q (c ef) (c f) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · change ∑ j : Fin k, term j.castSucc = windowStepSum c h ef hhef
      unfold windowStepSum
      exact Finset.sum_congr rfl fun j _ => by
        dsimp [term]
        rw [hW_right j.castSucc, show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl, hW_right j.succ]
    · dsimp [term]
      have hlast0 : (Fin.last k).castSucc = ⟨k, by omega⟩ := rfl
      have hlast1 : Fin.last (k + 1) = ⟨k + 1, by omega⟩ := rfl
      rw [hlast0, hlast1, hWk, hWk1]
  linarith

/-- **Bockstein / `r`-Jet Integral Cocycle Descent Equivalence (`V51` Thm 3.1 & `V53` Thm C2(1)):**
    For any `q ≥ 2`, `r ≤ k`, any digraph `F` with `δ^+(F), δ^-(F) ≥ 1`, and any `k`-walk coloring
    `c : WalkK F k → Fin (2q + 1)` into `baseHost q hq`:
    1. All `r`-prefix alternating rectangles vanish (`altRectDiff = 0` whenever `f₁, f₂` share their
       first `r` edges) **iff** `windowStepSum c h f` splits additively as `A h (walkPrefix hr f) + B f`.
    2. Whenever this holds, there exists an **integral 1-cocycle** `φ : WalkK F (r + 1) → ℤ` on the
       `(r + 1)`-walks of `F` such that for EVERY closed walk `W` of length `m ≥ 1`,
       `closedWalkWind c W = ∑ j : Fin m, φ (periodicWindow W (r + 1) j)`! -/
theorem bockstein_descends_iff_prefix_rect_zero {n q k r : ℕ} (hq : 2 ≤ q) (hr : r ≤ k)
    {F : OrientedDigraph n}
    (hout : ∀ v : Fin n, ∃ u, F.adj v u = true) (hin : ∀ v : Fin n, ∃ u, F.adj u v = true)
    (c : WalkK F k → Fin (2 * q + 1)) (hc : IsWalkHom F (baseHost q hq) k c) :
    ((∀ (v : Fin n) (h₁ h₂ f₁ f₂ : WalkK F k)
        (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
        (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
        walkPrefix hr f₁ = walkPrefix hr f₂ →
        altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0) ↔
      (∃ (A : WalkK F k → WalkK F r → ℤ) (B : WalkK F k → ℤ),
        ∀ (h f : WalkK F k) (hmid : h.vert ⟨k, Nat.lt_succ_self k⟩ = f.vert 0),
          windowStepSum c h f hmid = A h (walkPrefix hr f) + B f)) ∧
    ((∀ (v : Fin n) (h₁ h₂ f₁ f₂ : WalkK F k)
        (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
        (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
        walkPrefix hr f₁ = walkPrefix hr f₂ →
        altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0) →
      ∃ φ : WalkK F (r + 1) → ℤ,
        ∀ (m : ℕ) (W : WalkK F m) (hm : 0 < m) (hclosed : W.vert ⟨m, Nat.lt_succ_self m⟩ = W.vert 0),
          closedWalkWind c W hm hclosed = ∑ j : Fin m, φ (periodicWindow W hm hclosed (r + 1) j.val)) := by
  -- Helper: extend any `r`-walk forward to a `k`-walk, and find a `k`-walk ending at any vertex `v`.
  have hex_end : ∀ (t : ℕ) (v : Fin n), ∃ h : WalkK F t, h.vert ⟨t, Nat.lt_succ_self t⟩ = v := fun t => by
    induction t with
    | zero => intro v; exact ⟨⟨fun _ => v, fun i => Fin.elim0 i⟩, rfl⟩
    | succ t iht =>
        intro v; obtain ⟨u, huv⟩ := hin v; obtain ⟨h, hhu⟩ := iht u
        exact ⟨walkSnoc' h (hhu.symm ▸ huv), by dsimp [walkSnoc']; rw [dite_eq_right (by omega)]⟩
  have hex_ext : ∀ (d : ℕ) (π : WalkK F r), ∃ f : WalkK F (r + d),
      ∀ i : Fin (r + 1), f.vert ⟨i.val, by omega⟩ = π.vert i := fun d => by
    induction d with
    | zero => intro π; exact ⟨π, fun _ => rfl⟩
    | succ d ihd =>
        intro π; obtain ⟨f, hf⟩ := ihd π
        obtain ⟨u, hu⟩ := hout (f.vert ⟨r + d, Nat.lt_succ_self _⟩)
        refine ⟨walkSnoc' f hu, fun i => ?_⟩
        dsimp [walkSnoc']; rw [dite_eq_left (by omega)]; exact hf i
  have hex_fut : ∀ π : WalkK F r, ∃ f : WalkK F k, walkPrefix hr f = π := fun π => by
    obtain ⟨f0, hf0⟩ := hex_ext (k - r) π
    let f : WalkK F k :=
      { vert := fun i => f0.vert ⟨i.val, by omega⟩
        step := fun i => f0.step ⟨i.val, by omega⟩ }
    exact ⟨f, walkK_ext (funext fun i => hf0 i)⟩
  choose hRef hhRef using hex_end k
  choose fRef hfRef using hex_fut
  have hiff : (∀ (v : Fin n) (h₁ h₂ f₁ f₂ : WalkK F k)
        (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
        (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
        walkPrefix hr f₁ = walkPrefix hr f₂ →
        altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0) ↔
      (∃ (A : WalkK F k → WalkK F r → ℤ) (B : WalkK F k → ℤ),
        ∀ (h f : WalkK F k) (hmid : h.vert ⟨k, Nat.lt_succ_self k⟩ = f.vert 0),
          windowStepSum c h f hmid = A h (walkPrefix hr f) + B f) := by
    constructor
    · intro hrect
      let A (h : WalkK F k) (π : WalkK F r) : ℤ :=
        if hm : h.vert ⟨k, Nat.lt_succ_self k⟩ = (fRef π).vert 0 then
          windowStepSum c h (fRef π) hm
        else 0
      let B (f : WalkK F k) : ℤ :=
        let π := walkPrefix hr f
        windowStepSum c (hRef (f.vert 0)) f (hhRef (f.vert 0)) -
        windowStepSum c (hRef (f.vert 0)) (fRef π)
          ((hhRef (f.vert 0)).trans (congrArg (fun w => w.vert 0) (hfRef π)).symm)
      refine ⟨A, B, fun h f hmid => ?_⟩
      set π := walkPrefix hr f
      have hfRef0 : (fRef π).vert 0 = f.vert 0 := congrArg (fun w => w.vert 0) (hfRef π)
      have hm_eq : h.vert ⟨k, Nat.lt_succ_self k⟩ = (fRef π).vert 0 := hmid.trans hfRef0.symm
      have hΔ := hrect (f.vert 0) h (hRef (f.vert 0)) f (fRef π) hmid (hhRef (f.vert 0)) rfl hfRef0
        (hfRef π).symm
      unfold altRectDiff at hΔ
      dsimp only [A, B]; rw [dite_eq_left hm_eq]; linarith
    · rintro ⟨A, B, hAB⟩ v h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 hpre
      unfold altRectDiff
      rw [hAB h₁ f₁, hAB h₂ f₂, hAB h₁ f₂, hAB h₂ f₁, hpre]; ring
  refine ⟨hiff, fun hrect => ?_⟩
  -- Construct the integral 1-cocycle `φ : WalkK F (r + 1) → ℤ` directly (`V53` Thm C2 proof)!
  let p0 : ℤ := ((2 * q + 1 : ℕ) : ℤ)
  have hp0_pos : 0 < p0 := by dsimp [p0]; omega
  let g (h : WalkK F k) (π : WalkK F r) (hm : h.vert ⟨k, Nat.lt_succ_self k⟩ = π.vert 0) : ℤ :=
    ((c (fRef π)).val : ℤ) -
      windowStepSum c h (fRef π) (hm.trans (congrArg (fun w => w.vert 0) (hfRef π)).symm)
  -- For any `(r + 1)`-walk `e`, let `π` be its `r`-prefix, `π'` its `r`-suffix, `e₀ = (e.vert 0 → e.vert 1)`.
  let ePre (e : WalkK F (r + 1)) : WalkK F r := walkTrunc' e
  let eSuf (e : WalkK F (r + 1)) : WalkK F r :=
    { vert := fun i => e.vert i.succ, step := fun i => e.step i.succ }
  -- Define `S(e)` using the canonical history `hRef (e.vert 0)` and prove it is `h`-independent and `p0 ∣ S(e)`!
  let Sval (e : WalkK F (r + 1)) (h : WalkK F k) (hh : h.vert ⟨k, Nat.lt_succ_self k⟩ = e.vert 0) : ℤ :=
    let he := e.step 0
    let h_e : WalkK F k :=
      let hs := walkSnoc' h (hh.symm ▸ he)
      ⟨fun i => hs.vert i.succ, fun i => hs.step i.succ⟩
    g h_e (eSuf e) (by dsimp [h_e, walkSnoc', eSuf]; rw [dite_eq_right (by omega)]) -
      g h (ePre e) hh - circleStep q (c h) (c h_e)
  have hS_indep_and_dvd : ∀ (e : WalkK F (r + 1)) (h : WalkK F k)
      (hh : h.vert ⟨k, Nat.lt_succ_self k⟩ = e.vert 0),
      Sval e h hh = Sval e (hRef (e.vert 0)) (hhRef (e.vert 0)) ∧ p0 ∣ Sval e h hh := by
    intro e h hh
    let he : F.adj (e.vert 0) (e.vert 1) = true := e.step 0
    let f' : WalkK F k := fRef (eSuf e)
    have hf'0 : f'.vert 0 = e.vert 1 := congrArg (fun w => w.vert 0) (hfRef (eSuf e))
    let f : WalkK F k := walkTrunc' (walkCons' f' (hf'0.symm ▸ he))
    have hf_pre : walkPrefix hr f = ePre e := by
      apply walkK_ext; funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i' =>
          have h1 : (walkPrefix hr f).vert i'.succ = f'.vert ⟨i'.val, by omega⟩ := rfl
          have h2 : (walkPrefix hr f').vert i'.castSucc = (eSuf e).vert i'.castSucc :=
            congrArg (fun w => w.vert i'.castSucc) (hfRef (eSuf e))
          exact h1.trans h2
    -- Prove for ANY `h₁` ending at `e.vert 0`, `Sval e h₁ hh₁` equals an `h₁`-independent `p0`-multiple!
    have hformula : ∀ (h₁ : WalkK F k) (hh₁ : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = e.vert 0),
        Sval e h₁ hh₁ =
          (((c f').val : ℤ) - ((c f).val : ℤ) - circleStep q (c f) (c f')) +
          ((((c f).val : ℤ) - ((c (fRef (ePre e))).val : ℤ)) -
            (windowStepSum c (hRef (e.vert 0)) f (hhRef (e.vert 0)) -
              windowStepSum c (hRef (e.vert 0)) (fRef (ePre e))
                ((hhRef (e.vert 0)).trans (congrArg (fun w => w.vert 0) (hfRef (ePre e))).symm))) := by
      intro h₁ hh₁
      have hsh := walkStepShift_id c h₁ f' hh₁ hf'0 he
      have hΔ := hrect (e.vert 0) h₁ (hRef (e.vert 0)) f (fRef (ePre e)) hh₁ (hhRef (e.vert 0))
        rfl (congrArg (fun w => w.vert 0) (hfRef (ePre e))) (hf_pre.trans (hfRef (ePre e)).symm)
      unfold altRectDiff at hΔ
      let h1_e : WalkK F k :=
        let hs := walkSnoc' h₁ (hh₁.symm ▸ he)
        ⟨fun i => hs.vert i.succ, fun i => hs.step i.succ⟩
      have hsh' : circleStep q (c h₁) (c h1_e) +
            windowStepSum c h1_e f' (by dsimp [h1_e, walkSnoc']; rw [dite_eq_right (by omega)]; exact hf'0.symm) =
          windowStepSum c h₁ f (hh₁.trans rfl) + circleStep q (c f) (c f') := hsh
      have hgoal_eq : Sval e h₁ hh₁ =
          ((c f').val : ℤ) - windowStepSum c h1_e f' (by dsimp [h1_e, walkSnoc']; rw [dite_eq_right (by omega)]; exact hf'0.symm) -
          (((c (fRef (ePre e))).val : ℤ) - windowStepSum c h₁ (fRef (ePre e))
            (hh₁.trans (congrArg (fun w => w.vert 0) (hfRef (ePre e))).symm)) -
          circleStep q (c h₁) (c h1_e) := rfl
      rw [hgoal_eq]
      linarith only [hsh', hΔ]
    have hEq := (hformula h hh).trans (hformula (hRef (e.vert 0)) (hhRef (e.vert 0))).symm
    refine ⟨hEq, ?_⟩
    rw [hformula h hh]
    have hd1 : p0 ∣ (((c f').val : ℤ) - ((c f).val : ℤ) - circleStep q (c f) (c f')) :=
      circleStep_mod hq (hc f f' ⟨walkCons' f' (hf'0.symm ▸ he), fun _ => rfl, fun _ => rfl⟩)
    have hd2 : p0 ∣ (((c f).val : ℤ) - ((c (hRef (e.vert 0))).val : ℤ) -
        windowStepSum c (hRef (e.vert 0)) f (hhRef (e.vert 0))) :=
      windowStepSum_mod hq c hc _ f _
    have hd3 : p0 ∣ (((c (fRef (ePre e))).val : ℤ) - ((c (hRef (e.vert 0))).val : ℤ) -
        windowStepSum c (hRef (e.vert 0)) (fRef (ePre e))
          ((hhRef (e.vert 0)).trans (congrArg (fun w => w.vert 0) (hfRef (ePre e))).symm)) :=
      windowStepSum_mod hq c hc _ (fRef (ePre e)) _
    have hd23 : p0 ∣ ((((c f).val : ℤ) - ((c (fRef (ePre e))).val : ℤ)) -
        (windowStepSum c (hRef (e.vert 0)) f (hhRef (e.vert 0)) -
          windowStepSum c (hRef (e.vert 0)) (fRef (ePre e))
            ((hhRef (e.vert 0)).trans (congrArg (fun w => w.vert 0) (hfRef (ePre e))).symm))) := by
      have hsub := dvd_sub hd2 hd3
      convert hsub using 1; ring
    exact dvd_add hd1 hd23
  let φ (e : WalkK F (r + 1)) : ℤ := -(Sval e (hRef (e.vert 0)) (hhRef (e.vert 0)) / p0)
  refine ⟨φ, fun m W hm hclosed => ?_⟩
  -- For each `t : ℕ`, let `h_t` be the periodic `k`-window ENDING at `W.vert (t % m)`!
  -- Specifically, `shift_offset = m - (k % m)` ensures `(t + shift_offset + k) % m = t % m`!
  set off : ℕ := m - (k % m)
  have hoff_mod : ∀ t : ℕ, (t + off + k) % m = t % m := fun t => by
    have hkm : k % m < m := Nat.mod_lt k hm
    have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    have h1 : t + off + k = t + m * (k / m + 1) := by rw [mul_add, mul_one]; omega
    rw [h1, Nat.add_mul_mod_self_left]
  let ht (t : ℕ) : WalkK F k := periodicWindow W hm hclosed k (t + off)
  let πt (t : ℕ) : WalkK F r := periodicWindow W hm hclosed r t
  let et (t : ℕ) : WalkK F (r + 1) := periodicWindow W hm hclosed (r + 1) t
  have hht_end : ∀ t : ℕ, (ht t).vert ⟨k, Nat.lt_succ_self k⟩ = (et t).vert 0 := fun t => by
    dsimp [ht, et, periodicWindow]
    congr 1; apply Fin.ext; exact hoff_mod t
  have hht_next : ∀ t : ℕ,
      let hs := walkSnoc' (ht t) ((hht_end t).symm ▸ (et t).step 0)
      (⟨fun i => hs.vert i.succ, fun i => hs.step i.succ⟩ : WalkK F k) = ht (t + 1) := fun t => by
    apply walkK_ext; funext i
    dsimp [walkSnoc', ht, et, periodicWindow]
    by_cases hi : i.val + 1 ≤ k
    · simp only [hi, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; congr 1; omega
    · simp only [hi, ↓reduceDIte]
      have hik : i.val = k := by omega
      congr 1; apply Fin.ext; dsimp
      rw [Nat.mod_eq_of_lt (by omega : 1 < r + 1 + 1), hik,
        show t + 1 + off + k = (t + 1) + off + k by omega, hoff_mod (t + 1)]
  have hstep_t : ∀ t : ℕ,
      g (ht (t + 1)) (πt (t + 1)) (hht_end (t + 1)) - g (ht t) (πt t) (hht_end t) -
        circleStep q (c (ht t)) (c (ht (t + 1))) = -p0 * φ (et t) := fun t => by
    have h1 := (hS_indep_and_dvd (et t) (ht t) (hht_end t)).1
    have h2 := (hS_indep_and_dvd (et t) (hRef ((et t).vert 0)) (hhRef ((et t).vert 0))).2
    have hmul : -p0 * φ (et t) = Sval (et t) (hRef ((et t).vert 0)) (hhRef ((et t).vert 0)) := by
      dsimp [φ]; rw [mul_neg, neg_mul, neg_neg, Int.mul_ediv_cancel' h2]
    rw [hmul, ← h1]
    dsimp only [Sval]
    have hePre : ePre (et t) = πt t := rfl
    have heSuf : eSuf (et t) = πt (t + 1) := by
      apply walkK_ext; funext i; dsimp [eSuf, et, πt, periodicWindow]
      congr 1; apply Fin.ext; dsimp; congr 1; omega
    have hEq_g : ∀ (a b : WalkK F k) (pa pb : WalkK F r)
        (ha : a.vert ⟨k, Nat.lt_succ_self k⟩ = pa.vert 0)
        (hb : b.vert ⟨k, Nat.lt_succ_self k⟩ = pb.vert 0),
        a = b → pa = pb → g a pa ha = g b pb hb := by
      rintro a _ pa _ ha hb rfl rfl; rfl
    have hSufEnd :
        (⟨fun i => (walkSnoc' (ht t) ((hht_end t).symm ▸ (et t).step 0)).vert i.succ,
          fun i => (walkSnoc' (ht t) ((hht_end t).symm ▸ (et t).step 0)).step i.succ⟩ : WalkK F k).vert
            ⟨k, Nat.lt_succ_self k⟩ = (eSuf (et t)).vert 0 := by
      dsimp [walkSnoc', eSuf]; rw [dite_eq_right (by omega)]
    rw [hEq_g _ (ht (t + 1)) (eSuf (et t)) (πt (t + 1)) hSufEnd (hht_end (t + 1)) (hht_next t) heSuf,
      hEq_g (ht t) (ht t) (ePre (et t)) (πt t) (hht_end t) (hht_end t) rfl hePre, hht_next t]
  -- Telescope over `j : Fin m`!
  have htel : ∑ j : Fin m, (g (ht (j.val + 1)) (πt (j.val + 1)) (hht_end (j.val + 1)) -
      g (ht j.val) (πt j.val) (hht_end j.val)) = 0 := by
    let gv (t : ℕ) : ℤ := g (ht t) (πt t) (hht_end t)
    have hsum : ∀ s : ℕ, ∑ j ∈ Finset.range s, (gv (j + 1) - gv j) = gv s - gv 0 := fun s => by
      induction s with
      | zero => simp
      | succ s ihs => rw [Finset.sum_range_succ, ihs]; ring
    have hgm : gv m = gv 0 := by
      dsimp [gv]
      have hht_m : ht m = ht 0 := by
        dsimp [ht]; rw [← periodicWindow_mod W hm hclosed k (m + off),
          ← periodicWindow_mod W hm hclosed k (0 + off)]
        congr 1; rw [zero_add, Nat.add_mod_left]
      have hπt_m : πt m = πt 0 := by
        dsimp [πt]; rw [← periodicWindow_mod W hm hclosed r m, Nat.mod_self]
      have : ∀ (a b : WalkK F k) (pa pb : WalkK F r)
          (ha : a.vert ⟨k, Nat.lt_succ_self k⟩ = pa.vert 0)
          (hb : b.vert ⟨k, Nat.lt_succ_self k⟩ = pb.vert 0),
          a = b → pa = pb → g a pa ha = g b pb hb := by
        rintro a _ pa _ ha hb rfl rfl; rfl
      exact this _ _ _ _ (hht_end m) (hht_end 0) hht_m hπt_m
    rw [Fin.sum_univ_eq_sum_range (fun j => gv (j + 1) - gv j), hsum m, hgm, sub_self]
  have hshift_sum : ∑ j : Fin m, circleStep q (c (ht j.val)) (c (ht (j.val + 1))) =
      closedWalkStepSum c W hm hclosed := by
    unfold closedWalkStepSum
    let σ : Fin m ≃ Fin m :=
      { toFun := fun j => ⟨(j.val + off) % m, Nat.mod_lt _ hm⟩
        invFun := fun j => ⟨(j.val + (k % m)) % m, Nat.mod_lt _ hm⟩
        left_inv := fun j => by
          apply Fin.ext; dsimp
          have hkm : k % m < m := Nat.mod_lt k hm
          rw [Nat.mod_add_mod, show j.val + off + k % m = j.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        right_inv := fun j => by
          apply Fin.ext; dsimp
          have hkm : k % m < m := Nat.mod_lt k hm
          rw [Nat.mod_add_mod, show j.val + k % m + off = j.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
    rw [← Equiv.sum_comp σ (fun j => circleStep q (c (periodicWindow W hm hclosed k j.val))
      (c (periodicWindow W hm hclosed k (j.val + 1))))]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [σ, ht]
    rw [periodicWindow_mod W hm hclosed k (j.val + off),
      ← periodicWindow_mod W hm hclosed k ((j.val + off) % m + 1),
      Nat.mod_add_mod, show j.val + off + 1 = j.val + 1 + off by omega,
      periodicWindow_mod W hm hclosed k (j.val + 1 + off)]
  have htot : -closedWalkStepSum c W hm hclosed = -p0 * ∑ j : Fin m, φ (et j.val) := by
    rw [Finset.mul_sum]
    have h1 := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun (j : Fin m) _ => hstep_t j.val)
    rw [Finset.sum_sub_distrib, htel, zero_sub, hshift_sum] at h1
    exact h1
  unfold closedWalkWind
  have hEq_step : closedWalkStepSum c W hm hclosed = p0 * ∑ j : Fin m, φ (et j.val) := by linarith
  rw [hEq_step, Int.mul_ediv_cancel_left _ hp0_pos.ne']

/-! ==========================================================================
    Part 3 — Elementary Tutte–MacMahon Out-Forest Identity & Bernstein Lock (`V52`)
    ========================================================================== -/

/-- Partial out-degree-`≤ 1` map on `Fin h`. -/
abbrev PartialOutMap (h : ℕ) := Fin h → Option (Fin h)

/-- Domain `{i | f i ≠ none}` of a partial out-map. -/
def outMapDom {h : ℕ} (f : PartialOutMap h) : Finset (Fin h) :=
  Finset.univ.filter fun i => (f i).isSome

/-- Iterate a partial out-map `k` times starting from `v`. -/
def iterateOutMap {h : ℕ} (f : PartialOutMap h) : ℕ → Fin h → Option (Fin h)
  | 0, v => some v
  | k + 1, v => (iterateOutMap f k v).bind f

/-- `f` is an acyclic out-forest iff no vertex returns to itself in `1 ≤ k ≤ h` steps. -/
def IsOutForest {h : ℕ} (f : PartialOutMap h) : Prop :=
  ∀ k ∈ Finset.Icc 1 h, ∀ v : Fin h, iterateOutMap f k v ≠ some v

/-- The finite set of all acyclic partial out-forests on `Fin h`. -/
noncomputable def OutForestSet (h : ℕ) : Finset (PartialOutMap h) :=
  Finset.univ.filter IsOutForest

/-- Restrict a partial out-map `F` to domain `S ⊆ Finset.univ`. -/
def restrictOutMap {h : ℕ} (F : PartialOutMap h) (S : Finset (Fin h)) : PartialOutMap h :=
  fun i => if i ∈ S then F i else none

/-- `F` is a disjoint union of directed cycles iff every `i ∈ outMapDom F` lies on a directed cycle. -/
def IsCycleUnionOutMap {h : ℕ} (F : PartialOutMap h) : Prop :=
  ∀ i : Fin h, (F i).isSome → ∃ k ∈ Finset.Icc 1 h, iterateOutMap F k i = some i

private lemma iterateOutMap_add {h : ℕ} (f : PartialOutMap h) (a b : ℕ) (v : Fin h) :
    iterateOutMap f (a + b) v = (iterateOutMap f a v).bind (iterateOutMap f b) := by
  induction b with
  | zero =>
      simp only [add_zero, iterateOutMap]
      cases iterateOutMap f a v <;> rfl
  | succ b ihb =>
      rw [← add_assoc, iterateOutMap, ihb]
      cases iterateOutMap f a v <;> rfl

private lemma iterateOutMap_eq_some_mono {h : ℕ} {F : PartialOutMap h} {S T : Finset (Fin h)}
    (hST : S ⊆ T) : ∀ (k : ℕ) (v w : Fin h),
    iterateOutMap (restrictOutMap F S) k v = some w → iterateOutMap (restrictOutMap F T) k v = some w := by
  intro k; induction k with
  | zero => intro v w h; exact h
  | succ k ihk =>
      intro v w h
      dsimp only [iterateOutMap] at h ⊢
      cases hprev : iterateOutMap (restrictOutMap F S) k v with
      | none => rw [hprev] at h; cases h
      | some u =>
          rw [hprev] at h
          rw [ihk v u hprev]
          dsimp only [Option.bind, restrictOutMap] at h ⊢
          by_cases huS : u ∈ S
          · simp only [huS, hST huS, ↓reduceIte] at h ⊢; exact h
          · simp only [huS, ↓reduceIte] at h; cases h

private lemma iterateOutMap_cycle_exists_short {h : ℕ} (f : PartialOutMap h)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin h} (hret : iterateOutMap f k v = some v) :
    ∃ m ∈ Finset.Icc 1 h, iterateOutMap f m v = some v := by
  -- Induct on `k`: if `k > h`, pigeonhole on `{iterateOutMap f t v | t ∈ 0..h}` shortens `k`!
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
      by_cases hkh : k ≤ h
      · exact ⟨k, Finset.mem_Icc.mpr ⟨hk, hkh⟩, hret⟩
      · have hsome : ∀ t ≤ k, ∃ u, iterateOutMap f t v = some u := fun t ht => by
          have hadd := iterateOutMap_add f t (k - t) v
          rw [Nat.add_sub_of_le ht, hret] at hadd
          cases hcur : iterateOutMap f t v with
          | none => rw [hcur] at hadd; cases hadd
          | some u => exact ⟨u, rfl⟩
        let g : Fin (h + 1) → Fin h := fun t => (hsome t.val (by omega)).choose
        have hg : ∀ t : Fin (h + 1), iterateOutMap f t.val v = some (g t) :=
          fun t => (hsome t.val (by omega)).choose_spec
        have hnotinj : ¬Function.Injective g := fun hinj => by
          have := Fintype.card_le_of_injective g hinj
          simp only [Fintype.card_fin] at this; omega
        unfold Function.Injective at hnotinj; push Not at hnotinj
        obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
        wlog hlt : a.val < b.val generalizing a b
        · exact this b a hab_eq.symm hab_ne.symm (by have := Fin.val_ne_of_ne hab_ne; omega)
        -- `b - a ∈ [1, h]` is a cycle at `g a`! Wait: we want a cycle at `v`!
        -- Splice out `[a, b]` from `0..k`: `k - (b - a) < k` returns to `v`!
        have hstep_b : iterateOutMap f (k - b.val) (g b) = some v := by
          have h1 := iterateOutMap_add f b.val (k - b.val) v
          rw [Nat.add_sub_of_le (by omega), hret, hg b] at h1; exact h1.symm
        have hshort : iterateOutMap f (a.val + (k - b.val)) v = some v := by
          rw [iterateOutMap_add, hg a, hab_eq]; exact hstep_b
        exact ih (a.val + (k - b.val)) (by omega) (by omega) hshort

private lemma outForest_restrict_noncycle_iff {h : ℕ} (F : PartialOutMap h)
    {i₀ : Fin h} (hno_cyc : ∀ k ∈ Finset.Icc 1 h, iterateOutMap F k i₀ ≠ some i₀)
    (S : Finset (Fin h)) :
    IsOutForest (restrictOutMap F (insert i₀ S)) ↔ IsOutForest (restrictOutMap F S) := by
  constructor
  · intro hfor k hk v hv
    exact hfor k hk v (iterateOutMap_eq_some_mono (Finset.subset_insert i₀ S) k v v hv)
  · intro hfor k hk v hv
    -- If `v` has a cycle in `insert i₀ S`, it cannot visit `i₀` (else `i₀` would lie on a cycle in `F`!).
    have hnot_visit : ∀ t ≤ k, iterateOutMap (restrictOutMap F (insert i₀ S)) t v ≠ some i₀ := by
      intro t ht heq
      have hrest : iterateOutMap (restrictOutMap F (insert i₀ S)) (k - t) i₀ = some v := by
        have h1 := iterateOutMap_add (restrictOutMap F (insert i₀ S)) t (k - t) v
        rw [Nat.add_sub_of_le ht, hv, heq] at h1; exact h1.symm
      have hcyc_i0 : iterateOutMap (restrictOutMap F (insert i₀ S)) k i₀ = some i₀ := by
        rw [show k = (k - t) + t by omega, iterateOutMap_add, hrest, Option.bind_some, heq]
      have hcyc_F : iterateOutMap F k i₀ = some i₀ := by
        have h1 := iterateOutMap_eq_some_mono (Finset.subset_univ (insert i₀ S)) k i₀ i₀ hcyc_i0
        have hreq : restrictOutMap F Finset.univ = F := by funext x; simp [restrictOutMap]
        rwa [hreq] at h1
      exact hno_cyc k hk hcyc_F
    -- Hence every step `t < k` stays inside `S`!
    have hstay : ∀ t ≤ k, iterateOutMap (restrictOutMap F S) t v =
        iterateOutMap (restrictOutMap F (insert i₀ S)) t v := fun t => by
      induction t with
      | zero => intro _; rfl
      | succ t iht =>
          intro ht
          dsimp only [iterateOutMap]
          rw [iht (by omega)]
          cases hcur : iterateOutMap (restrictOutMap F (insert i₀ S)) t v with
          | none => rfl
          | some u =>
              have hne : u ≠ i₀ := fun heq => hnot_visit t (by omega) (heq ▸ hcur)
              dsimp only [Option.bind, restrictOutMap]
              simp only [Finset.mem_insert, hne, false_or]
    have hvS := (hstay k le_rfl).trans hv
    exact hfor k hk v hvS

private lemma cycleUnion_to_perm {h : ℕ} (F : PartialOutMap h) (hC : IsCycleUnionOutMap F) :
    ∃ σ : Equiv.Perm (Fin h),
      (∀ i ∉ outMapDom F, σ i = i) ∧
      (∀ i ∈ outMapDom F, F i = some (σ i)) := by
  let D := outMapDom F
  -- On `D`, `F` maps `D → D` surjectively (hence bijectively!).
  have hmaps : ∀ i ∈ D, ∃ j ∈ D, F i = some j := fun i hi => by
    have hs : (F i).isSome := (Finset.mem_filter.mp hi).2
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨k, hk, hret⟩ := hC i hs
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hback : iterateOutMap F (k - 1) j = some i := by
      have h1 := iterateOutMap_add F 1 (k - 1) i
      rw [show 1 + (k - 1) = k by omega, hret] at h1
      dsimp only [iterateOutMap, Option.bind] at h1
      rw [hj] at h1; exact h1.symm
    have hjD : j ∈ D := by
      by_cases hk_eq : k = 1
      · rw [hk_eq] at hback; dsimp [iterateOutMap] at hback
        have : j = i := Option.some.inj hback
        rwa [this]
      · have h1 := iterateOutMap_add F 1 (k - 2) j
        rw [show 1 + (k - 2) = k - 1 by omega, hback] at h1
        dsimp only [iterateOutMap, Option.bind] at h1
        cases hFj : F j with
        | none => rw [hFj] at h1; cases h1
        | some _ => exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [hFj]; rfl⟩
    exact ⟨j, hjD, hj⟩
  let g : Fin h → Fin h := fun i => if hi : i ∈ D then (hmaps i hi).choose else i
  have hg_out : ∀ i ∉ D, g i = i := fun i hi => dite_eq_right hi
  have hg_in : ∀ i ∈ D, F i = some (g i) := fun i hi => by
    dsimp only [g]; rw [dite_eq_left hi]; exact (hmaps i hi).choose_spec.2
  have hg_surj : Function.Surjective g := fun j => by
    by_cases hjD : j ∈ D
    · obtain ⟨k, hk, hret⟩ := hC j (Finset.mem_filter.mp hjD).2
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have h1 := iterateOutMap_add F (k - 1) 1 j
      rw [show k - 1 + 1 = k by omega, hret] at h1
      cases hprev : iterateOutMap F (k - 1) j with
      | none => rw [hprev] at h1; cases h1
      | some u =>
          rw [hprev] at h1
          dsimp only [iterateOutMap, Option.bind] at h1
          have hFu_j : F u = some j := h1.symm
          have huD : u ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by rw [hFu_j]; rfl⟩
          refine ⟨u, ?_⟩
          have hFu := hg_in u huD
          rw [hFu_j] at hFu; exact Option.some.inj hFu.symm
    · exact ⟨j, hg_out j hjD⟩
  exact ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hg_surj, hg_surj⟩,
    fun i hi => hg_out i hi, fun i hi => hg_in i hi⟩

private lemma cycleUnion_coeff_eq_sign {h : ℕ} :
    ∀ (m : ℕ) (D : Finset (Fin h)) (_hm : D.card = m) (σ : Equiv.Perm (Fin h))
      (_hfix : ∀ i ∉ D, σ i = i),
      let F : PartialOutMap h := fun i => if i ∈ D then some (σ i) else none
      ∑ S ∈ D.powerset.filter (fun S => IsOutForest (restrictOutMap F S)),
        (-1 : ℤ) ^ (D.card - S.card) = (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ D.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro D hm σ hfix F
      by_cases hD0 : D = ∅
      · subst hD0
        have hσ1 : σ = 1 := Equiv.ext fun i => hfix i (Finset.notMem_empty i)
        have hempty : IsOutForest (restrictOutMap F ∅) := fun k hk v hv => by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          dsimp only [iterateOutMap] at hv
          cases hcur : iterateOutMap (restrictOutMap F ∅) k' v with
          | none => rw [hcur] at hv; cases hv
          | some u => rw [hcur] at hv; simp [restrictOutMap] at hv
        rw [hσ1, Equiv.Perm.sign_one, Finset.powerset_empty]
        simp only [Finset.filter_singleton, hempty, ↓reduceIte, Finset.sum_singleton,
          Finset.card_empty, Nat.sub_self, pow_zero, Units.val_one, mul_one]
      · obtain ⟨x, hxD⟩ := Finset.nonempty_iff_ne_empty.mpr hD0
        -- Extract the finite cycle `C = { (σ ^ t) x | t < L }` containing `x`!
        have hex_ret : ∃ L : ℕ, 1 ≤ L ∧ (σ ^ L) x = x := by
          obtain ⟨L, hLpos, hL⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σ)
          exact ⟨L, hLpos, by rw [hL]; rfl⟩
        let L : ℕ := Nat.find hex_ret
        have hL_spec : 1 ≤ L ∧ (σ ^ L) x = x := Nat.find_spec hex_ret
        have hL_min : ∀ t : ℕ, 1 ≤ t → t < L → (σ ^ t) x ≠ x := fun t ht1 htL heq =>
          Nat.find_min hex_ret htL ⟨ht1, heq⟩
        let C : Finset (Fin h) := (Finset.range L).image (fun t => (σ ^ t) x)
        have hpow_inj : Set.InjOn (fun t => (σ ^ t) x) (Finset.range L : Set ℕ) := by
          intro a ha b hb heq
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp only at heq
          by_contra hne
          have hstep_lt : ∀ p q : ℕ, p < L → q < L → p < q → (σ ^ p) x = (σ ^ q) x → False :=
            fun p q _ hq hlt hpq => by
              have h1 : (σ ^ (q - p)) x = x := by
                apply (σ ^ p).injective
                rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le, hpq.symm]
              exact hL_min (q - p) (by omega) (by omega) h1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hstep_lt a b ha hb hlt heq
          · exact hstep_lt b a hb ha hgt heq.symm
        have hC_card : C.card = L := by
          rw [Finset.card_image_of_injOn hpow_inj, Finset.card_range]
        have hσ_pres_D : ∀ y ∈ D, σ y ∈ D := fun y hy => by
          by_contra hnot
          have h1 := hfix (σ y) hnot
          have h2 : σ y = y := σ.injective h1
          exact hnot (h2.symm ▸ hy)
        have hC_sub_D : C ⊆ D := by
          intro y hy
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy
          clear hy
          induction t with
          | zero => exact hxD
          | succ t iht => rw [pow_succ', Equiv.Perm.mul_apply]; exact hσ_pres_D _ iht
        have hσ_pres_C : ∀ y ∈ C, σ y ∈ C := fun y hy => by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
          have htL : t < L := Finset.mem_range.mp ht
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
          by_cases hlast : t + 1 < L
          · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr hlast, rfl⟩
          · have hteq : t + 1 = L := by omega
            rw [hteq, hL_spec.2]
            exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
        have hσ_pres_DC : ∀ y ∈ D \ C, σ y ∈ D \ C := fun y hy => by
          obtain ⟨hyD, hyC⟩ := Finset.mem_sdiff.mp hy
          refine Finset.mem_sdiff.mpr ⟨hσ_pres_D y hyD, fun hσC => hyC ?_⟩
          obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp hσC
          have htL : t < L := Finset.mem_range.mp ht
          by_cases ht0 : t = 0
          · subst ht0; simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hteq
            have hy_eq : y = (σ ^ (L - 1)) x := by
              apply σ.injective
              rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hL_spec.1, hL_spec.2, hteq]
            rw [hy_eq]; exact Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), rfl⟩
          · have hy_eq : y = (σ ^ (t - 1)) x := by
              apply σ.injective
              rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), hteq]
            rw [hy_eq]; exact Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), rfl⟩
        -- Split `σ = σ_C * σ_rest` where `σ_C` acts on `C` as an `L`-cycle and `σ_rest` acts on `D \ C`!
        let f_C : Fin h → Fin h := fun y => if y ∈ C then σ y else y
        have hfC_bij : Function.Bijective f_C := by
          have hinj : Function.Injective f_C := by
            intro a b hab
            dsimp only [f_C] at hab
            by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
            · simp only [ha, hb, ↓reduceIte] at hab; exact σ.injective hab
            · simp only [ha, hb, ↓reduceIte] at hab; exact absurd (hab ▸ hσ_pres_C a ha) hb
            · simp only [ha, hb, ↓reduceIte] at hab; exact absurd (hab.symm ▸ hσ_pres_C b hb) ha
            · simp only [ha, hb, ↓reduceIte] at hab; exact hab
          exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
        let σ_C : Equiv.Perm (Fin h) := Equiv.ofBijective f_C hfC_bij
        let f_rest : Fin h → Fin h := fun y => if y ∈ C then y else σ y
        have hfrest_bij : Function.Bijective f_rest := by
          have hinj : Function.Injective f_rest := by
            intro a b hab
            dsimp only [f_rest] at hab
            by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
            · simp only [ha, hb, ↓reduceIte] at hab; exact hab
            · simp only [ha, hb, ↓reduceIte] at hab
              have hbD : b ∈ D := by
                by_contra hnb; rw [hfix b hnb] at hab; exact hb (hab ▸ ha)
              exact absurd (hab.symm ▸ ha) (Finset.mem_sdiff.mp (hσ_pres_DC b (Finset.mem_sdiff.mpr ⟨hbD, hb⟩))).2
            · simp only [ha, hb, ↓reduceIte] at hab
              have haD : a ∈ D := by
                by_contra hna; rw [hfix a hna] at hab; exact ha (hab.symm ▸ hb)
              exact absurd (hab ▸ hb) (Finset.mem_sdiff.mp (hσ_pres_DC a (Finset.mem_sdiff.mpr ⟨haD, ha⟩))).2
            · simp only [ha, hb, ↓reduceIte] at hab; exact σ.injective hab
          exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
        let σ_rest : Equiv.Perm (Fin h) := Equiv.ofBijective f_rest hfrest_bij
        have hσ_C_app : ∀ y, σ_C y = if y ∈ C then σ y else y := fun _ => rfl
        have hσ_rest_app : ∀ y, σ_rest y = if y ∈ C then y else σ y := fun _ => rfl
        have hσ_mul : σ = σ_C * σ_rest := by
          apply Equiv.ext; intro y
          rw [Equiv.Perm.mul_apply, hσ_C_app, hσ_rest_app]
          by_cases hy : y ∈ C
          · simp only [hy, ↓reduceIte]
          · have hnot : σ y ∉ C := fun h => by
              by_cases hyD : y ∈ D
              · exact (Finset.mem_sdiff.mp (hσ_pres_DC y (Finset.mem_sdiff.mpr ⟨hyD, hy⟩))).2 h
              · rw [hfix y hyD] at h; exact hy h
            simp only [hy, hnot, ↓reduceIte]
        have hσ_rest_fix : ∀ y ∉ D \ C, σ_rest y = y := fun y hy => by
          rw [hσ_rest_app]
          by_cases hyC : y ∈ C
          · simp only [hyC, ↓reduceIte]
          · simp only [hyC, ↓reduceIte]
            have hyD : y ∉ D := fun h => hy (Finset.mem_sdiff.mpr ⟨h, hyC⟩)
            exact hfix y hyD
        -- Compute `sign σ_C = (-1)^(L - 1)` by explicit induction peeling `L - 1` swaps!
        have hsign_C : (Equiv.Perm.sign σ_C : ℤ) = (-1 : ℤ) ^ (L - 1) := by
          have hcyc_sign : ∀ (r : ℕ) (p : Equiv.Perm (Fin h)) (f : Fin (r + 1) → Fin h),
              Function.Injective f →
              (∀ j : Fin r, p (f j.castSucc) = f j.succ) →
              p (f (Fin.last r)) = f 0 →
              (∀ y, (∀ j : Fin (r + 1), y ≠ f j) → p y = y) →
              (Equiv.Perm.sign p : ℤ) = (-1 : ℤ) ^ r := fun r => by
            induction r with
            | zero =>
                intro p f _ _ hlast hout
                have hp1 : p = 1 := Equiv.ext fun y => by
                  by_cases hy : y = f 0
                  · rw [hy]; exact hlast
                  · exact hout y fun j => by fin_cases j; exact hy
                rw [hp1, Equiv.Perm.sign_one]; simp
            | succ r ihr =>
                intro p f hf_inj hstep hlast hout
                let sw := Equiv.swap (f 0) (f (Fin.last (r + 1)))
                have hne : f 0 ≠ f (Fin.last (r + 1)) := fun h => by
                  have := hf_inj h; simp [Fin.ext_iff] at this
                let f' : Fin (r + 1) → Fin h := fun j => f j.castSucc
                have hf'_inj : Function.Injective f' := fun a b hab =>
                  Fin.castSucc_injective _ (hf_inj hab)
                let q : Equiv.Perm (Fin h) := sw * p
                have hq_step : ∀ j : Fin r, q (f' j.castSucc) = f' j.succ := fun j => by
                  dsimp [q, f', sw]
                  rw [hstep j.castSucc]
                  have hne1 : f j.castSucc.succ ≠ f 0 := fun h => by
                    have := hf_inj h; simp [Fin.ext_iff] at this
                  have hne2 : f j.castSucc.succ ≠ f (Fin.last (r + 1)) := fun h => by
                    have := hf_inj h; simp [Fin.ext_iff] at this; omega
                  rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                have hq_last : q (f' (Fin.last r)) = f' 0 := by
                  dsimp [q, f', sw]
                  have h1 := hstep (Fin.last r)
                  rw [show (Fin.last r).succ = Fin.last (r + 1) from Fin.ext rfl] at h1
                  rw [h1, Equiv.swap_apply_right]
                have hq_out : ∀ y, (∀ j : Fin (r + 1), y ≠ f' j) → q y = y := fun y hy => by
                  dsimp [q, sw]
                  by_cases hylast : y = f (Fin.last (r + 1))
                  · rw [hylast, hlast, Equiv.swap_apply_left]
                  · have hout_y : ∀ j : Fin (r + 2), y ≠ f j := fun j => by
                      cases j using Fin.lastCases with
                      | last => exact hylast
                      | cast j' => exact hy j'
                    rw [hout y hout_y, Equiv.swap_apply_of_ne_of_ne (hout_y 0) hylast]
                have hsq := ihr q f' hf'_inj hq_step hq_last hq_out
                have hsign_mul : (Equiv.Perm.sign q : ℤ) = (-1 : ℤ) * (Equiv.Perm.sign p : ℤ) := by
                  dsimp [q]; rw [map_mul, Equiv.Perm.sign_swap hne]; push_cast; rfl
                rw [pow_succ]; linarith
          have hL_pos : 0 < L := hL_spec.1
          let f : Fin ((L - 1) + 1) → Fin h := fun j => (σ ^ j.val) x
          have hf_inj : Function.Injective f := fun a b hab => by
            have := hpow_inj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hab
            exact Fin.ext this
          refine hcyc_sign (L - 1) σ_C f hf_inj (fun j => ?_) ?_ (fun y hy => ?_)
          · rw [hσ_C_app]
            have hjC : (σ ^ j.val) x ∈ C := Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr (by omega), rfl⟩
            simp only [f, Fin.val_castSucc, Fin.val_succ, hjC, ↓reduceIte, pow_succ', Equiv.Perm.mul_apply]
          · rw [hσ_C_app]
            have hlastC : (σ ^ (L - 1)) x ∈ C :=
              Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), rfl⟩
            simp only [f, Fin.val_last, Fin.val_zero, hlastC, ↓reduceIte, pow_zero, Equiv.Perm.coe_one, id_eq]
            rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hL_pos, hL_spec.2]
          · rw [hσ_C_app]
            have hyC : y ∉ C := fun h => by
              obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
              exact hy ⟨t, by have := Finset.mem_range.mp ht; omega⟩ rfl
            simp only [hyC, ↓reduceIte]
        -- Now factor the out-forest sum over `D = C ∪ (D \ C)`!
        let F_rest : PartialOutMap h := fun i => if i ∈ D \ C then some (σ_rest i) else none
        have hF_rest_stay : ∀ (S : Finset (Fin h)) (k : ℕ) (v w : Fin h),
            v ∉ C → iterateOutMap (restrictOutMap F_rest (S \ C)) k v = some w → w ∉ C := by
          intro S k; induction k with
          | zero => intro v w hv hw; rw [← Option.some.inj hw]; exact hv
          | succ k ihk =>
              intro v w hv hw
              dsimp only [iterateOutMap] at hw
              cases hcur : iterateOutMap (restrictOutMap F_rest (S \ C)) k v with
              | none => rw [hcur] at hw; cases hw
              | some u =>
                  rw [hcur] at hw
                  dsimp only [Option.bind, restrictOutMap, F_rest] at hw
                  by_cases hu1 : u ∈ S \ C
                  · simp only [hu1, ↓reduceIte] at hw
                    by_cases hu2 : u ∈ D \ C
                    · simp only [hu2, ↓reduceIte] at hw
                      have huC : u ∉ C := (Finset.mem_sdiff.mp hu2).2
                      rw [hσ_rest_app, ite_eq_right huC] at hw
                      rw [← Option.some.inj hw]
                      exact (Finset.mem_sdiff.mp (hσ_pres_DC u hu2)).2
                    · simp only [hu2, ↓reduceIte] at hw; cases hw
                  · simp only [hu1, ↓reduceIte] at hw; cases hw
        have hF_rest_eq : ∀ S : Finset (Fin h), S ⊆ D →
            (IsOutForest (restrictOutMap F S) ↔
              (S ∩ C ≠ C) ∧ IsOutForest (restrictOutMap F_rest (S \ C))) := fun S hSD => by
          have hDC_eq : ∀ (k : ℕ) (v : Fin h), v ∉ C →
              iterateOutMap (restrictOutMap F S) k v =
              iterateOutMap (restrictOutMap F_rest (S \ C)) k v := fun k => by
            induction k with
            | zero => intro _ _; rfl
            | succ k ihk =>
                intro v hv
                dsimp only [iterateOutMap]
                rw [ihk v hv]
                cases hcur : iterateOutMap (restrictOutMap F_rest (S \ C)) k v with
                | none => rfl
                | some u =>
                    have huC : u ∉ C := hF_rest_stay S k v u hv hcur
                    dsimp only [Option.bind, restrictOutMap, F, F_rest]
                    by_cases huS : u ∈ S
                    · have huD : u ∈ D := hSD huS
                      have huSC : u ∈ S \ C := Finset.mem_sdiff.mpr ⟨huS, huC⟩
                      have huDC : u ∈ D \ C := Finset.mem_sdiff.mpr ⟨huD, huC⟩
                      simp only [huS, huD, huSC, huDC, ↓reduceIte, hσ_rest_app, huC]
                    · have huSC : u ∉ S \ C := fun h => huS (Finset.mem_sdiff.mp h).1
                      simp only [huS, huSC, ↓reduceIte]
          have hC_step : ∀ (t : ℕ) (v : Fin h), C ⊆ S → v ∈ C →
              iterateOutMap (restrictOutMap F S) t v = some ((σ ^ t) v) := fun t => by
            induction t with
            | zero => intro _ _ _; rfl
            | succ t iht =>
                intro v hCS hvC
                dsimp only [iterateOutMap]
                rw [iht v hCS hvC]
                have htvC : (σ ^ t) v ∈ C := by
                  clear iht; induction t with
                  | zero => exact hvC
                  | succ t' iht' => rw [pow_succ', Equiv.Perm.mul_apply]; exact hσ_pres_C _ iht'
                have htvS : (σ ^ t) v ∈ S := hCS htvC
                have htvD : (σ ^ t) v ∈ D := hC_sub_D htvC
                dsimp only [Option.bind, restrictOutMap, F]
                simp only [htvS, htvD, ↓reduceIte, pow_succ', Equiv.Perm.mul_apply]
          have hC_no_cyc : ∀ (k : ℕ) (v : Fin h), S ∩ C ≠ C → v ∈ C →
              1 ≤ k → iterateOutMap (restrictOutMap F S) k v ≠ some v := by
            intro k v hne hvC hk1 hret
            -- If `v ∈ C` returns to `v` in `k ≥ 1` steps, every point `(σ ^ t) v` is in `S`, so `C ⊆ S`!
            have hall_S : ∀ t : ℕ, (σ ^ t) v ∈ S ∧ iterateOutMap (restrictOutMap F S) t v = some ((σ ^ t) v) := by
              -- First show `iterateOutMap` never hits `none` for ANY `t` (by periodicity `k`)!
              have hne_none : ∀ t : ℕ, ∃ w, iterateOutMap (restrictOutMap F S) t v = some w := fun t => by
                have hpow : ∀ q : ℕ, iterateOutMap (restrictOutMap F S) (q * k) v = some v := fun q => by
                  induction q with
                  | zero => simp [iterateOutMap]
                  | succ q ihq => rw [Nat.succ_mul, iterateOutMap_add, ihq, Option.bind_some, hret]
                have hadd := iterateOutMap_add (restrictOutMap F S) t ((t + 1) * k - t) v
                have hle : t ≤ (t + 1) * k := by nlinarith
                rw [Nat.add_sub_of_le hle, hpow (t + 1)] at hadd
                cases hcur : iterateOutMap (restrictOutMap F S) t v with
                | none => rw [hcur] at hadd; cases hadd
                | some w => exact ⟨w, rfl⟩
              intro t; induction t with
              | zero =>
                  obtain ⟨w, hw⟩ := hne_none 1
                  dsimp only [iterateOutMap, Option.bind, restrictOutMap, F] at hw
                  by_cases hvS : v ∈ S
                  · exact ⟨hvS, rfl⟩
                  · simp only [hvS, ↓reduceIte] at hw; cases hw
              | succ t iht =>
                  obtain ⟨htS, hteq⟩ := iht
                  have hnext : iterateOutMap (restrictOutMap F S) (t + 1) v = some ((σ ^ (t + 1)) v) := by
                    dsimp only [iterateOutMap]; rw [hteq]
                    have htD : (σ ^ t) v ∈ D := hSD htS
                    dsimp only [Option.bind, restrictOutMap, F]
                    simp only [htS, htD, ↓reduceIte, pow_succ', Equiv.Perm.mul_apply]
                  obtain ⟨w, hw⟩ := hne_none (t + 2)
                  change (iterateOutMap (restrictOutMap F S) (t + 1) v).bind (restrictOutMap F S) = some w at hw
                  rw [hnext] at hw
                  dsimp only [Option.bind, restrictOutMap, F] at hw
                  by_cases h1S : (σ ^ (t + 1)) v ∈ S
                  · exact ⟨h1S, hnext⟩
                  · simp only [h1S, ↓reduceIte] at hw; cases hw
            -- Since `v ∈ C`, `v = (σ ^ t0) x`, so every `(σ ^ r) x = (σ ^ (r + (L - t0))) v ∈ S`!
            obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hvC
            have ht0L : t0 < L := Finset.mem_range.mp ht0
            have hCS : C ⊆ S := by
              intro y hy
              obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
              have heq : (σ ^ r) x = (σ ^ (r + (L - t0))) ((σ ^ t0) x) := by
                rw [← Equiv.Perm.mul_apply, ← pow_add,
                  show r + (L - t0) + t0 = r + L by omega, pow_add, Equiv.Perm.mul_apply, hL_spec.2]
              rw [heq]; exact (hall_S (r + (L - t0))).1
            exact hne (Finset.inter_eq_right.mpr hCS)
          constructor
          · intro hfor
            refine ⟨fun hSC => ?_, fun k hk v hv => ?_⟩
            · have hCS : C ⊆ S := Finset.inter_eq_right.mp hSC
              have hxC : x ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_spec.1, rfl⟩
              have hret : iterateOutMap (restrictOutMap F S) L x = some x := by
                rw [hC_step L x hCS hxC, hL_spec.2]
              obtain ⟨k, hk, hretk⟩ := iterateOutMap_cycle_exists_short _ hL_spec.1 hret
              exact hfor k hk x hretk
            · by_cases hvC : v ∈ C
              · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
                obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
                have h0 : iterateOutMap (restrictOutMap F_rest (S \ C)) 1 v = none := by
                  simp [iterateOutMap, restrictOutMap, hvC]
                have hadd := iterateOutMap_add (restrictOutMap F_rest (S \ C)) 1 k' v
                rw [show 1 + k' = k' + 1 by omega, hv, h0] at hadd; cases hadd
              · rw [← hDC_eq k v hvC] at hv; exact hfor k hk v hv
          · rintro ⟨hne, hrest⟩ k hk v hv
            by_cases hvC : v ∈ C
            · exact hC_no_cyc k v hne hvC (Finset.mem_Icc.mp hk).1 hv
            · rw [hDC_eq k v hvC] at hv; exact hrest k hk v hv
        -- Factor the sum over `(T_C ⊊ C, T_R ⊆ D \ C)`!
        have hsum_fac :
            ∑ S ∈ D.powerset.filter (fun S => IsOutForest (restrictOutMap F S)),
              (-1 : ℤ) ^ (D.card - S.card) =
            (∑ T ∈ C.powerset.erase C, (-1 : ℤ) ^ (C.card - T.card)) *
            (∑ R ∈ (D \ C).powerset.filter (fun R => IsOutForest (restrictOutMap F_rest R)),
              (-1 : ℤ) ^ ((D \ C).card - R.card)) := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine (Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_).symm
          · rintro ⟨T, R⟩ hp
            obtain ⟨hT, hR⟩ := Finset.mem_product.mp hp
            have hT_sub : T ⊆ C := Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2
            have hT_ne : T ≠ C := (Finset.mem_erase.mp hT).1
            have hR_sub : R ⊆ D \ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
            have hR_for : IsOutForest (restrictOutMap F_rest R) := (Finset.mem_filter.mp hR).2
            have hsubD : T ∪ R ⊆ D := Finset.union_subset (hT_sub.trans hC_sub_D) (hR_sub.trans Finset.sdiff_subset)
            have hinter : (T ∪ R) ∩ C = T := by
              ext y; simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨h | h, hyC⟩
                · exact h
                · exact absurd hyC (Finset.mem_sdiff.mp (hR_sub h)).2
              · intro hyT; exact ⟨Or.inl hyT, hT_sub hyT⟩
            have hsdiff : (T ∪ R) \ C = R := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨h | h, hyC⟩
                · exact absurd (hT_sub h) hyC
                · exact h
              · intro hyR; exact ⟨Or.inr hyR, (Finset.mem_sdiff.mp (hR_sub hyR)).2⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubD,
              (hF_rest_eq (T ∪ R) hsubD).mpr ⟨by rw [hinter]; exact hT_ne, by rw [hsdiff]; exact hR_for⟩⟩
          · rintro ⟨T₁, R₁⟩ hp₁ ⟨T₂, R₂⟩ hp₂ heq
            obtain ⟨hT₁, hR₁⟩ := Finset.mem_product.mp hp₁
            obtain ⟨hT₂, hR₂⟩ := Finset.mem_product.mp hp₂
            have h1T : T₁ ⊆ C := Finset.mem_powerset.mp (Finset.mem_erase.mp hT₁).2
            have h2T : T₂ ⊆ C := Finset.mem_powerset.mp (Finset.mem_erase.mp hT₂).2
            have h1R : R₁ ⊆ D \ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hR₁).1
            have h2R : R₂ ⊆ D \ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hR₂).1
            have hTeq : T₁ = T₂ := by
              ext y; have := Finset.ext_iff.mp heq y
              simp only [Finset.mem_union] at this
              constructor
              · intro hy; rcases this.mp (Or.inl hy) with h | h
                · exact h
                · exact absurd (h1T hy) (Finset.mem_sdiff.mp (h2R h)).2
              · intro hy; rcases this.mpr (Or.inl hy) with h | h
                · exact h
                · exact absurd (h2T hy) (Finset.mem_sdiff.mp (h1R h)).2
            have hReq : R₁ = R₂ := by
              ext y; have := Finset.ext_iff.mp heq y
              simp only [Finset.mem_union] at this
              constructor
              · intro hy; rcases this.mp (Or.inr hy) with h | h
                · exact absurd (h2T h) (Finset.mem_sdiff.mp (h1R hy)).2
                · exact h
              · intro hy; rcases this.mpr (Or.inr hy) with h | h
                · exact absurd (h1T h) (Finset.mem_sdiff.mp (h2R hy)).2
                · exact h
            exact Prod.ext hTeq hReq
          · intro S hS
            have hSD : S ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
            obtain ⟨hne, hRfor⟩ := (hF_rest_eq S hSD).mp (Finset.mem_filter.mp hS).2
            refine ⟨(S ∩ C, S \ C), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hne,
              Finset.mem_powerset.mpr Finset.inter_subset_right⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hSD Finset.Subset.rfl), hRfor⟩⟩, ?_⟩
            ext y; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          · rintro ⟨T, R⟩ hp
            obtain ⟨hT, hR⟩ := Finset.mem_product.mp hp
            have hT_sub : T ⊆ C := Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2
            have hR_sub : R ⊆ D \ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
            have hdisj : Disjoint T R := Finset.disjoint_left.mpr fun y hyT hyR =>
              (Finset.mem_sdiff.mp (hR_sub hyR)).2 (hT_sub hyT)
            have hcard_D : D.card = C.card + (D \ C).card := by
              have := Finset.card_sdiff_add_card_eq_card hC_sub_D; omega
            have hcard_TR : (T ∪ R).card = T.card + R.card := Finset.card_union_of_disjoint hdisj
            have hTc : T.card ≤ C.card := Finset.card_le_card hT_sub
            have hRc : R.card ≤ (D \ C).card := Finset.card_le_card hR_sub
            dsimp only
            rw [← pow_add]; congr 1; omega
        -- Evaluate the first factor `∑_{T ⊊ C} (-1)^{|C| - |T|} = -1`!
        have hC_alt : ∑ T ∈ C.powerset.erase C, (-1 : ℤ) ^ (C.card - T.card) = -1 := by
          have hall : ∑ T ∈ C.powerset, (-1 : ℤ) ^ (C.card - T.card) = 0 := by
            have hmap : ∀ T ∈ C.powerset, T.card ∈ Finset.range (C.card + 1) := fun T hT =>
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT)))
            rw [← Finset.sum_fiberwise_of_maps_to hmap]
            have hrew : ∀ k ∈ Finset.range (C.card + 1),
                ∑ T ∈ C.powerset.filter (fun T => T.card = k), (-1 : ℤ) ^ (C.card - T.card) =
                (1 : ℤ) ^ k * (-1 : ℤ) ^ (C.card - k) * (Nat.choose C.card k : ℤ) := fun k _ => by
              have hfilt : C.powerset.filter (fun T => T.card = k) = C.powersetCard k := by
                ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
              rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
                Finset.sum_const, hfilt, Finset.card_powersetCard, nsmul_eq_mul, one_pow, one_mul, mul_comm]
            rw [Finset.sum_congr rfl hrew, ← add_pow (1 : ℤ) (-1 : ℤ) C.card]
            have hCpos : 0 < C.card := by rw [hC_card]; exact hL_spec.1
            rw [add_neg_cancel, zero_pow hCpos.ne']
          have hadd := Finset.add_sum_erase C.powerset (fun T => (-1 : ℤ) ^ (C.card - T.card))
            (Finset.mem_powerset.mpr Finset.Subset.rfl)
          simp only [Nat.sub_self, pow_zero] at hadd
          linarith
        -- Apply strong IH to `D \ C`!
        have hDC_lt : (D \ C).card < m := by
          have := Finset.card_sdiff_add_card_eq_card hC_sub_D
          have hCpos : 0 < C.card := by rw [hC_card]; exact hL_spec.1
          omega
        have hih := ih (D \ C).card hDC_lt (D \ C) rfl σ_rest hσ_rest_fix
        rw [hsum_fac, hC_alt, hih, hσ_mul, map_mul, Units.val_mul, hsign_C]
        have hcard_D : D.card = L + (D \ C).card := by
          have := Finset.card_sdiff_add_card_eq_card hC_sub_D; rw [hC_card] at this; omega
        rw [hcard_D, pow_add]
        have hpow_neg : (-1 : ℤ) ^ (L - 1) * (-1 : ℤ) ^ L = -1 := by
          rw [← pow_add, show L - 1 + L = 2 * (L - 1) + 1 by have := hL_spec.1; omega]
          exact Odd.neg_one_pow ⟨L - 1, rfl⟩
        calc (-1 : ℤ) * ((Equiv.Perm.sign σ_rest : ℤ) * (-1 : ℤ) ^ (D \ C).card)
            = ((-1 : ℤ) ^ (L - 1) * (-1 : ℤ) ^ L) * (Equiv.Perm.sign σ_rest : ℤ) *
                (-1 : ℤ) ^ (D \ C).card := by rw [hpow_neg]; ring
          _ = (-1 : ℤ) ^ (L - 1) * (Equiv.Perm.sign σ_rest : ℤ) *
                ((-1 : ℤ) ^ L * (-1 : ℤ) ^ (D \ C).card) := by ring

/-- **Universal Commutative-Ring Tutte–MacMahon Out-Forest Determinant Identity (`V52` Thm 1.1):**
    For ANY commutative ring `R` and ANY `h × h` matrix `M : Matrix (Fin h) (Fin h) R`,
    `det (1 - M) = ∑_{f ∈ OutForestSet h} ∏_i (match f i with | some j => M i j | none => 1 - ∑_j M i j)`! -/
theorem matrix_det_one_sub_eq_outForest_sum {R : Type*} [CommRing R] {h : ℕ}
    (M : Matrix (Fin h) (Fin h) R) :
    Matrix.det (1 - M) =
      ∑ f ∈ OutForestSet h, ∏ i : Fin h,
        match f i with
        | some j => M i j
        | none => 1 - ∑ j : Fin h, M i j := by
  -- Step 1: Expand RHS over total partial maps `F : PartialOutMap h`!
  have hRHS_expand :
      ∑ f ∈ OutForestSet h, ∏ i : Fin h,
        (match f i with | some j => M i j | none => 1 - ∑ j : Fin h, M i j) =
      ∑ F : PartialOutMap h,
        ((∑ S ∈ (outMapDom F).powerset.filter (fun S => IsOutForest (restrictOutMap F S)),
            (-1 : ℤ) ^ ((outMapDom F).card - S.card) : ℤ) : R) *
        ∏ i : Fin h, match F i with | some j => M i j | none => 1 := by
    -- Expand each `f`-product via `Fintype.prod_sum` over `g : PartialOutMap h`!
    have hprod_f : ∀ f : PartialOutMap h,
        (∏ i : Fin h, match f i with | some j => M i j | none => 1 - ∑ j : Fin h, M i j) =
        ∑ F ∈ Finset.univ.filter (fun F : PartialOutMap h => ∀ i, (f i).isSome → F i = f i),
          (-1 : R) ^ ((outMapDom F).card - (outMapDom f).card) *
          ∏ i : Fin h, match F i with | some j => M i j | none => 1 := fun f => by
      let term (i : Fin h) (o : Option (Fin h)) : R :=
        match f i with
        | some j => if o = some j then M i j else 0
        | none => match o with | none => 1 | some j => -M i j
      have hrow : ∀ i : Fin h,
          (match f i with | some j => M i j | none => 1 - ∑ j : Fin h, M i j) =
          ∑ o : Option (Fin h), term i o := fun i => by
        cases hf : f i with
        | some j =>
            simp only [term, hf, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        | none =>
            simp only [term, hf, Fintype.sum_option, Finset.sum_neg_distrib, sub_eq_add_neg]
      simp_rw [hrow, Fintype.prod_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun F : PartialOutMap h => ∀ i, (f i).isSome → F i = f i)]
      have hzero : ∑ F ∈ Finset.univ.filter (fun F : PartialOutMap h => ¬∀ i, (f i).isSome → F i = f i),
          ∏ i : Fin h, term i (F i) = 0 := by
        refine Finset.sum_eq_zero fun F hF => ?_
        have hnot := (Finset.mem_filter.mp hF).2; push Not at hnot
        obtain ⟨i₀, hi₀_some, hi₀_ne⟩ := hnot
        obtain ⟨j₀, hj₀⟩ := Option.isSome_iff_exists.mp hi₀_some
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        dsimp only [term]; rw [hj₀]; dsimp only; rw [ite_eq_right (by rw [← hj₀]; exact hi₀_ne)]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun F hF => ?_
      have hagree : ∀ i, (f i).isSome → F i = f i := (Finset.mem_filter.mp hF).2
      have hsub : outMapDom f ⊆ outMapDom F := fun i hi => by
        have hs := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hagree i hs]; exact hs⟩
      have hfac : ∀ i : Fin h, term i (F i) =
          (if i ∈ outMapDom F \ outMapDom f then (-1 : R) else 1) *
          (match F i with | some j => M i j | none => 1) := fun i => by
        cases hf : f i with
        | some j =>
            have hFi : F i = some j := by rw [hagree i (by rw [hf]; rfl), hf]
            have hi_not : i ∉ outMapDom F \ outMapDom f := fun h => by
              have h1 := (Finset.mem_sdiff.mp h).2
              exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hf]; rfl⟩)
            simp only [term, hf, hFi, hi_not, ↓reduceIte, one_mul]
        | none =>
            have hi_notf : i ∉ outMapDom f := fun h => by
              have h1 := (Finset.mem_filter.mp h).2; rw [hf] at h1; cases h1
            cases hFi : F i with
            | none =>
                have hi_notF : i ∉ outMapDom F \ outMapDom f := fun h => by
                  have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2; rw [hFi] at h1; cases h1
                simp only [term, hf, hi_notF, ↓reduceIte, one_mul]
            | some j =>
                have hi_in : i ∈ outMapDom F \ outMapDom f :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hFi]; rfl⟩, hi_notf⟩
                simp only [term, hf, hi_in, ↓reduceIte, neg_one_mul]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
      congr 1
      have hfilt_eq : Finset.univ.filter (fun i => i ∈ outMapDom F \ outMapDom f) = outMapDom F \ outMapDom f := by
        ext i; simp
      rw [hfilt_eq]
      have hcs := Finset.card_sdiff_add_card_eq_card hsub
      congr 1; omega
    simp_rw [hprod_f]
    -- Swap sums `∑ f ∈ OutForestSet h, ∑ F` to `∑ F, ∑ S` via `f = restrictOutMap F S`!
    trans ∑ f ∈ OutForestSet h, ∑ F : PartialOutMap h,
        if (∀ i, (f i).isSome → F i = f i) then
          (-1 : R) ^ ((outMapDom F).card - (outMapDom f).card) *
            ∏ i : Fin h, match F i with | some j => M i j | none => 1
        else 0
    · exact Finset.sum_congr rfl fun f _ => Finset.sum_filter _ _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [← Finset.sum_filter, Int.cast_sum, Finset.sum_mul]
    refine (Finset.sum_bij (fun S _ => restrictOutMap F S) ?_ ?_ ?_ ?_).symm
    · intro S hS
      have hSD : S ⊆ outMapDom F := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hfor : IsOutForest (restrictOutMap F S) := (Finset.mem_filter.mp hS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfor⟩, fun i hi => ?_⟩
      dsimp only [restrictOutMap] at hi ⊢
      split_ifs at hi with hiS
      · simp [hiS]
      · cases hi
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : S₁ ⊆ outMapDom F := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
      have h2 : S₂ ⊆ outMapDom F := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
      ext i
      have hi := congrFun heq i
      dsimp only [restrictOutMap] at hi
      by_cases hi1 : i ∈ S₁ <;> by_cases hi2 : i ∈ S₂
      · simp [hi1, hi2]
      · simp only [hi1, hi2, ↓reduceIte] at hi
        have hs := (Finset.mem_filter.mp (h1 hi1)).2; rw [hi] at hs; cases hs
      · simp only [hi1, hi2, ↓reduceIte] at hi
        have hs := (Finset.mem_filter.mp (h2 hi2)).2; rw [← hi] at hs; cases hs
      · simp [hi1, hi2]
    · intro f hf
      have hfor : IsOutForest f := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have hagree : ∀ i, (f i).isSome → F i = f i := (Finset.mem_filter.mp hf).2
      have hsub : outMapDom f ⊆ outMapDom F := fun i hi => by
        have hs := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hagree i hs]; exact hs⟩
      have hreq : restrictOutMap F (outMapDom f) = f := by
        funext i; dsimp only [restrictOutMap]
        by_cases hi : i ∈ outMapDom f
        · simp only [hi, ↓reduceIte]; exact hagree i (Finset.mem_filter.mp hi).2
        · simp only [hi, ↓reduceIte]
          cases hfi : f i with
          | none => rfl
          | some _ => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hfi]; rfl⟩) hi
      have hfor_r : IsOutForest (restrictOutMap F (outMapDom f)) := by rw [hreq]; exact hfor
      exact ⟨outMapDom f, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hfor_r⟩, hreq⟩
    · intro S hS
      have hSD : S ⊆ outMapDom F := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hdom : outMapDom (restrictOutMap F S) = S := by
        ext i; simp only [outMapDom, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [restrictOutMap]
        by_cases hiS : i ∈ S
        · simp only [hiS, ↓reduceIte, iff_true]; exact (Finset.mem_filter.mp (hSD hiS)).2
        · simp only [hiS, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      rw [hdom]; push_cast; rfl
  -- Step 2: Vanish all non-cycle-union `F` in RHS!
  have hnon_cyc_zero : ∀ F : PartialOutMap h, ¬IsCycleUnionOutMap F →
      ∑ S ∈ (outMapDom F).powerset.filter (fun S => IsOutForest (restrictOutMap F S)),
        (-1 : ℤ) ^ ((outMapDom F).card - S.card) = 0 := by
    intro F hnot
    unfold IsCycleUnionOutMap at hnot; push Not at hnot
    obtain ⟨i₀, hi₀_some, hno_cyc⟩ := hnot
    have hi₀_dom : i₀ ∈ outMapDom F := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_some⟩
    let Good := (outMapDom F).powerset.filter (fun S => IsOutForest (restrictOutMap F S))
    rw [← Finset.sum_filter_add_sum_filter_not Good (fun S => i₀ ∈ S)]
    have hbij : ∑ S ∈ Good.filter (fun S => i₀ ∈ S), (-1 : ℤ) ^ ((outMapDom F).card - S.card) =
        -(∑ S ∈ Good.filter (fun S => i₀ ∉ S), (-1 : ℤ) ^ ((outMapDom F).card - S.card)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun S _ => S.erase i₀) ?_ ?_ ?_ ?_
      · intro S hS
        have hSG : S ∈ Good := (Finset.mem_filter.mp hS).1
        have hiS : i₀ ∈ S := (Finset.mem_filter.mp hS).2
        have hSD : S ⊆ outMapDom F := Finset.mem_powerset.mp (Finset.mem_filter.mp hSG).1
        have hfor : IsOutForest (restrictOutMap F S) := (Finset.mem_filter.mp hSG).2
        have hfor' : IsOutForest (restrictOutMap F (S.erase i₀)) := by
          rw [← outForest_restrict_noncycle_iff F hno_cyc (S.erase i₀), Finset.insert_erase hiS]
          exact hfor
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset i₀ S).trans hSD), hfor'⟩, Finset.notMem_erase i₀ S⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 := (Finset.mem_filter.mp hS₁).2; have h2 := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro T hT
        have hTG : T ∈ Good := (Finset.mem_filter.mp hT).1
        have hiT : i₀ ∉ T := (Finset.mem_filter.mp hT).2
        have hTD : T ⊆ outMapDom F := Finset.mem_powerset.mp (Finset.mem_filter.mp hTG).1
        have hfor : IsOutForest (restrictOutMap F T) := (Finset.mem_filter.mp hTG).2
        have hfor' : IsOutForest (restrictOutMap F (insert i₀ T)) :=
          (outForest_restrict_noncycle_iff F hno_cyc T).mpr hfor
        exact ⟨insert i₀ T, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi₀_dom hTD), hfor'⟩, Finset.mem_insert_self i₀ T⟩,
          Finset.erase_insert hiT⟩
      · intro S hS
        have hSG : S ∈ Good := (Finset.mem_filter.mp hS).1
        have hiS : i₀ ∈ S := (Finset.mem_filter.mp hS).2
        have hle : S.card ≤ (outMapDom F).card := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hSG).1)
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i₀, hiS⟩
        rw [Finset.card_erase_of_mem hiS,
          show (outMapDom F).card - (S.card - 1) = ((outMapDom F).card - S.card) + 1 by omega, pow_succ]
        ring
    rw [hbij, neg_add_cancel]
  -- Step 3: Expand LHS `det (1 - M) = det (1 - M)ᵀ` over `(D, σ)` pairs (`∀ i ∉ D, σ i = i`)!
  have hLHS_expand :
      Matrix.det (1 - M) =
      ∑ D : Finset (Fin h),
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin h))).filter (fun σ => ∀ i ∉ D, σ i = i),
          (((Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ D.card : ℤ) : R) *
          ∏ i : Fin h, if i ∈ D then M i (σ i) else 1 := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    have hperm : ∀ σ : Equiv.Perm (Fin h),
        ∏ i : Fin h, (1 - M)ᵀ (σ i) i =
        ∑ D ∈ (Finset.univ : Finset (Fin h)).powerset.filter (fun D => ∀ i ∉ D, σ i = i),
          (-1 : R) ^ D.card * ∏ i : Fin h, if i ∈ D then M i (σ i) else 1 := fun σ => by
      let Move := Finset.univ.filter (fun i : Fin h => σ i ≠ i)
      let Fix := Finset.univ.filter (fun i : Fin h => σ i = i)
      have hdisj : Disjoint Move Fix := Finset.disjoint_left.mpr fun i h1 h2 =>
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : Move ∪ Fix = Finset.univ := by
        ext i; simp only [Move, Fix, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hsplit : ∏ i : Fin h, (1 - M)ᵀ (σ i) i =
          (∏ i ∈ Move, (-M i (σ i))) * (∏ i ∈ Fix, (1 + (-M i (σ i)))) := by
        rw [← hunion, Finset.prod_union hdisj]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ σ i := Ne.symm (Finset.mem_filter.mp hi).2
          simp [Matrix.transpose_apply, hne]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have heq : σ i = i := (Finset.mem_filter.mp hi).2
          rw [Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, ite_eq_left heq.symm, sub_eq_add_neg]
      rw [hsplit, Finset.prod_one_add, Finset.mul_sum]
      refine Finset.sum_bij (fun A _ => Move ∪ A) ?_ ?_ ?_ ?_
      · intro A hA
        have hAF : A ⊆ Fix := Finset.mem_powerset.mp hA
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun i hi => ?_⟩
        by_contra hne
        exact hi (Finset.mem_union_left A (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
      · intro A₁ hA₁ A₂ hA₂ heq
        have h1 : Disjoint Move A₁ := hdisj.mono_right (Finset.mem_powerset.mp hA₁)
        have h2 : Disjoint Move A₂ := hdisj.mono_right (Finset.mem_powerset.mp hA₂)
        ext i; have := Finset.ext_iff.mp heq i
        simp only [Finset.mem_union] at this
        constructor
        · intro hi; rcases this.mp (Or.inr hi) with hm | h
          · exact absurd hi (Finset.disjoint_left.mp h1 hm)
          · exact h
        · intro hi; rcases this.mpr (Or.inr hi) with hm | h
          · exact absurd hi (Finset.disjoint_left.mp h2 hm)
          · exact h
      · intro D hD
        have hMD : Move ⊆ D := fun i hi => by
          by_contra hiD; exact (Finset.mem_filter.mp hi).2 ((Finset.mem_filter.mp hD).2 i hiD)
        refine ⟨D ∩ Fix, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
        ext i; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (hm | ⟨hd, _⟩); exact hMD hm; exact hd
        · intro hd
          by_cases hne : σ i ≠ i
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          · push Not at hne; exact Or.inr ⟨hd, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      · intro A hA
        have hdisjMA : Disjoint Move A := hdisj.mono_right (Finset.mem_powerset.mp hA)
        rw [← Finset.prod_union hdisjMA]
        have hneg : ∏ i ∈ Move ∪ A, (-M i (σ i)) = (-1 : R) ^ (Move ∪ A).card * ∏ i ∈ Move ∪ A, M i (σ i) := by
          rw [Finset.prod_congr rfl (fun i _ => neg_eq_neg_one_mul (M i (σ i))),
            Finset.prod_mul_distrib, Finset.prod_const]
        rw [hneg, Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 2; ext i; simp
    simp_rw [hperm, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
    trans ∑ σ : Equiv.Perm (Fin h), ∑ D : Finset (Fin h),
        if (∀ i ∉ D, σ i = i) then
          (((Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ D.card : ℤ) : R) *
            ∏ i : Fin h, if i ∈ D then M i (σ i) else 1
        else 0
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset (Finset (Fin h))).filter (fun D => ∀ i ∉ D, σ i = i) =
          (Finset.univ : Finset (Fin h)).powerset.filter (fun D => ∀ i ∉ D, σ i = i) := by
        ext D; simp
      rw [hfilt]; refine Finset.sum_congr rfl fun D _ => ?_; push_cast; ring
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [← Finset.sum_filter]
  -- Step 4: Biject `(D, σ)` pairs with `IsCycleUnionOutMap F`!
  rw [hLHS_expand, hRHS_expand]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ IsCycleUnionOutMap]
  have hzero_rest : ∑ F ∈ Finset.univ.filter (fun F : PartialOutMap h => ¬IsCycleUnionOutMap F),
      ((∑ S ∈ (outMapDom F).powerset.filter (fun S => IsOutForest (restrictOutMap F S)),
          (-1 : ℤ) ^ ((outMapDom F).card - S.card) : ℤ) : R) *
        (∏ i : Fin h, match F i with | some j => M i j | none => 1) = 0 := by
    refine Finset.sum_eq_zero fun F hF => ?_
    rw [hnon_cyc_zero F (Finset.mem_filter.mp hF).2, Int.cast_zero, zero_mul]
  rw [hzero_rest, add_zero]
  trans ∑ p ∈ (Finset.univ : Finset (Finset (Fin h))).sigma
        (fun D => (Finset.univ : Finset (Equiv.Perm (Fin h))).filter (fun σ => ∀ i ∉ D, σ i = i)),
      (((Equiv.Perm.sign p.2 : ℤ) * (-1 : ℤ) ^ p.1.card : ℤ) : R) *
        ∏ i : Fin h, if i ∈ p.1 then M i (p.2 i) else 1
  · rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => (fun i => if i ∈ p.1 then some (p.2 i) else none : PartialOutMap h)) ?_ ?_ ?_ ?_
  · rintro ⟨D, σ⟩ hp
    have hfix : ∀ i ∉ D, σ i = i := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    have hiD : i ∈ D := by by_contra hni; simp only [hni, ↓reduceIte] at hi; cases hi
    obtain ⟨L, hLpos, hL⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σ)
    have hσ_D : ∀ y ∈ D, σ y ∈ D := fun y hy => by
      by_contra hny; have := σ.injective (hfix (σ y) hny); exact hny (this.symm ▸ hy)
    have hiter : ∀ t : ℕ, iterateOutMap (fun x => if x ∈ D then some (σ x) else none) t i = some ((σ ^ t) i) := fun t => by
      induction t with
      | zero => rfl
      | succ t iht =>
          dsimp only [iterateOutMap]; rw [iht]
          have htD : (σ ^ t) i ∈ D := by
            clear iht; induction t with
            | zero => exact hiD
            | succ t' iht' => rw [pow_succ', Equiv.Perm.mul_apply]; exact hσ_D _ iht'
          dsimp only [Option.bind]; simp only [htD, ↓reduceIte, pow_succ', Equiv.Perm.mul_apply]
    have hret : iterateOutMap (fun x => if x ∈ D then some (σ x) else none) L i = some i := by
      rw [hiter L, hL]; rfl
    exact iterateOutMap_cycle_exists_short _ hLpos hret
  · rintro ⟨D₁, σ₁⟩ hp₁ ⟨D₂, σ₂⟩ hp₂ heq
    have hfix₁ : ∀ i ∉ D₁, σ₁ i = i := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
    have hfix₂ : ∀ i ∉ D₂, σ₂ i = i := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
    have hDeq : D₁ = D₂ := by
      ext i; have hi := congrFun heq i
      by_cases h1 : i ∈ D₁ <;> by_cases h2 : i ∈ D₂
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at hi; cases hi
      · simp only [h1, h2, ↓reduceIte] at hi; cases hi
      · simp [h1, h2]
    subst hDeq
    have hσeq : σ₁ = σ₂ := Equiv.ext fun i => by
      by_cases h1 : i ∈ D₁
      · have hi := congrFun heq i; simp only [h1, ↓reduceIte] at hi; exact Option.some.inj hi
      · rw [hfix₁ i h1, hfix₂ i h1]
    subst hσeq; rfl
  · intro F hF
    have hC : IsCycleUnionOutMap F := (Finset.mem_filter.mp hF).2
    obtain ⟨σ, hfix, hin⟩ := cycleUnion_to_perm F hC
    refine ⟨⟨outMapDom F, σ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩⟩, ?_⟩
    funext i
    by_cases hi : i ∈ outMapDom F
    · simp only [hi, ↓reduceIte]; exact (hin i hi).symm
    · simp only [hi, ↓reduceIte]
      cases hFi : F i with
      | none => rfl
      | some _ => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hFi]; rfl⟩) hi
  · rintro ⟨D, σ⟩ hp
    have hfix : ∀ i ∉ D, σ i = i := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    have hdom : outMapDom (fun i => if i ∈ D then some (σ i) else none) = D := by
      ext i; simp only [outMapDom, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ D <;> simp [hi]
    rw [hdom, cycleUnion_coeff_eq_sign D.card D rfl σ hfix]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ D <;> simp [hi]

/-- **Elementary Tutte–MacMahon Boson–Fermion Out-Forest Identity over `MvPolynomial (Fin h) ℝ` (`V52` Thm 1.1):**
    For ANY real matrix `W : Matrix (Fin h) (Fin h) ℝ`, the denominator-free multivariate polynomial
    identity holds identically in `MvPolynomial (Fin h) ℝ`:
    `det(I - W * diag(X)) = ∑_{f ∈ OutForestSet h} (∏_{f i = some j} W i j * X j) * ∏_{f i = none} (1 - (W X)_i)`. -/
theorem tutteMacMahon_outForest_mvPolynomial_identity {h : ℕ} (W : Matrix (Fin h) (Fin h) ℝ) :
    let WM : Matrix (Fin h) (Fin h) (MvPolynomial (Fin h) ℝ) :=
      W.map MvPolynomial.C * Matrix.diagonal MvPolynomial.X
    Matrix.det (1 - WM) =
      ∑ f ∈ OutForestSet h,
        (∏ i ∈ outMapDom f, match f i with | some j => MvPolynomial.C (W i j) * MvPolynomial.X j | none => 1) *
        (∏ i ∈ Finset.univ \ outMapDom f, (1 - ∑ j : Fin h, MvPolynomial.C (W i j) * MvPolynomial.X j)) := by
  intro WM
  have hWM_ij : ∀ i j : Fin h, WM i j = MvPolynomial.C (W i j) * MvPolynomial.X j := fun i j => by
    simp [WM, Matrix.mul_diagonal]
  rw [matrix_det_one_sub_eq_outForest_sum WM]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hdisj : Disjoint (outMapDom f) (Finset.univ \ outMapDom f) := disjoint_sdiff_self_right
  have hunion : outMapDom f ∪ (Finset.univ \ outMapDom f) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hsplit : ∀ g : Fin h → MvPolynomial (Fin h) ℝ, ∏ i : Fin h, g i =
      (∏ i ∈ outMapDom f, g i) * (∏ i ∈ Finset.univ \ outMapDom f, g i) := fun g => by
    rw [← Finset.prod_union hdisj, hunion]
  rw [hsplit]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
    simp only [hj, hWM_ij i j]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hnot := (Finset.mem_sdiff.mp hi).2
    have hnone : f i = none := by
      cases hfi : f i with
      | none => rfl
      | some _ => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hfi]; rfl⟩) hnot
    simp only [hnone, hWM_ij]

/-- **`P_t`-Slice Bernstein Expansion & Girth-`q` Coefficient Lock (`V52` Thm 2.1):**
    For ANY `QFree(q)` digraph `D` on `Fin h` (`h > 0`), ANY row-stochastic matrix `P` supported
    on arcs of `D` (`P i j ≠ 0 → D.adj i j = true`, `∑_j P i j = 1`), and EVERY real `u : ℝ`:
    1. `det (1 - u • P) = ∑_{k=0}^{h-1} τ_k u^k (1 - u)^{h - k}` where
       `τ_k := ∑_{f ∈ OutForestSet h, |dom f| = k} ∏_{i ∈ dom f} P i (f i)`.
    2. For EVERY `0 ≤ k ≤ q` (with `k < h`), **`τ_k = Nat.choose h k`** identically! -/
theorem ptSlice_bernstein_girth_q_lock {h q : ℕ} (hh : 0 < h)
    (D : OrientedDigraph h) (hfree : ¬D.hasDirectedCycleLe q)
    (P : Matrix (Fin h) (Fin h) ℝ)
    (hP_supp : ∀ i j : Fin h, P i j ≠ 0 → D.adj i j = true)
    (hP_row : ∀ i : Fin h, ∑ j : Fin h, P i j = 1) :
    let τ : ℕ → ℝ := fun k =>
      ∑ f ∈ (OutForestSet h).filter (fun f => (outMapDom f).card = k),
        ∏ i : Fin h, match f i with | some j => P i j | none => 1
    (∀ u : ℝ, Matrix.det (1 - u • P) =
      ∑ k ∈ Finset.range h, τ k * u ^ k * (1 - u) ^ (h - k)) ∧
    (∀ k : ℕ, k ≤ q → k < h → τ k = (Nat.choose h k : ℝ)) := by
  intro τ
  -- First show every out-forest has `|outMapDom f| < h` (by pigeonhole on `Fin h`).
  have hcard_lt : ∀ f ∈ OutForestSet h, (outMapDom f).card < h := fun f hf => by
    have hfor : IsOutForest f := (Finset.mem_filter.mp hf).2
    by_contra hge; push Not at hge
    have hall : outMapDom f = Finset.univ :=
      Finset.eq_univ_of_card (outMapDom f) (by
        rw [Fintype.card_fin]
        exact le_antisymm (by simpa using Finset.card_le_card (Finset.subset_univ (outMapDom f))) hge)
    have hsome : ∀ i : Fin h, ∃ j, f i = some j := fun i => by
      have hi : i ∈ outMapDom f := hall.symm ▸ Finset.mem_univ i
      exact Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
    let g : Fin h → Fin h := fun i => (hsome i).choose
    have hg : ∀ i, f i = some (g i) := fun i => (hsome i).choose_spec
    have hiter : ∀ (t : ℕ) (v : Fin h), iterateOutMap f t v = some (g^[t] v) := fun t => by
      induction t with
      | zero => intro _; rfl
      | succ t iht =>
          intro v; dsimp only [iterateOutMap]; rw [iht v, Option.bind_some, hg, Function.iterate_succ_apply']
    let v0 : Fin h := ⟨0, hh⟩
    have hnotinj : ¬Function.Injective (fun t : Fin (h + 1) => g^[t.val] v0) := fun hinj => by
      have := Fintype.card_le_of_injective _ hinj; simp at this
    unfold Function.Injective at hnotinj; push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hab.symm hne.symm (by have := Fin.val_ne_of_ne hne; omega)
    have hret : iterateOutMap f (b.val - a.val) (g^[a.val] v0) = some (g^[a.val] v0) := by
      rw [hiter, ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hab]
    exact hfor (b.val - a.val) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (g^[a.val] v0) hret
  constructor
  · intro u
    rw [matrix_det_one_sub_eq_outForest_sum (u • P)]
    have hterm : ∀ f ∈ OutForestSet h,
        (∏ i : Fin h, match f i with | some j => (u • P) i j | none => 1 - ∑ j : Fin h, (u • P) i j) =
        (∏ i : Fin h, match f i with | some j => P i j | none => 1) *
          u ^ (outMapDom f).card * (1 - u) ^ (h - (outMapDom f).card) := fun f _ => by
      have hdisj : Disjoint (outMapDom f) (Finset.univ \ outMapDom f) := disjoint_sdiff_self_right
      have hunion : outMapDom f ∪ (Finset.univ \ outMapDom f) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hsplit : ∀ g : Fin h → ℝ, ∏ i : Fin h, g i =
          (∏ i ∈ outMapDom f, g i) * (∏ i ∈ Finset.univ \ outMapDom f, g i) := fun g => by
        rw [← Finset.prod_union hdisj, hunion]
      rw [hsplit, hsplit]
      have h1 : ∏ i ∈ outMapDom f,
          (match f i with | some j => (u • P) i j | none => 1 - ∑ j : Fin h, (u • P) i j) =
          (∏ i ∈ outMapDom f, match f i with | some j => P i j | none => 1) * u ^ (outMapDom f).card := by
        have hpt : ∀ i ∈ outMapDom f,
            (match f i with | some j => (u • P) i j | none => 1 - ∑ j : Fin h, (u • P) i j) =
            (match f i with | some j => P i j | none => 1) * u := fun i hi => by
          obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
          simp only [hj, Matrix.smul_apply, smul_eq_mul, mul_comm]
        rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_const]
      have h2 : ∏ i ∈ Finset.univ \ outMapDom f,
          (match f i with | some j => (u • P) i j | none => 1 - ∑ j : Fin h, (u • P) i j) =
          (1 - u) ^ (h - (outMapDom f).card) := by
        have hpt : ∀ i ∈ Finset.univ \ outMapDom f,
            (match f i with | some j => (u • P) i j | none => 1 - ∑ j : Fin h, (u • P) i j) = 1 - u := fun i hi => by
          have hnot := (Finset.mem_sdiff.mp hi).2
          have hnone : f i = none := by
            cases hfi : f i with
            | none => rfl
            | some _ => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hfi]; rfl⟩) hnot
          simp only [hnone, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hP_row i, mul_one]
        have hcs : (Finset.univ \ outMapDom f).card = h - (outMapDom f).card := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (outMapDom f))
          simp only [Finset.card_univ, Fintype.card_fin] at this; omega
        rw [Finset.prod_congr rfl hpt, Finset.prod_const, hcs]
      have h3 : ∏ i ∈ Finset.univ \ outMapDom f, (match f i with | some j => P i j | none => 1) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hnot := (Finset.mem_sdiff.mp hi).2
        cases hfi : f i with
        | none => rfl
        | some _ => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hfi]; rfl⟩) hnot
      rw [h1, h2, h3, mul_one, mul_assoc]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_range.mpr (hcard_lt f hf))]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [τ]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]
  · intro k hkq _
    -- Every `f` with `|outMapDom f| = k ≤ q` and nonzero `P`-weight is AUTOMATICALLY acyclic!
    have hall_acyc : ∀ f : PartialOutMap h, (outMapDom f).card = k →
        (∏ i : Fin h, match f i with | some j => P i j | none => 1) ≠ 0 → IsOutForest f := by
      intro f hcard hnz m hm v hret
      -- The cycle at `v` stays inside `outMapDom f` and has minimal length `1 ≤ L ≤ |outMapDom f| = k ≤ q`!
      have hwalk_of_iter : ∀ (t : ℕ) (x y : Fin h), iterateOutMap f t x = some y → D.hasWalk t x y := fun t => by
        induction t with
        | zero => intro x y h; exact Option.some.inj h
        | succ t iht =>
            intro x y h
            dsimp only [iterateOutMap] at h
            cases hcur : iterateOutMap f t x with
            | none => rw [hcur] at h; cases h
            | some u =>
                rw [hcur] at h
                change f u = some y at h
                have hPnz : P u y ≠ 0 := fun hz =>
                  hnz (Finset.prod_eq_zero (Finset.mem_univ u) (by rw [h]; dsimp only; exact hz))
                exact D.hasWalk_trans (iht x u hcur) ⟨y, hP_supp u y hPnz, rfl⟩
      -- Shorten the cycle to length `≤ |outMapDom f| = k` via pigeonhole on `outMapDom f`!
      have hshort : ∃ L : ℕ, 1 ≤ L ∧ L ≤ k ∧ iterateOutMap f L v = some v := by
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        -- Strong induction on `m`: if `m > k`, two of `0, 1, ..., k` hit the same vertex in `outMapDom f`!
        clear hm
        induction m using Nat.strong_induction_on with
        | h m ihm =>
            by_cases hmk : m ≤ k
            · exact ⟨m, hm1, hmk, hret⟩
            · have hmem : ∀ t ≤ m, ∃ u ∈ outMapDom f, iterateOutMap f t v = some u := fun t ht => by
                have hadd := iterateOutMap_add f t (m - t) v
                rw [Nat.add_sub_of_le ht, hret] at hadd
                cases hcur : iterateOutMap f t v with
                | none => rw [hcur] at hadd; cases hadd
                | some u =>
                    -- Also `u ∈ outMapDom f` since `t + 1` steps from `v` exist (by periodicity `m`)!
                    have hstep : ∃ w, f u = some w := by
                      by_cases htm : t < m
                      · have h1 := iterateOutMap_add f 1 (m - t - 1) u
                        have h2 := iterateOutMap_add f t (m - t) v
                        rw [Nat.add_sub_of_le ht, hret, hcur, Option.bind_some] at h2
                        rw [show 1 + (m - t - 1) = m - t by omega, ← h2] at h1
                        dsimp only [iterateOutMap, Option.bind] at h1
                        cases hfu : f u with
                        | none => rw [hfu] at h1; cases h1
                        | some w => exact ⟨w, rfl⟩
                      · have hteq : t = m := by omega
                        rw [hteq, hret] at hcur; have huv : u = v := Option.some.inj hcur.symm
                        rw [huv]
                        have h1 := iterateOutMap_add f 1 (m - 1) v
                        rw [show 1 + (m - 1) = m by omega, hret] at h1
                        dsimp only [iterateOutMap, Option.bind] at h1
                        cases hfv : f v with
                        | none => rw [hfv] at h1; cases h1
                        | some w => exact ⟨w, rfl⟩
                    obtain ⟨w, hw⟩ := hstep
                    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by rw [hw]; rfl⟩, rfl⟩
              let g : Fin (k + 1) → outMapDom f := fun t => ⟨(hmem t.val (by omega)).choose, (hmem t.val (by omega)).choose_spec.1⟩
              have hg : ∀ t : Fin (k + 1), iterateOutMap f t.val v = some (g t).1 :=
                fun t => (hmem t.val (by omega)).choose_spec.2
              have hnotinj : ¬Function.Injective g := fun hinj => by
                have := Fintype.card_le_of_injective g hinj
                simp only [Fintype.card_fin, Fintype.card_coe, hcard] at this; omega
              unfold Function.Injective at hnotinj; push Not at hnotinj
              obtain ⟨a, b, hab, hne⟩ := hnotinj
              wlog hlt : a.val < b.val generalizing a b
              · exact this b a hab.symm hne.symm (by have := Fin.val_ne_of_ne hne; omega)
              have hstep_b : iterateOutMap f (m - b.val) (g b).1 = some v := by
                have h1 := iterateOutMap_add f b.val (m - b.val) v
                rw [Nat.add_sub_of_le (by omega), hret, hg b] at h1; exact h1.symm
              have hsh : iterateOutMap f (a.val + (m - b.val)) v = some v := by
                rw [iterateOutMap_add, hg a, congrArg Subtype.val hab]; exact hstep_b
              exact ihm (a.val + (m - b.val)) (by omega) hsh (by omega)
      obtain ⟨L, hL1, hLk, hretL⟩ := hshort
      exact hfree ⟨L, hL1, by omega, v, hwalk_of_iter L v v hretL⟩
    -- Hence `τ k = ∑_{f, |outMapDom f| = k} ∏ P = ∑_{S, |S| = k} ∏_{i ∈ S} (∑_j P i j) = choose h k`!
    dsimp only [τ]
    have hdrop : ∑ f ∈ (OutForestSet h).filter (fun f => (outMapDom f).card = k),
          (∏ i : Fin h, match f i with | some j => P i j | none => 1) =
        ∑ f ∈ (Finset.univ : Finset (PartialOutMap h)).filter (fun f => (outMapDom f).card = k),
          (∏ i : Fin h, match f i with | some j => P i j | none => 1) := by
      refine Finset.sum_subset (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ f, (Finset.mem_filter.mp hf).2⟩) ?_
      intro f hf hnot
      by_contra hnz
      have hcard := (Finset.mem_filter.mp hf).2
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, hall_acyc f hcard hnz⟩, hcard⟩)
    rw [hdrop]
    rw [← Finset.sum_fiberwise_of_maps_to (g := outMapDom)
      (t := (Finset.univ : Finset (Fin h)).powersetCard k)
      (fun f hf => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩)]
    have hS_one : ∀ S ∈ (Finset.univ : Finset (Fin h)).powersetCard k,
        ∑ f ∈ ((Finset.univ : Finset (PartialOutMap h)).filter (fun f => (outMapDom f).card = k)).filter
            (fun f => outMapDom f = S),
          (∏ i : Fin h, match f i with | some j => P i j | none => 1) = 1 := fun S hS => by
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      -- Biject `{f | outMapDom f = S}` with `S → Fin h`!
      have hfilt : ((Finset.univ : Finset (PartialOutMap h)).filter (fun f => (outMapDom f).card = k)).filter
            (fun f => outMapDom f = S) =
          Finset.univ.filter (fun f : PartialOutMap h => outMapDom f = S) := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h.symm ▸ hScard.symm ▸ rfl, h⟩
      rw [hfilt]
      have hprod_one : (1 : ℝ) = ∏ i : S, ∑ j : Fin h, P i.1 j := by
        symm; exact Finset.prod_eq_one fun i _ => hP_row i.1
      conv_rhs => rw [hprod_one, Fintype.prod_sum]
      refine (Finset.sum_bij (fun (g : S → Fin h) _ =>
        (fun i => if hi : i ∈ S then some (g ⟨i, hi⟩) else none : PartialOutMap h)) ?_ ?_ ?_ ?_).symm
      · intro g _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        ext i; simp only [outMapDom, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ S <;> simp [hi]
      · intro g₁ _ g₂ _ heq
        funext ⟨i, hi⟩
        have := congrFun heq i; simp only [hi, ↓reduceDIte] at this
        exact Option.some.inj this
      · intro f hf
        have hdom : outMapDom f = S := (Finset.mem_filter.mp hf).2
        have hsome : ∀ x : S, ∃ j, f x.1 = some j := fun x => by
          have hx : x.1 ∈ outMapDom f := hdom.symm ▸ x.2
          exact Option.isSome_iff_exists.mp (Finset.mem_filter.mp hx).2
        refine ⟨fun x => (hsome x).choose, Finset.mem_univ _, ?_⟩
        funext i
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceDIte]; exact ((hsome ⟨i, hi⟩).choose_spec).symm
        · simp only [hi, ↓reduceDIte]
          cases hfi : f i with
          | none => rfl
          | some _ => exact absurd (hdom ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hfi]; rfl⟩) hi
      · intro g _
        have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
        have hunion : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        conv_rhs => rw [← hunion, Finset.prod_union hdisj]
        have hrest : ∏ i ∈ Finset.univ \ S,
            (match (if hi : i ∈ S then some (g ⟨i, hi⟩) else none) with | some j => P i j | none => 1) = 1 := by
          refine Finset.prod_eq_one fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
        rw [hrest, mul_one, ← Finset.prod_coe_sort S]
        refine Finset.prod_congr rfl fun x _ => by simp [x.2]
    rw [Finset.sum_congr rfl hS_one, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-! ==========================================================================
    Part 4 — `r`-Jet Integral Cocycle Depth Obstruction & Exact Causal Barrier (`V53`)
    ========================================================================== -/

/-- Number of times `(r + 1)`-walk `e` appears as a periodic window along closed `m`-walk `W`. -/
noncomputable def periodicWindowCount {n m r : ℕ} {F : OrientedDigraph n}
    (W : WalkK F m) (hm : 0 < m) (hclosed : W.vert ⟨m, Nat.lt_succ_self m⟩ = W.vert 0)
    (e : WalkK F (r + 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin m => periodicWindow W hm hclosed (r + 1) j.val = e).card

/-- **`r`-Jet Integral Cocycle Depth-Obstruction Theorem (`V53` Thm C2):**
    Fix `q ≥ 2`, `r, k : ℕ` with `k ≤ r + q`, and any finite digraph `F` with `δ^+(F), δ^-(F) ≥ 1`.
    If there exist two finite weighted collections of closed walks `(Z₁, Z₀)` in `F` with
    nonnegative weights `w₁, w₀ ≥ 0`, **identical `(r + 1)`-walk marginals** on `E(L^r(F))`, and
    **strictly positive winding surplus**:
    `∑ i, w₁ i * ⌈L₁ i / (2q + 1)⌉ > ∑ j, w₀ j * ⌊2 L₀ j / (2q + 1)⌋`,
    then **`F` does NOT admit a homomorphism into `hostTower q hq k`** (with ZERO enumeration of `G_k`!). -/
theorem rJet_integral_cocycle_depth_obstruction {n q r k a b : ℕ} (hq : 2 ≤ q) (hk : k ≤ r + q)
    {F : OrientedDigraph n}
    (hout : ∀ v : Fin n, ∃ u, F.adj v u = true) (hin : ∀ v : Fin n, ∃ u, F.adj u v = true)
    (L₁ : Fin a → ℕ) (hL₁_pos : ∀ i, 0 < L₁ i)
    (W₁ : ∀ i : Fin a, WalkK F (L₁ i))
    (hW₁_cl : ∀ i : Fin a, (W₁ i).vert ⟨L₁ i, Nat.lt_succ_self _⟩ = (W₁ i).vert 0)
    (w₁ : Fin a → ℝ) (hw₁ : ∀ i, 0 ≤ w₁ i)
    (L₀ : Fin b → ℕ) (hL₀_pos : ∀ j, 0 < L₀ j)
    (W₀ : ∀ j : Fin b, WalkK F (L₀ j))
    (hW₀_cl : ∀ j : Fin b, (W₀ j).vert ⟨L₀ j, Nat.lt_succ_self _⟩ = (W₀ j).vert 0)
    (w₀ : Fin b → ℝ) (hw₀ : ∀ j, 0 ≤ w₀ j)
    (hmarg : ∀ e : WalkK F (r + 1),
      ∑ i : Fin a, w₁ i * (periodicWindowCount (W₁ i) (hL₁_pos i) (hW₁_cl i) e : ℝ) =
      ∑ j : Fin b, w₀ j * (periodicWindowCount (W₀ j) (hL₀_pos j) (hW₀_cl j) e : ℝ))
    (hsurplus :
      ∑ j : Fin b, w₀ j * (((2 * L₀ j) / (2 * q + 1) : ℕ) : ℝ) <
      ∑ i : Fin a, w₁ i * (((L₁ i + 2 * q) / (2 * q + 1) : ℕ) : ℝ)) :
    ¬Nonempty (DigraphHom F (hostTower q hq k)) := by
  intro hhom
  obtain ⟨c, hc⟩ := (hom_hostTower_iff_isWalkHom hq F k).mp hhom
  -- First lift `c` to depth `k' = max k r` (if `k < r`, just evaluate `c` on the `k`-prefix!) so `r ≤ k' ≤ r + q`!
  let k' : ℕ := max k r
  have hr_le : r ≤ k' := le_max_right k r
  have hk_le : k ≤ k' := le_max_left k r
  have hk'_le : k' ≤ r + q := max_le hk (by omega)
  let c' : WalkK F k' → Fin (2 * q + 1) := fun w => c (walkPrefix hk_le w)
  have hc' : IsWalkHom F (baseHost q hq) k' c' := fun w₁ w₂ ⟨w, hw1, hw2⟩ => by
    apply hc
    refine ⟨{ vert := fun i => w.vert ⟨i.val, by omega⟩, step := fun i => w.step ⟨i.val, by omega⟩ },
      fun i => hw1 ⟨i.val, by omega⟩, fun i => hw2 ⟨i.val, by omega⟩⟩
  -- Every `r`-prefix alternating rectangle of `c'` vanishes since `2 * (k' - r) ≤ 2 * q < 2 * q + 1`!
  have hrect : ∀ (v : Fin n) (h₁ h₂ f₁ f₂ : WalkK F k')
      (hh1 : h₁.vert ⟨k', Nat.lt_succ_self k'⟩ = v) (hh2 : h₂.vert ⟨k', Nat.lt_succ_self k'⟩ = v)
      (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
      walkPrefix hr_le f₁ = walkPrefix hr_le f₂ →
      altRectDiff c' h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0 := by
    intro v h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 hpre
    have hagree : ∀ t : Fin (k' + 1), t.val ≤ r → f₁.vert t = f₂.vert t := fun t ht => by
      have := congrArg (fun w => w.vert ⟨t.val, by omega⟩) hpre
      exact this
    obtain ⟨m, hm⟩ := altRectDiff_dvd_circumference hq c' hc' h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2
    have habs := altRectDiff_abs_le_two_mul_tail c' h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 hr_le hagree
    rw [hm, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((2 * q + 1 : ℕ) : ℤ))] at habs
    have hlt : 2 * ((k' - r : ℕ) : ℤ) < ((2 * q + 1 : ℕ) : ℤ) := by omega
    have hm0 : |m| = 0 := by nlinarith [abs_nonneg m]
    rw [abs_eq_zero.mp hm0, mul_zero] at hm; exact hm
  obtain ⟨φ, hφ⟩ := (bockstein_descends_iff_prefix_rect_zero hq hr_le hout hin c' hc').2 hrect
  -- Express `closedWalkWind` via `periodicWindowCount` on finite type `WalkK F (r + 1)`!
  have hwind_eq : ∀ (m : ℕ) (W : WalkK F m) (hm : 0 < m)
      (hclosed : W.vert ⟨m, Nat.lt_succ_self m⟩ = W.vert 0),
      (closedWalkWind c' W hm hclosed : ℝ) =
      ∑ idx : Fin (walkKCard F (r + 1)),
        (periodicWindowCount W hm hclosed (walkKOfFin F idx) : ℝ) * (φ (walkKOfFin F idx) : ℝ) := by
    intro m W hm hclosed
    rw [hφ m W hm hclosed]
    push_cast
    let eW : { f : Fin (r + 1 + 1) → Fin n // ∀ i : Fin (r + 1), F.adj (f i.castSucc) (f i.succ) = true } ≃
        Fin (walkKCard F (r + 1)) :=
      Fintype.equivFin _
    let toIdx (w : WalkK F (r + 1)) : Fin (walkKCard F (r + 1)) := eW ⟨w.vert, w.step⟩
    have hof_to : ∀ w : WalkK F (r + 1), walkKOfFin F (toIdx w) = w := fun w => by
      apply walkK_ext
      exact congrArg Subtype.val (eW.symm_apply_apply ⟨w.vert, w.step⟩)
    have hto_of : ∀ idx : Fin (walkKCard F (r + 1)), toIdx (walkKOfFin F idx) = idx := fun idx =>
      eW.apply_symm_apply idx
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin m => toIdx (periodicWindow W hm hclosed (r + 1) j.val))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hfilt : (Finset.univ.filter fun j : Fin m => toIdx (periodicWindow W hm hclosed (r + 1) j.val) = idx) =
        Finset.univ.filter fun j : Fin m => periodicWindow W hm hclosed (r + 1) j.val = walkKOfFin F idx := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; rw [← h, hof_to]
      · intro h; rw [h, hto_of]
    rw [hfilt, Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
      Finset.sum_const, nsmul_eq_mul]; rfl
  -- Winding sandwich: `⌈L / (2q+1)⌉ ≤ wind ≤ ⌊2L / (2q+1)⌋` for every closed `L`-walk!
  have hwind_bounds : ∀ (m : ℕ) (W : WalkK F m) (hm : 0 < m)
      (hclosed : W.vert ⟨m, Nat.lt_succ_self m⟩ = W.vert 0),
      (((m + 2 * q) / (2 * q + 1) : ℕ) : ℝ) ≤ (closedWalkWind c' W hm hclosed : ℝ) ∧
      (closedWalkWind c' W hm hclosed : ℝ) ≤ (((2 * m) / (2 * q + 1) : ℕ) : ℝ) := by
    intro m W hm hclosed
    have hwrap := closedWalkStepSum_eq_mul_wrap hq c' hc' W hm hclosed
    have hdiv : ((2 * q + 1 : ℕ) : ℤ) * closedWalkWind c' W hm hclosed = closedWalkStepSum c' W hm hclosed := by
      unfold closedWalkWind; rw [hwrap, Int.mul_ediv_cancel_left _ (by omega)]
    have hlo : (m : ℤ) ≤ ((2 * q + 1 : ℕ) : ℤ) * closedWalkWind c' W hm hclosed := by
      rw [hdiv]
      calc (m : ℤ) = ∑ _j : Fin m, (1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => (circleStep_bounds q _ _).1
    have hhi : ((2 * q + 1 : ℕ) : ℤ) * closedWalkWind c' W hm hclosed ≤ 2 * (m : ℤ) := by
      rw [hdiv]
      calc _ ≤ ∑ _j : Fin m, (2 : ℤ) := Finset.sum_le_sum fun j _ => (circleStep_bounds q _ _).2
        _ = 2 * (m : ℤ) := by simp [mul_comm]
    have hceil_Z : (((m + 2 * q) / (2 * q + 1) : ℕ) : ℤ) ≤ closedWalkWind c' W hm hclosed := by
      have h1 : (2 * q + 1) * ((m + 2 * q) / (2 * q + 1)) ≤ m + 2 * q := Nat.mul_div_le _ _
      have h1Z : ((2 * q + 1 : ℕ) : ℤ) * (((m + 2 * q) / (2 * q + 1) : ℕ) : ℤ) ≤ (m : ℤ) + 2 * (q : ℤ) := by
        exact_mod_cast h1
      have hqZ : ((2 * q + 1 : ℕ) : ℤ) = 2 * (q : ℤ) + 1 := by push_cast; ring
      nlinarith only [hlo, h1Z, hqZ]
    have hfloor_Z : closedWalkWind c' W hm hclosed ≤ (((2 * m) / (2 * q + 1) : ℕ) : ℤ) := by
      have h2 : 2 * m < (2 * q + 1) * ((2 * m) / (2 * q + 1) + 1) := by
        have := Nat.lt_mul_div_succ (2 * m) (by omega : 0 < 2 * q + 1); linarith
      have h2Z : 2 * (m : ℤ) < ((2 * q + 1 : ℕ) : ℤ) * ((((2 * m) / (2 * q + 1) : ℕ) : ℤ) + 1) := by
        exact_mod_cast h2
      nlinarith only [hhi, h2Z]
    have hceil_R : (((m + 2 * q) / (2 * q + 1) : ℕ) : ℝ) ≤ (closedWalkWind c' W hm hclosed : ℝ) := by
      simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ).mpr hceil_Z)
    have hfloor_R : (closedWalkWind c' W hm hclosed : ℝ) ≤ (((2 * m) / (2 * q + 1) : ℕ) : ℝ) := by
      simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ).mpr hfloor_Z)
    exact ⟨hceil_R, hfloor_R⟩
  -- Pair with `(Z₁, Z₀)`: equal marginals force `∑ w₁ * wind = ∑ w₀ * wind`, contradicting `hsurplus`!
  have hpair_eq :
      ∑ i : Fin a, w₁ i * (closedWalkWind c' (W₁ i) (hL₁_pos i) (hW₁_cl i) : ℝ) =
      ∑ j : Fin b, w₀ j * (closedWalkWind c' (W₀ j) (hL₀_pos j) (hW₀_cl j) : ℝ) := by
    simp_rw [hwind_eq, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin b))]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have h1 : ∑ i : Fin a, w₁ i * ((periodicWindowCount (W₁ i) (hL₁_pos i) (hW₁_cl i) (walkKOfFin F idx) : ℝ) *
          (φ (walkKOfFin F idx) : ℝ)) =
        (∑ i : Fin a, w₁ i * (periodicWindowCount (W₁ i) (hL₁_pos i) (hW₁_cl i) (walkKOfFin F idx) : ℝ)) *
          (φ (walkKOfFin F idx) : ℝ) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ j : Fin b, w₀ j * ((periodicWindowCount (W₀ j) (hL₀_pos j) (hW₀_cl j) (walkKOfFin F idx) : ℝ) *
          (φ (walkKOfFin F idx) : ℝ)) =
        (∑ j : Fin b, w₀ j * (periodicWindowCount (W₀ j) (hL₀_pos j) (hW₀_cl j) (walkKOfFin F idx) : ℝ)) *
          (φ (walkKOfFin F idx) : ℝ) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2, hmarg (walkKOfFin F idx)]
  have h1_le : ∑ i : Fin a, w₁ i * (((L₁ i + 2 * q) / (2 * q + 1) : ℕ) : ℝ) ≤
      ∑ i : Fin a, w₁ i * (closedWalkWind c' (W₁ i) (hL₁_pos i) (hW₁_cl i) : ℝ) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hwind_bounds _ _ _ _).1 (hw₁ i)
  have h0_le : ∑ j : Fin b, w₀ j * (closedWalkWind c' (W₀ j) (hL₀_pos j) (hW₀_cl j) : ℝ) ≤
      ∑ j : Fin b, w₀ j * (((2 * L₀ j) / (2 * q + 1) : ℕ) : ℝ) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hwind_bounds _ _ _ _).2 (hw₀ j)
  linarith

/-- **Exact Causal Barrier Theorem `5.1+` (`V53` §1):**
    Let `h₁, h₂` (ending at `v`) and `f₁, f₂` (starting at `v`) be `k`-walks in `F`, and let
    `c : WalkK F k → Fin (2q + 1)` be ANY walk coloring. If there exists a causal barrier offset
    `t₀ ≤ k` separating past-dependence from future-dependence across the four concatenations
    `h_a · f_b`:
    - (`j ≤ t₀`): `c(slideWindow h_a f₁ j) = c(slideWindow h_a f₂ j)` for `a ∈ {1, 2}`
      (holds automatically whenever `f₁, f₂` share their first `t₀` edges!), and
    - (`t₀ ≤ j`): `c(slideWindow h₁ f_b j) = c(slideWindow h₂ f_b j)` for `b ∈ {1, 2}`
      (e.g., whenever a shared greedy LFMIS mark at `t₀` shields future colors from `h₁, h₂`!),
    then the alternating rectangle difference **`altRectDiff c h₁ h₂ f₁ f₂ = 0`** identically! -/
theorem exact_causal_barrier_zero_rect {n q k t₀ : ℕ} {F : OrientedDigraph n}
    (c : WalkK F k → Fin (2 * q + 1)) (h₁ h₂ f₁ f₂ : WalkK F k) {v : Fin n}
    (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
    (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v)
    (hleft1 : ∀ j : Fin (k + 1), j.val ≤ t₀ →
      c (slideWindow h₁ f₁ (hh1.trans hf1.symm) j) = c (slideWindow h₁ f₂ (hh1.trans hf2.symm) j))
    (hleft2 : ∀ j : Fin (k + 1), j.val ≤ t₀ →
      c (slideWindow h₂ f₁ (hh2.trans hf1.symm) j) = c (slideWindow h₂ f₂ (hh2.trans hf2.symm) j))
    (hright1 : ∀ j : Fin (k + 1), t₀ ≤ j.val →
      c (slideWindow h₁ f₁ (hh1.trans hf1.symm) j) = c (slideWindow h₂ f₁ (hh2.trans hf1.symm) j))
    (hright2 : ∀ j : Fin (k + 1), t₀ ≤ j.val →
      c (slideWindow h₁ f₂ (hh1.trans hf2.symm) j) = c (slideWindow h₂ f₂ (hh2.trans hf2.symm) j)) :
    altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0 := by
  unfold altRectDiff windowStepSum
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hlt : j.val < t₀
  · rw [hleft1 j.castSucc (by dsimp; omega), hleft1 j.succ (by dsimp; omega),
      hleft2 j.castSucc (by dsimp; omega), hleft2 j.succ (by dsimp; omega)]
    ring
  · rw [hright1 j.castSucc (by dsimp; omega), hright1 j.succ (by dsimp; omega),
      hright2 j.castSucc (by dsimp; omega), hright2 j.succ (by dsimp; omega)]
    ring

end DATG.Capstone

