import checkpoints.direct_capstone.DirectCH.DomPriceKernel

/-! # Structural locks for two-price certificates, FDN KKT pairs, and deficit Hessians

Four sharp structural theorems strengthening the `DomPrices` / `FDN` / `DEFICIT-FDN`
framework toward full Caccetta–Häggkvist:

1. **Universal rank and kernel lock on `DomPrices.Rigid`:**
   On every 2-free digraph, any vector `z` annihilating `inLoad D z` on a subset `U` satisfies
   `zᵀ E z = (∑ z)² - ‖z‖² - 2 ∑_{w ∉ U} z_w (Aᵀ z)_w`.
   Consequently, `DomPrices.Rigid` forces `ker(A_{:, J}ᵀ) ∩ 1⊥ ∩ {z|_{V \ J} = 0} = {0}`.
   In particular, when every head is inclusion-minimal (`J = V`), `ker(Aᵀ) ∩ 1⊥ = {0}`,
   so `ker(Aᵀ)` has dimension at most 1 and every nonzero `z ∈ ker(Aᵀ)` obeys `‖z‖² < (∑ z)²`.

2. **Exact LP dual obstruction bounds for `DomPrices.Full` (signed and nonnegative):**
   Any `x, h ≥ 0` with `Aᵀ x ≥ 1`, `supp(h) ⊆ J`, and `E x = A h` bounds every signed
   `DomPrices.Full` certificate by `c ≤ ∑ h` (and `E x ≤ A h` bounds every nonnegative
   certificate `y ≥ 0`). Together with `check_dom_price_structure.py`'s exact 74-vertex
   `OneWay(k=12, dB=11)` witness (`37/33 < 3`, 3-free, `J = V`, `Rigid`), this certifies that
   `IncomingCuts` is strictly necessary in `DomPrices.ResidualPrices`.

3. **Exact composite-vector (`z = x + μ` / `z = x + C d`) KKT identities:**
   At any 2-free FDN KKT pair (`E x = A μ`, `∑ μ = xᵀ E x = G`), the composite vector
   `z = x + μ` satisfies `zᵀ E z = G² + G - ‖μ‖²` (independent of `M = ∑ x` and slack
   `s = Aᵀ x - 1`), `(A z)_i = M - 1 - x_i - s_i`, and `M² - 2 M = G + 2 xᵀ s + ‖x‖²`.
   The exact `DEFICIT-FDN` analogue `z = x + C d` (`E x = C A d`, `d_i (Aᵀ x)_i = d_i (1 - d_i)`)
   satisfies `zᵀ E z = V² + V - C (C + 1) ‖d‖²` where `V = C ∑ d`.
   Pairing with `PathPrune.weighted_cubic` isolates the exact tight-support remainder.

4. **All-`q` mean-zero operator identity for the `DEFICIT-FDN(q)` Hessian:**
   On every 2-free digraph, every `U ⊆ V`, every `q : ℝ`, and every `y ∈ 1⊥`:
   `yᵀ (E + q(q - 2) A_{:, U} A_{:, U}ᵀ) y = (q - 1)² ‖A_{:, U}ᵀ y‖² + ‖A_{:, Uᶜ}ᵀ y‖² - ‖(I + Aᵀ) y‖²`.
   Whenever the Hessian is PSD on `1⊥`, this yields the scale-invariant operator bound
   `‖(I + Aᵀ) y‖² ≤ (q - 1)² ‖A_{:, U}ᵀ y‖² + ‖A_{:, Uᶜ}ᵀ y‖² ≤ (q - 1)² ‖Aᵀ y‖²`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {D : V → V → Prop} [DecidableRel D]

/-! ### Part 1: Universal Rank and Kernel Lock on `DomPrices.Rigid` -/

/-- Exact kernel quadratic identity on every 2-free digraph:
if `(Aᵀ z)_u = 0` for all `u ∈ U`, then
`zᵀ E z = (∑ z)² - ∑ z² - 2 ∑_{w ∉ U} z_w (Aᵀ z)_w`. -/
theorem nonEdgeQuad_eq_of_inLoad_zero (hf2 : IsQFree D 2) (U : Finset V) (z : V → ℝ)
    (hker : ∀ u ∈ U, inLoad D z u = 0) :
    nonEdgeQuad D z =
      (∑ i : V, z i) ^ 2 - (∑ i : V, (z i) ^ 2) -
        2 * ∑ w ∈ Uᶜ, z w * inLoad D z w := by
  have hpart := oriented_quad_partition hf2 z
  rw [← sum_mul_inLoad_eq_outLoad D z z] at hpart
  have hsplit :
      (∑ i : V, z i * inLoad D z i) =
        (∑ u ∈ U, z u * inLoad D z u) + ∑ w ∈ Uᶜ, z w * inLoad D z w :=
    (sum_add_sum_compl U (fun i => z i * inLoad D z i)).symm
  have hUzero : (∑ u ∈ U, z u * inLoad D z u) = 0 :=
    sum_eq_zero fun u hu => by rw [hker u hu, mul_zero]
  rw [hUzero, zero_add] at hsplit
  linarith

/-- On a 2-free `DomPrices.Rigid` digraph, every vector in `ker(A_{:, J}ᵀ)` with mean zero
and zero coordinates on forced-slack vertices vanishes identically. -/
theorem rigid_ker_zero_on_forced_meanZero (hf2 : IsQFree D 2) (hrig : DomPrices.Rigid D)
    {z : V → ℝ}
    (hker : ∀ j, ¬ DomPrices.ForcedSlack D univ univ j → inLoad D z j = 0)
    (hmean : ∑ i : V, z i = 0)
    (hslack : ∀ w, DomPrices.ForcedSlack D univ univ w → z w = 0) :
    ∀ i : V, z i = 0 := by
  classical
  let J : Finset V := univ.filter fun j => ¬ DomPrices.ForcedSlack D univ univ j
  have hJ : ∀ u ∈ J, inLoad D z u = 0 := fun u hu => hker u (mem_filter.mp hu).2
  have hquad := nonEdgeQuad_eq_of_inLoad_zero hf2 J z hJ
  have hcompl : (∑ w ∈ Jᶜ, z w * inLoad D z w) = 0 := by
    refine sum_eq_zero fun w hw => ?_
    have hnot : w ∉ J := mem_compl.mp hw
    have hfs : DomPrices.ForcedSlack D univ univ w := by
      by_contra h
      exact hnot (mem_filter.mpr ⟨mem_univ w, h⟩)
    rw [hslack w hfs, zero_mul]
  rw [hmean, zero_pow (by norm_num), hcompl, mul_zero, sub_zero, zero_sub] at hquad
  intro i
  by_contra hne
  have hpos := hrig z ⟨i, hne⟩ hker
  have hsq : 0 ≤ ∑ j : V, (z j) ^ 2 := sum_nonneg fun j _ => sq_nonneg (z j)
  linarith

/-- When every head is inclusion-minimal (`J = V`), `DomPrices.Rigid` forces
`ker(Aᵀ) ∩ 1⊥ = {0}`. -/
theorem rigid_allMin_ker_meanZero_eq_zero (hf2 : IsQFree D 2) (hrig : DomPrices.Rigid D)
    (hall : ∀ j, ¬ DomPrices.ForcedSlack D univ univ j) {z : V → ℝ}
    (hker : ∀ j, inLoad D z j = 0) (hmean : ∑ i : V, z i = 0) :
    ∀ i : V, z i = 0 :=
  rigid_ker_zero_on_forced_meanZero hf2 hrig (fun j _ => hker j) hmean
    (fun w hw => (hall w hw).elim)

/-- When `J = V` and `DomPrices.Rigid D` holds, `ker(Aᵀ)` has dimension at most `1`:
any two vectors `z₁, z₂ ∈ ker(Aᵀ)` satisfy `(∑ z₂) • z₁ = (∑ z₁) • z₂`. -/
theorem rigid_allMin_ker_dim_le_one (hf2 : IsQFree D 2) (hrig : DomPrices.Rigid D)
    (hall : ∀ j, ¬ DomPrices.ForcedSlack D univ univ j) {z₁ z₂ : V → ℝ}
    (hk₁ : ∀ j, inLoad D z₁ j = 0) (hk₂ : ∀ j, inLoad D z₂ j = 0) :
    ∀ i : V, (∑ j : V, z₂ j) * z₁ i = (∑ j : V, z₁ j) * z₂ i := by
  let s₁ := ∑ j : V, z₁ j
  let s₂ := ∑ j : V, z₂ j
  let d : V → ℝ := fun i => s₂ * z₁ i - s₁ * z₂ i
  have hker : ∀ j, inLoad D d j = 0 := by
    intro j
    change ∑ u ∈ inN D j, (s₂ * z₁ u - s₁ * z₂ u) = 0
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    change s₂ * inLoad D z₁ j - s₁ * inLoad D z₂ j = 0
    rw [hk₁ j, hk₂ j]; ring
  have hmean : ∑ i : V, d i = 0 := by
    change ∑ i : V, (s₂ * z₁ i - s₁ * z₂ i) = 0
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    change s₂ * s₁ - s₁ * s₂ = 0
    ring
  intro i
  have h0 := rigid_allMin_ker_meanZero_eq_zero hf2 hrig hall hker hmean i
  dsimp only [d] at h0
  linarith

/-- On a 2-free `DomPrices.Rigid` digraph, every nonzero `z ∈ ker(Aᵀ)` satisfies
`‖z‖² < (∑ z)²`. -/
theorem rigid_ker_sq_lt_sum_sq (hf2 : IsQFree D 2) (hrig : DomPrices.Rigid D)
    {z : V → ℝ} (hne : ∃ i, z i ≠ 0) (hker : ∀ j, inLoad D z j = 0) :
    (∑ i : V, (z i) ^ 2) < (∑ i : V, z i) ^ 2 := by
  have hquad := nonEdgeQuad_eq_of_inLoad_zero hf2 univ z (fun u _ => hker u)
  rw [compl_univ, sum_empty, mul_zero, sub_zero] at hquad
  have hpos := hrig z hne (fun j _ => hker j)
  linarith

/-! ### Part 1b: Maximal `q`-Free Order Reversal, No Ties in `J`, and `supp(v) ⊆ J` -/

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma hasWalk_trans {m n : ℕ} {u v w : V}
    (h1 : hasWalk D m u v) (h2 : hasWalk D n v w) : hasWalk D (m + n) u w := by
  induction m generalizing u with
  | zero =>
    rw [zero_add]
    exact h1 ▸ h2
  | succ m ih =>
    obtain ⟨x, hux, hxv⟩ := h1
    rw [Nat.succ_add]
    exact ⟨x, hux, ih hxv⟩

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma hasWalk_snoc {m : ℕ} {u v : V} :
    hasWalk D (m + 1) u v ↔ ∃ z, hasWalk D m u z ∧ D z v := by
  induction m generalizing u with
  | zero =>
    constructor
    · rintro ⟨w, huw, hwu⟩
      exact ⟨u, rfl, hwu ▸ huw⟩
    · rintro ⟨z, rfl, hzv⟩
      exact ⟨v, hzv, rfl⟩
  | succ m ih =>
    constructor
    · rintro ⟨x, hux, hxv⟩
      obtain ⟨z, hxz, hzv⟩ := ih.mp hxv
      exact ⟨z, ⟨x, hux, hxz⟩, hzv⟩
    · rintro ⟨z, ⟨x, hux, hxz⟩, hzv⟩
      exact ⟨x, hux, ih.mpr ⟨z, hxz, hzv⟩⟩

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma hasWalk_addEdge_cases {a b : V} {k : ℕ} {u v : V}
    (hw : hasWalk (fun x y => D x y ∨ (x = a ∧ y = b)) k u v) :
    hasWalk D k u v ∨
      ∃ r₁ r₂, r₁ + r₂ + 1 ≤ k ∧ hasWalk D r₁ u a ∧ hasWalk D r₂ b v := by
  induction k generalizing u with
  | zero => exact Or.inl hw
  | succ k ih =>
    obtain ⟨w, huw, hwv⟩ := hw
    rcases huw with hD | ⟨rfl, rfl⟩
    · rcases ih hwv with hrest | ⟨r₁, r₂, hle, h1, h2⟩
      · exact Or.inl ⟨w, hD, hrest⟩
      · exact Or.inr ⟨r₁ + 1, r₂, by omega, ⟨w, hD, h1⟩, h2⟩
    · rcases ih hwv with hrest | ⟨r₁, r₂, hle, _, h2⟩
      · exact Or.inr ⟨0, k, by omega, rfl, hrest⟩
      · exact Or.inr ⟨0, r₂, by omega, rfl, h2⟩

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma maxFree_missing_return {q : ℕ} (hf : IsQFree D q) (hmax : DomPrices.MaxFree q D)
    {a b : V} (hne : a ≠ b) (hmiss : ¬ D a b) :
    ∃ m, 1 ≤ m ∧ m ≤ q - 1 ∧ hasWalk D m b a := by
  let H : V → V → Prop := fun x y => D x y ∨ (x = a ∧ y = b)
  have hnot : ¬ IsQFree H q := fun hHq =>
    hmiss (hmax H (fun _ _ h => Or.inl h) hHq a b (Or.inr ⟨rfl, rfl⟩))
  unfold IsQFree at hnot
  push Not at hnot
  obtain ⟨k, hk1, hkq, u, hcyc⟩ := hnot
  rcases hasWalk_addEdge_cases hcyc with hD | ⟨r₁, r₂, hle, h1, h2⟩
  · exact (hf k hk1 hkq u hD).elim
  · refine ⟨r₂ + r₁, ?_, by omega, hasWalk_trans h2 h1⟩
    by_contra h0
    have hr1 : r₁ = 0 := by omega
    have hr2 : r₂ = 0 := by omega
    subst hr1; subst hr2
    exact hne (h1.symm.trans h2.symm)

omit [DecidableEq V] in
/-- Maximal `q`-free order reversal (`q ≥ 3`): if `k ≠ w` and `inN D k ⊆ inN D w`,
then `D k w` and `outN D w ⊆ outN D k`. -/
theorem maxFree_inN_subset_edge_and_outN {q : ℕ} (hq : 3 ≤ q)
    (hf : IsQFree D q) (hmax : DomPrices.MaxFree q D) {k w : V}
    (hne : k ≠ w) (hsub : inN D k ⊆ inN D w) :
    D k w ∧ outN D w ⊆ outN D k := by
  have hkw : D k w := by
    by_contra hmiss
    obtain ⟨m, hm1, hmq, hwk⟩ := maxFree_missing_return hf hmax hne hmiss
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨z, hwz, hzk⟩ := hasWalk_snoc.mp hwk
    have hzw : D z w := mem_inN.mp (hsub (mem_inN.mpr hzk))
    exact hf (r + 1) (by omega) (by omega) w (hasWalk_snoc.mpr ⟨z, hwz, hzw⟩)
  refine ⟨hkw, fun u hu => ?_⟩
  have hwu : D w u := mem_outN.mp hu
  have hku_ne : k ≠ u := by
    rintro rfl
    exact hf 2 (by omega) (by omega) k ⟨w, hkw, ⟨k, hwu, rfl⟩⟩
  refine mem_outN.mpr ?_
  by_contra hmiss
  obtain ⟨m, hm1, hmq, huk⟩ := maxFree_missing_return hf hmax hku_ne hmiss
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨z, huz, hzk⟩ := hasWalk_snoc.mp huk
  have hzw : D z w := mem_inN.mp (hsub (mem_inN.mpr hzk))
  exact hf (r + 2) (by omega) (by omega) w
    (hasWalk_snoc.mpr ⟨z, ⟨u, hwu, huz⟩, hzw⟩)

omit [DecidableEq V] in
/-- No ties in `J`: in any maximal `q`-free digraph (`q ≥ 3`), all incoming neighborhoods
are pairwise distinct. -/
theorem maxFree_inN_injective {q : ℕ} (hq : 3 ≤ q)
    (hf : IsQFree D q) (hmax : DomPrices.MaxFree q D) {k w : V}
    (heq : inN D k = inN D w) : k = w := by
  by_contra hne
  have hkw := (maxFree_inN_subset_edge_and_outN hq hf hmax hne heq.subset).1
  have hkk : D k k := mem_inN.mp (heq ▸ mem_inN.mpr hkw)
  exact hf 1 (by omega) (by omega) k ⟨k, hkk, rfl⟩

/-- On any maximal `q`-free `DomPrices.Rigid` digraph (`q ≥ 3`), `inN D k ⊂ inN D w`
forces strict reverse inclusion `outN D w ∩ J ⊂ outN D k ∩ J`. -/
theorem maxFree_rigid_outN_inter_J_strict {q : ℕ} (hq : 3 ≤ q)
    (hf : IsQFree D q) (hmax : DomPrices.MaxFree q D) (hrig : DomPrices.Rigid D)
    {k w : V} (hne : k ≠ w) (hsub : inN D k ⊆ inN D w) :
    ∃ j, ¬ DomPrices.ForcedSlack D univ univ j ∧ D k j ∧ ¬ D w j := by
  have ⟨hkw, hout⟩ := maxFree_inN_subset_edge_and_outN hq hf hmax hne hsub
  by_contra hnone
  push Not at hnone
  let z : V → ℝ := fun i => if i = k then 1 else if i = w then -1 else 0
  have hker : ∀ j, ¬ DomPrices.ForcedSlack D univ univ j → inLoad D z j = 0 := by
    intro j hj
    unfold inLoad inN
    rw [sum_filter]
    have hkd : D k j ↔ D w j :=
      ⟨fun h => hnone j hj h, fun h => mem_outN.mp (hout (mem_outN.mpr h))⟩
    have hsum : (∑ i : V, if D i j then z i else 0) =
        (if D k j then (1 : ℝ) else 0) + (if D w j then (-1 : ℝ) else 0) := by
      have hpoint : ∀ i : V, (if D i j then z i else 0) =
          (if i = k then (if D k j then (1 : ℝ) else 0) else 0) +
          (if i = w then (if D w j then (-1 : ℝ) else 0) else 0) := by
        intro i
        by_cases hik : i = k
        · subst hik; simp [z, hne]
        · by_cases hiw : i = w
          · subst hiw; simp [z, Ne.symm hne]
          · simp [z, hik, hiw]
      simp_rw [hpoint, sum_add_distrib]
      simp
    rw [hsum]
    by_cases hkj : D k j
    · simp [hkj, hkd.mp hkj]
    · have hwj : ¬ D w j := fun h => hkj (hkd.mpr h)
      simp [hkj, hwj]
  have hquad0 : nonEdgeQuad D z = 0 := by
    unfold nonEdgeQuad
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    split_ifs with hne_e
    · by_cases hik : i = k
      · subst hik
        by_cases hjw : j = w
        · subst hjw; exact (hne_e.2.1 hkw).elim
        · simp [z, hjw, hne_e.1.symm]
      · by_cases hiw : i = w
        · subst hiw
          by_cases hjk : j = k
          · subst hjk; exact (hne_e.2.2 hkw).elim
          · simp [z, hjk, hne_e.1.symm]
        · simp [z, hik, hiw]
    · rfl
  have hpos := hrig z ⟨k, by simp [z]⟩ hker
  linarith

/-- In any `DomPrices.Full D c` certificate, the head price `v` may be pushed onto
inclusion-minimal heads (`supp(v) ⊆ J`) without changing `y` or total mass `∑ v`. -/
theorem domPrices_full_exists_supp_J {c : ℝ} (hfull : DomPrices.Full D c) :
    ∃ y v, DomPrices.Cert D univ univ c y v ∧
      ∀ j, 0 < v j → ¬ DomPrices.ForcedSlack D univ univ j := by
  classical
  obtain ⟨y, v, cert⟩ := hfull
  have hmin : ∀ j : V, ∃ k, inN D k ⊆ inN D j ∧ ¬ DomPrices.ForcedSlack D univ univ k := by
    intro j
    let T := univ.filter fun k => inN D k ⊆ inN D j
    have hmem : ∀ k, k ∈ T ↔ inN D k ⊆ inN D j := fun k => by simp [T]
    obtain ⟨k, hk, hsmall⟩ := exists_min_image T (fun i => (inN D i).card)
      ⟨j, (hmem j).mpr Subset.rfl⟩
    refine ⟨k, (hmem k).mp hk, ?_⟩
    rintro ⟨l, hsub, i, _, hik, hil⟩
    rw [inter_univ] at hsub
    have hstrict : inN D l ⊂ inN D k :=
      ⟨hsub, fun h => hil (mem_inN.mp (h (mem_inN.mpr hik)))⟩
    exact (card_lt_card hstrict).not_ge
      (hsmall l ((hmem l).mpr (hsub.trans ((hmem k).mp hk))))
  choose φ hφsub hφmin using hmin
  let v' : V → ℝ := fun k => ∑ j ∈ univ.filter (fun j => φ j = k), v j
  have hv'_nn : ∀ k, 0 ≤ v' k := fun k => sum_nonneg fun j _ => cert.nn j
  have hv'_tot : ∑ k : V, v' k = ∑ j : V, v j := by
    unfold v'
    exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) v
  have hv'_pay : ∀ i : V, outLoad D v' i ≤ outLoad D v i := by
    intro i
    unfold outLoad outN v'
    simp_rw [sum_filter]
    have hswap : (∑ k : V, if D i k then ∑ j : V, if φ j = k then v j else 0 else 0) =
        ∑ j : V, if D i (φ j) then v j else 0 := by
      have h1 : ∀ k : V, (if D i k then ∑ j : V, if φ j = k then v j else 0 else 0) =
          ∑ j : V, if D i k ∧ φ j = k then v j else 0 := by
        intro k
        by_cases hik : D i k
        · simp [hik]
        · simp [hik]
      simp_rw [h1]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have h2 : (∑ k : V, if D i k ∧ φ j = k then v j else 0) =
          ∑ k : V, if k = φ j then (if D i (φ j) then v j else 0) else 0 := by
        refine sum_congr rfl fun k _ => ?_
        by_cases hkj : k = φ j
        · subst hkj; simp
        · have : φ j ≠ k := Ne.symm hkj
          simp [hkj, this]
      rw [h2]
      simp
    rw [hswap]
    refine sum_le_sum fun j _ => ?_
    by_cases h1 : D i (φ j)
    · have h2 : D i j := mem_inN.mp (hφsub j (mem_inN.mpr h1))
      simp [h1, h2]
    · by_cases h2 : D i j
      · simp [h1, h2, cert.nn j]
      · simp [h1, h2]
  refine ⟨y, v', ⟨cert.off, cert.cap, hv'_nn, cert.total.trans_eq hv'_tot.symm,
    fun i hi => (hv'_pay i).trans (cert.pay i hi)⟩, ?_⟩
  intro k hk
  by_contra hfs
  have hv0 : v' k = 0 := by
    unfold v'
    refine sum_eq_zero fun j hj => ?_
    have hfk : φ j = k := (mem_filter.mp hj).2
    exact (hφmin j (hfk ▸ hfs)).elim
  linarith

/-- Any FDN KKT pair `(x, μ)` that is tight on inclusion-minimal heads (`(Aᵀ x)_j ≤ 1`
for `j ∈ J`) with `∑ μ ≥ c` immediately yields a nonnegative `DomPrices.Full D c`
certificate `(y, v) = (x, μ)`. -/
theorem domPrices_full_of_fdn_tight_on_J {c : ℝ} {x μ : V → ℝ}
    (hμ : ∀ j, 0 ≤ μ j)
    (htightJ : ∀ j, ¬ DomPrices.ForcedSlack D univ univ j → inLoad D x j ≤ 1)
    (hpay : ∀ i, outLoad D μ i ≤ nonEdgeLoad D x i)
    (htot : c ≤ ∑ j : V, μ j) :
    DomPrices.Full D c :=
  ⟨x, μ, ⟨fun _ hi => (hi (mem_univ _)).elim, htightJ, hμ, htot, fun i _ => hpay i⟩⟩

/-! ### Part 2: Exact LP Dual Obstruction Bounds for `DomPrices.Full` -/

/-- Exact signed-LP dual obstruction: any `x, h ≥ 0` with `Aᵀ x ≥ 1`, `supp(h) ⊆ J`,
and `E x = A h` bounds every `DomPrices.Full D c` certificate by `c ≤ ∑ h`. -/
theorem domPrices_full_le_dual_eq {c : ℝ} {x h : V → ℝ}
    (hfull : DomPrices.Full D c)
    (hx : ∀ i, 0 ≤ x i) (hdom : ∀ j, 1 ≤ inLoad D x j)
    (hh : ∀ j, 0 ≤ h j) (hsupp : ∀ j, 0 < h j → ¬ DomPrices.ForcedSlack D univ univ j)
    (heq : ∀ i, nonEdgeLoad D x i = outLoad D h i) :
    c ≤ ∑ j : V, h j := by
  obtain ⟨y, v, cert⟩ := hfull
  calc
    c ≤ ∑ j : V, v j := cert.total
    _ ≤ ∑ j : V, v j * inLoad D x j := sum_le_sum fun j _ => by
      simpa using mul_le_mul_of_nonneg_left (hdom j) (cert.nn j)
    _ = ∑ i : V, x i * outLoad D v i := sum_mul_inLoad_eq_outLoad D x v
    _ ≤ ∑ i : V, x i * nonEdgeLoad D y i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cert.pay i (mem_univ i)) (hx i)
    _ = ∑ i : V, y i * nonEdgeLoad D x i := sum_mul_nonEdgeLoad_symm D y x
    _ = ∑ i : V, y i * outLoad D h i := sum_congr rfl fun i _ => by rw [heq i]
    _ = ∑ j : V, h j * inLoad D y j := (sum_mul_inLoad_eq_outLoad D y h).symm
    _ ≤ ∑ j : V, h j := sum_le_sum fun j _ => by
      rcases (hh j).eq_or_lt with hz | hp
      · simp [← hz]
      · simpa using mul_le_mul_of_nonneg_left (cert.cap j (hsupp j hp)) hp.le

/-- Exact nonnegative-LP dual obstruction: for any nonnegative certificate `y ≥ 0`,
even the relaxed inequality `E x ≤ A h` (`supp(h) ⊆ J`) yields `c ≤ ∑ h`. -/
theorem domPrices_nonneg_le_dual_ge {c : ℝ} {y v x h : V → ℝ}
    (cert : DomPrices.Cert D univ univ c y v) (hy : ∀ i, 0 ≤ y i)
    (hx : ∀ i, 0 ≤ x i) (hdom : ∀ j, 1 ≤ inLoad D x j)
    (hh : ∀ j, 0 ≤ h j) (hsupp : ∀ j, 0 < h j → ¬ DomPrices.ForcedSlack D univ univ j)
    (hle : ∀ i, nonEdgeLoad D x i ≤ outLoad D h i) :
    c ≤ ∑ j : V, h j := by
  calc
    c ≤ ∑ j : V, v j := cert.total
    _ ≤ ∑ j : V, v j * inLoad D x j := sum_le_sum fun j _ => by
      simpa using mul_le_mul_of_nonneg_left (hdom j) (cert.nn j)
    _ = ∑ i : V, x i * outLoad D v i := sum_mul_inLoad_eq_outLoad D x v
    _ ≤ ∑ i : V, x i * nonEdgeLoad D y i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cert.pay i (mem_univ i)) (hx i)
    _ = ∑ i : V, y i * nonEdgeLoad D x i := sum_mul_nonEdgeLoad_symm D y x
    _ ≤ ∑ i : V, y i * outLoad D h i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hy i)
    _ = ∑ j : V, h j * inLoad D y j := (sum_mul_inLoad_eq_outLoad D y h).symm
    _ ≤ ∑ j : V, h j := sum_le_sum fun j _ => by
      rcases (hh j).eq_or_lt with hz | hp
      · simp [← hz]
      · simpa using mul_le_mul_of_nonneg_left (cert.cap j (hsupp j hp)) hp.le

/-! ### Part 3: Exact Composite-Vector (`z = x + μ` & `z = x + C d`) KKT Identities -/

/-- Pointwise orientation partition `∑ x = x_i + (A x)_i + (Aᵀ x)_i + (E x)_i`
on every 2-free digraph. -/
lemma oriented_row_partition (hf2 : IsQFree D 2) (x : V → ℝ) (i : V) :
    (∑ j : V, x j) = x i + outLoad D x i + inLoad D x i + nonEdgeLoad D x i := by
  have hirr : ¬ D i i := fun h => hf2 1 (by omega) (by omega) i ⟨i, h, rfl⟩
  have hasym : ∀ j : V, D i j → ¬ D j i := fun j h1 h2 =>
    hf2 2 (by omega) (by omega) i ⟨j, h1, ⟨i, h2, rfl⟩⟩
  have hdiag : x i = ∑ j : V, if i = j then x j else 0 := by simp
  have hout : outLoad D x i = ∑ j : V, if D i j then x j else 0 := by
    unfold outLoad outN; rw [sum_filter]
  have hin : inLoad D x i = ∑ j : V, if D j i then x j else 0 := by
    unfold inLoad inN; rw [sum_filter]
  rw [hdiag, hout, hin]
  unfold nonEdgeLoad
  simp_rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp [hirr]
  · by_cases h1 : D i j
    · have h2 : ¬ D j i := hasym j h1
      simp [hij, h1, h2]
    · by_cases h2 : D j i
      · simp [hij, h1, h2]
      · simp [hij, h1, h2]

/-- Exact mass identity on any 2-free digraph:
`M² - 2 M = xᵀ E x + 2 ∑ x_i ((Aᵀ x)_i - 1) + ‖x‖²`. -/
theorem fdn_mass_identity (hf2 : IsQFree D 2) (x : V → ℝ) :
    (∑ i : V, x i) ^ 2 - 2 * (∑ i : V, x i) =
      nonEdgeQuad D x + 2 * (∑ i : V, x i * (inLoad D x i - 1)) + ∑ i : V, (x i) ^ 2 := by
  have hpart := oriented_quad_partition hf2 x
  rw [← sum_mul_inLoad_eq_outLoad D x x] at hpart
  have hdiff :
      (∑ i : V, x i * (inLoad D x i - 1)) = (∑ i : V, x i * inLoad D x i) - ∑ i : V, x i := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib]
  linarith

/-- Exact composite out-load identity: if `E x = A μ` and `z = x + μ`, then
`(A z)_i = (∑ x) - 1 - x_i - ((Aᵀ x)_i - 1)` for every vertex `i`. -/
theorem fdn_composite_outLoad (hf2 : IsQFree D 2) {x μ : V → ℝ}
    (heq : ∀ i, nonEdgeLoad D x i = outLoad D μ i) (i : V) :
    outLoad D (fun j => x j + μ j) i =
      (∑ j : V, x j) - 1 - x i - (inLoad D x i - 1) := by
  have hrow := oriented_row_partition hf2 x i
  have hadd : outLoad D (fun j => x j + μ j) i = outLoad D x i + outLoad D μ i := by
    unfold outLoad; exact sum_add_distrib
  rw [hadd, ← heq i]
  linarith

/-- Exact composite non-edge quadratic identity for `FRAC-DOM-NONEDGE`:
at any 2-free KKT pair with `E x = A μ` and `∑ μ = xᵀ E x = G`,
`(x + μ)ᵀ E (x + μ) = G² + G - ‖μ‖²` (independent of `M` and slack `s`). -/
theorem fdn_composite_nonEdgeQuad (hf2 : IsQFree D 2) {x μ : V → ℝ}
    (heq : ∀ i, nonEdgeLoad D x i = outLoad D μ i)
    (htot : ∑ i : V, μ i = nonEdgeQuad D x) :
    nonEdgeQuad D (fun i => x i + μ i) =
      (nonEdgeQuad D x) ^ 2 + nonEdgeQuad D x - ∑ i : V, (μ i) ^ 2 := by
  have hexp : nonEdgeQuad D (fun i => x i + μ i) =
      nonEdgeQuad D x + 2 * (∑ i : V, μ i * nonEdgeLoad D x i) + nonEdgeQuad D μ := by
    have hlin : ∀ i, nonEdgeLoad D (fun j => x j + μ j) i =
        nonEdgeLoad D x i + nonEdgeLoad D μ i := fun i => by
      unfold nonEdgeLoad
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [nonEdgeQuad_eq_sum_nonEdgeLoad]
    simp_rw [hlin]
    have h1 : (∑ i : V, (x i + μ i) * (nonEdgeLoad D x i + nonEdgeLoad D μ i)) =
        (∑ i : V, x i * nonEdgeLoad D x i) + (∑ i : V, x i * nonEdgeLoad D μ i) +
        (∑ i : V, μ i * nonEdgeLoad D x i) + (∑ i : V, μ i * nonEdgeLoad D μ i) := by
      simp_rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h1, ← nonEdgeQuad_eq_sum_nonEdgeLoad, ← nonEdgeQuad_eq_sum_nonEdgeLoad,
      sum_mul_nonEdgeLoad_symm D μ x]
    ring
  have hcross : (∑ i : V, μ i * nonEdgeLoad D x i) = ∑ i : V, μ i * outLoad D μ i :=
    sum_congr rfl fun i _ => by rw [heq i]
  have hpart := oriented_quad_partition hf2 μ
  rw [htot] at hpart
  linarith

/-- Exact composite non-edge quadratic identity for `DEFICIT-FDN`:
if `E x = C A d` and `xᵀ E x = V - C ‖d‖²` where `V = C ∑ d`, then for `z = x + C d`,
`zᵀ E z = V² + V - C (C + 1) ‖d‖²` (independent of `M` and slack `s`). -/
theorem deficitFDN_composite_nonEdgeQuad (hf2 : IsQFree D 2) {C : ℝ} {x d : V → ℝ}
    (heq : ∀ i, nonEdgeLoad D x i = C * outLoad D d i)
    (hquad : nonEdgeQuad D x = C * (∑ i : V, d i) - C * ∑ i : V, (d i) ^ 2) :
    nonEdgeQuad D (fun i => x i + C * d i) =
      (C * ∑ i : V, d i) ^ 2 + C * (∑ i : V, d i) - C * (C + 1) * ∑ i : V, (d i) ^ 2 := by
  let μ : V → ℝ := fun i => C * d i
  have heq' : ∀ i, nonEdgeLoad D x i = outLoad D μ i := by
    intro i
    rw [heq i]
    unfold outLoad μ
    rw [← mul_sum]
  have hexp : nonEdgeQuad D (fun i => x i + μ i) =
      nonEdgeQuad D x + 2 * (∑ i : V, μ i * nonEdgeLoad D x i) + nonEdgeQuad D μ := by
    have hlin : ∀ i, nonEdgeLoad D (fun j => x j + μ j) i =
        nonEdgeLoad D x i + nonEdgeLoad D μ i := fun i => by
      unfold nonEdgeLoad
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [nonEdgeQuad_eq_sum_nonEdgeLoad]
    simp_rw [hlin]
    have h1 : (∑ i : V, (x i + μ i) * (nonEdgeLoad D x i + nonEdgeLoad D μ i)) =
        (∑ i : V, x i * nonEdgeLoad D x i) + (∑ i : V, x i * nonEdgeLoad D μ i) +
        (∑ i : V, μ i * nonEdgeLoad D x i) + (∑ i : V, μ i * nonEdgeLoad D μ i) := by
      simp_rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h1, ← nonEdgeQuad_eq_sum_nonEdgeLoad, ← nonEdgeQuad_eq_sum_nonEdgeLoad,
      sum_mul_nonEdgeLoad_symm D μ x]
    ring
  have hcross : (∑ i : V, μ i * nonEdgeLoad D x i) = ∑ i : V, μ i * outLoad D μ i :=
    sum_congr rfl fun i _ => by rw [heq' i]
  have hpart := oriented_quad_partition hf2 μ
  have hsumμ : ∑ i : V, μ i = C * ∑ i : V, d i := by
    unfold μ; rw [← mul_sum]
  have hsqμ : ∑ i : V, (μ i) ^ 2 = C ^ 2 * ∑ i : V, (d i) ^ 2 := by
    unfold μ
    rw [mul_sum]
    refine sum_congr rfl fun i _ => by ring
  rw [hsumμ, hsqμ] at hpart
  change nonEdgeQuad D (fun i => x i + μ i) = _
  linarith

/-- Pairing `z = x + μ` with any weighted `CH(3)` small-row bound `outLoad D z i ≤ α (∑ z - z_i)`
(such as `PathPrune.weighted_cubic` at `α = 171351 / 500000` or conjectured `α = 1 / 3`) at a
tight-support (`Aᵀ x = 1`) 2-free KKT pair isolates the exact finite-order diagonal remainder
`(1 - α) x_i - α μ_i`. -/
theorem fdn_tight_weighted_gap (hf2 : IsQFree D 2) {x μ : V → ℝ} {α : ℝ}
    (htight : ∀ i, inLoad D x i = 1)
    (heq : ∀ i, nonEdgeLoad D x i = outLoad D μ i)
    (htot : ∑ i : V, μ i = nonEdgeQuad D x)
    (hsmall : ∃ i : V, outLoad D (fun j => x j + μ j) i ≤
      α * ((∑ j : V, (x j + μ j)) - (x i + μ i))) :
    ∃ i : V,
      (1 - α) * (∑ j : V, x j) - 1 - α * nonEdgeQuad D x ≤ (1 - α) * x i - α * μ i := by
  obtain ⟨i, hlow⟩ := hsmall
  have hout := fdn_composite_outLoad hf2 heq i
  rw [htight i, sub_self, sub_zero] at hout
  have hsumz : (∑ j : V, (x j + μ j)) = (∑ j : V, x j) + nonEdgeQuad D x := by
    rw [sum_add_distrib, htot]
  rw [hout, hsumz] at hlow
  exact ⟨i, by linarith⟩

/-! ### Part 4: All-`q` Mean-Zero Operator Identity for the `DEFICIT-FDN(q)` Hessian -/

/-- Exact all-`q` operator identity on `1⊥` for every 2-free digraph `D`, subset `U`,
scalar `q : ℝ`, and `y` with `∑ y = 0`:
`yᵀ E y + q(q - 2) ‖A_{:, U}ᵀ y‖² = (q - 1)² ‖A_{:, U}ᵀ y‖² + ‖A_{:, Uᶜ}ᵀ y‖² - ‖(I + Aᵀ) y‖²`. -/
theorem deficitHessian_meanZero_identity (hf2 : IsQFree D 2) (U : Finset V) (q : ℝ)
    {y : V → ℝ} (hmean : ∑ i : V, y i = 0) :
    nonEdgeQuad D y + q * (q - 2) * ∑ u ∈ U, (inLoad D y u) ^ 2 =
      (q - 1) ^ 2 * (∑ u ∈ U, (inLoad D y u) ^ 2) +
        (∑ w ∈ Uᶜ, (inLoad D y w) ^ 2) -
        ∑ i : V, (y i + inLoad D y i) ^ 2 := by
  have hpart := oriented_quad_partition hf2 y
  rw [hmean, zero_pow (by norm_num), ← sum_mul_inLoad_eq_outLoad D y y] at hpart
  have hexp :
      (∑ i : V, (y i + inLoad D y i) ^ 2) =
        (∑ i : V, (y i) ^ 2) + 2 * (∑ i : V, y i * inLoad D y i) +
          ∑ i : V, (inLoad D y i) ^ 2 := by
    rw [mul_sum]
    simp_rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hsplit :
      (∑ i : V, (inLoad D y i) ^ 2) =
        (∑ u ∈ U, (inLoad D y u) ^ 2) + ∑ w ∈ Uᶜ, (inLoad D y w) ^ 2 :=
    (sum_add_sum_compl U (fun i => (inLoad D y i) ^ 2)).symm
  linarith

/-- Scale-invariant operator norm bound on `1⊥`: whenever the `DEFICIT-FDN(q)` Hessian
`E + q(q - 2) A_{:, U} A_{:, U}ᵀ` is PSD on `1⊥` (for `q ≥ 2`),
`‖(I + Aᵀ) y‖² ≤ (q - 1)² ‖A_{:, U}ᵀ y‖² + ‖A_{:, Uᶜ}ᵀ y‖² ≤ (q - 1)² ‖Aᵀ y‖²`. -/
theorem deficitHessian_meanZero_norm_bound (hf2 : IsQFree D 2) (U : Finset V) {q : ℝ}
    (hq : 2 ≤ q) {y : V → ℝ} (hmean : ∑ i : V, y i = 0)
    (hpsd : 0 ≤ nonEdgeQuad D y + q * (q - 2) * ∑ u ∈ U, (inLoad D y u) ^ 2) :
    (∑ i : V, (y i + inLoad D y i) ^ 2) ≤ (q - 1) ^ 2 * ∑ i : V, (inLoad D y i) ^ 2 := by
  have hid := deficitHessian_meanZero_identity hf2 U q hmean
  have hsplit :
      (∑ i : V, (inLoad D y i) ^ 2) =
        (∑ u ∈ U, (inLoad D y u) ^ 2) + ∑ w ∈ Uᶜ, (inLoad D y w) ^ 2 :=
    (sum_add_sum_compl U (fun i => (inLoad D y i) ^ 2)).symm
  have hcomp_nn : 0 ≤ ∑ w ∈ Uᶜ, (inLoad D y w) ^ 2 :=
    sum_nonneg fun w _ => sq_nonneg _
  have hq1 : (1 : ℝ) ≤ (q - 1) ^ 2 := by nlinarith
  have hdom : (∑ w ∈ Uᶜ, (inLoad D y w) ^ 2) ≤ (q - 1) ^ 2 * ∑ w ∈ Uᶜ, (inLoad D y w) ^ 2 := by
    nlinarith
  rw [hsplit, mul_add]
  linarith

end
end LeanCH.DirectCapstone
