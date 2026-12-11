import LeanCH.BR.BRFiniteDual
import checkpoints.direct_capstone.DirectCH.Primitives
import checkpoints.direct_capstone.DirectCH.Obstructions
import checkpoints.direct_capstone.DirectCH.StructuredClasses

/-! # Direct Capstone §6: The Twin Functional `Ψ` (`mquadShift`) & Universal Tournament Closure

The shifted twin functional `Ψ` (`mquadShift`) for Conjecture E and `BCW(4)`,
orientation-reversal symmetry, exact modular substitution, balanced/transitive/
weak-order/no-transitive-triangle positivity classes, and 100% unconditional
universal tournament closure (`TournamentClosure`: `FARKAS-PAIR` → `FLOW-F` →
`R(T, w, t) ≥ 0` → `mquadShift ≥ 0` on all tournaments and 2-path-preserving
oriented completions). Completely independent of `PhiFunctional`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 14: Shifted Master Conjecture Q, Exact Modular Substitution, and `QBQ` / `normUsqShift` Unification

Two exact shift-invariant quadratic functionals with zero-loss modular substitution:
1. `mquadShift D w c = 2 wᵀ (N₂ - A) w + ∑_v (s_v - c)² - c²` (closes Behzad–Chartrand–Wall at `q = 4`):
   - exact additive identity under arbitrary modular substitution `D₀[x₀ ← H]` of oriented graphs,
   - universal 3-line shift lift whenever `wᵀ A w ≤ wᵀ N₂ w` (including all 3-cycle-covered tournaments),
   - universal tournament closure whenever the free arcs form a vertex-disjoint matching (including all
     single-free-arc tournaments of arbitrary order),
   - exact rational SOS closure of the unique `|F| = 3` prime 5-tournament (`N`-poset).
2. `normUsqShift q D w t = ∑_u (t - q (A w)_u)² - t² + (∑ w)² - ∑ w²` (cleanest quadratic descendant of
   `QBQ` / `W-SPEC-BQ` / `POS-NORM-USQ(q)`):
   - 3-line direct contradiction killing `LeastLiteralCHCounterexample q r n` for ALL `q ≥ 3, r ≥ 1`,
   - exact additive identity under arbitrary modular substitution `D₀[x₀ ← H]`,
   - unconditional closure on every directed `(q + 1)`-cycle `C_{q+1}` (all `q ≥ 1`, all signed `w`, all `t`),
   - exact `q = 3` unification identity linking `normUsqShift 3 D w W` directly to `2 wᵀ (N₂ - A) w`. -/

/-- Shifted Master Conjecture Q functional:
    `2 wᵀ (N₂ - A) w + ∑_v (s_v - c)² - c²`, where `s_v = (A w)_v - (Aᵀ w)_v`. -/
noncomputable def mquadShift {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (c : ℝ) : ℝ :=
  2 * (∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v) -
  2 * (∑ u : V, ∑ v ∈ outN D u, w u * w v) +
  (∑ v : V, ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x) - c) ^ 2) - c ^ 2

theorem mquadShift_zero {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    mquadShift D w 0 = mquad D w := by
  unfold mquadShift mquad
  simp

/-- Exact Behzad–Chartrand–Wall `q = 4` bridge from `mquadShift` at `c = 0`. -/
theorem regular4Free_false_of_mquadShift {r n : ℕ} (hn : 0 < n) (hnq : n ≤ 4 * r)
    (D : Fin n → Fin n → Prop) [DecidableRel D] (hfree : IsQFree D 4)
    (hreg : ∀ v : Fin n, (outN D v).card = r ∧ (inN D v).card = r)
    (hshift : 0 ≤ mquadShift D (fun _ => 1) 0) :
    False := by
  rw [mquadShift_zero] at hshift
  unfold mquad at hshift
  have hout : (∑ u : Fin n, ∑ _v ∈ outN D u, (1 : ℝ) * 1) = ((n * r : ℕ) : ℝ) := by
    simp [hreg, Nat.cast_mul]
  have hn2 : (∑ u : Fin n, ∑ _v ∈ exactSecondN D u, (1 : ℝ) * 1) =
      ∑ u : Fin n, ((exactSecondN D u).card : ℝ) := by
    simp
  have hsq : (∑ v : Fin n, ((∑ _y ∈ outN D v, (1 : ℝ)) - ∑ _x ∈ inN D v, (1 : ℝ)) ^ 2) =
      ∑ v : Fin n, (((outN D v).card : ℝ) - ((inN D v).card : ℝ)) ^ 2 := by
    simp
  rw [hout, hn2, hsq] at hshift
  exact regular4Free_false_of_Mquad hn hnq D hfree hreg (by linarith)


/-- Orientation-reversal symmetry of `mquadShift`: reversing `D` and negating `c` preserves `mquadShift`. -/
theorem mquadShift_revAdj {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (c : ℝ) :
    mquadShift (revAdj D) w (-c) = mquadShift D w c := by
  unfold mquadShift
  have hn2 : (∑ u : V, ∑ v ∈ exactSecondN (revAdj D) u, w u * w v) =
      ∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v := by
    classical
    have h1 : ∀ u : V, (∑ v ∈ exactSecondN (revAdj D) u, w u * w v) =
        ∑ v : V, if v ∈ exactSecondN (revAdj D) u then w u * w v else 0 := fun u => by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
    have h2 : ∀ u : V, (∑ v ∈ exactSecondN D u, w u * w v) =
        ∑ v : V, if v ∈ exactSecondN D u then w u * w v else 0 := fun u => by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
    simp_rw [h1, h2, exactSecondN_revAdj_iff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      split_ifs <;> ring
  have hA : (∑ u : V, ∑ v ∈ outN (revAdj D) u, w u * w v) =
      ∑ u : V, ∑ v ∈ outN D u, w u * w v := by
    have h1 : ∀ u : V, (∑ v ∈ outN (revAdj D) u, w u * w v) =
        ∑ v : V, if D v u then w u * w v else 0 := fun u => sum_outN_eq (revAdj D) u _
    have h2 : ∀ u : V, (∑ v ∈ outN D u, w u * w v) =
        ∑ v : V, if D u v then w u * w v else 0 := fun u => sum_outN_eq D u _
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      split_ifs <;> ring
  have hsq : (∑ v : V, ((∑ y ∈ outN (revAdj D) v, w y) - (∑ x ∈ inN (revAdj D) v, w x) - (-c)) ^ 2) =
      ∑ v : V, ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x) - c) ^ 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have ho : outN (revAdj D) v = inN D v := by ext u; simp [mem_outN, mem_inN, revAdj]
    have hi : inN (revAdj D) v = outN D v := by ext u; simp [mem_outN, mem_inN, revAdj]
    rw [ho, hi]
    ring
  rw [hn2, hA, hsq]
  ring


/-- **Exact Modular Substitution Identity for `mquadShift` (All Oriented Graphs):**
    For any oriented base `D₀` (`IsQFree D₀ 2`), any vertex `x₀`, and any nonempty `H`,
    `mquadShift (D₀[x₀ ← H]) w c = mquadShift D₀ w₀ c + mquadShift H (w ∘ inr) (c - s₀(x₀))`. -/
theorem mquadShift_subst_eq {V₀ U : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype U] [DecidableEq U] [Nonempty U]
    (D₀ : V₀ → V₀ → Prop) [DecidableRel D₀] (hf₀ : IsQFree D₀ 2)
    (x₀ : V₀) (H : U → U → Prop) [DecidableRel H]
    (w : ({u : V₀ // u ≠ x₀} ⊕ U) → ℝ) (c : ℝ) :
    mquadShift (substAdj D₀ x₀ H) w c =
      mquadShift D₀ (substWeight x₀ w) c +
      mquadShift H (fun a => w (Sum.inr a))
        (c - ((∑ y ∈ outN D₀ x₀, substWeight x₀ w y) - ∑ x ∈ inN D₀ x₀, substWeight x₀ w x)) := by
  classical
  let D := substAdj D₀ x₀ H
  let w₀ := substWeight x₀ w
  let wH : U → ℝ := fun a => w (Sum.inr a)
  let WH : ℝ := ∑ a : U, wH a
  have hw₀_x : w₀ x₀ = WH := by simp [w₀, substWeight, WH, wH]
  have hw₀_ne : ∀ u : {u : V₀ // u ≠ x₀}, w₀ u.1 = w (Sum.inl u) := fun u => by
    simp [w₀, substWeight, u.2]
  have hirr₀ : ∀ v : V₀, ¬ D₀ v v := fun v hv => hf₀ 1 (by decide) (by decide) v ⟨v, hv, rfl⟩
  have hasym₀ : ∀ u v : V₀, D₀ u v → ¬ D₀ v u := fun u v huv hvu =>
    hf₀ 2 (by decide) (by decide) u ⟨v, huv, u, hvu, rfl⟩
  have hU_nonempty : ∃ a : U, True := ⟨Classical.arbitrary U, trivial⟩
  -- 1. Out-degrees and in-degrees in `D`
  have hout_inl : ∀ u : {u : V₀ // u ≠ x₀},
      (∑ y ∈ outN D (Sum.inl u), w y) = ∑ y ∈ outN D₀ u.1, w₀ y := by
    intro u
    rw [sum_outN_eq D, sum_outN_eq D₀, Fintype.sum_sum_type,
      ← sum_ne_add_at x₀ (fun v => if D₀ u.1 v then w₀ v else 0)]
    dsimp only [D, substAdj]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
    · by_cases hux : D₀ u.1 x₀
      · simp [hux, hw₀_x, WH, wH]
      · simp [hux]
  have hin_inl : ∀ u : {u : V₀ // u ≠ x₀},
      (∑ x ∈ inN D (Sum.inl u), w x) = ∑ x ∈ inN D₀ u.1, w₀ x := by
    intro u
    rw [sum_inN_eq D, sum_inN_eq D₀, Fintype.sum_sum_type,
      ← sum_ne_add_at x₀ (fun v => if D₀ v u.1 then w₀ v else 0)]
    dsimp only [D, substAdj]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
    · by_cases hxu : D₀ x₀ u.1
      · simp [hxu, hw₀_x, WH, wH]
      · simp [hxu]
  have hout_inr : ∀ a : U,
      (∑ y ∈ outN D (Sum.inr a), w y) =
        (∑ y ∈ outN D₀ x₀, w₀ y) + ∑ b ∈ outN H a, wH b := by
    intro a
    rw [sum_outN_eq D, sum_outN_eq D₀, sum_outN_eq H, Fintype.sum_sum_type]
    dsimp only [D, substAdj]
    congr 1
    rw [← sum_ne_add_at x₀ (fun v => if D₀ x₀ v then w₀ v else 0)]
    simp only [hirr₀ x₀, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
  have hin_inr : ∀ a : U,
      (∑ x ∈ inN D (Sum.inr a), w x) =
        (∑ x ∈ inN D₀ x₀, w₀ x) + ∑ b ∈ inN H a, wH b := by
    intro a
    rw [sum_inN_eq D, sum_inN_eq D₀, sum_inN_eq H, Fintype.sum_sum_type]
    dsimp only [D, substAdj]
    congr 1
    rw [← sum_ne_add_at x₀ (fun v => if D₀ v x₀ then w₀ v else 0)]
    simp only [hirr₀ x₀, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
  -- 2. Arc-sum decomposition: `wᵀ A_D w = w₀ᵀ A_{D₀} w₀ + wHᵀ A_H wH`
  have hA_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, ∑ v ∈ outN D u, w u * w v) =
      (∑ u : V₀, ∑ v ∈ outN D₀ u, w₀ u * w₀ v) + ∑ a : U, ∑ b ∈ outN H a, wH a * wH b := by
    have hpullD : ∀ u, (∑ v ∈ outN D u, w u * w v) = w u * ∑ v ∈ outN D u, w v :=
      fun u => (Finset.mul_sum _ _ _).symm
    have hpull0 : ∀ u, (∑ v ∈ outN D₀ u, w₀ u * w₀ v) = w₀ u * ∑ v ∈ outN D₀ u, w₀ v :=
      fun u => (Finset.mul_sum _ _ _).symm
    have hpullH : ∀ a, (∑ b ∈ outN H a, wH a * wH b) = wH a * ∑ b ∈ outN H a, wH b :=
      fun a => (Finset.mul_sum _ _ _).symm
    simp_rw [hpullD, hpull0, hpullH]
    rw [Fintype.sum_sum_type]
    simp_rw [hout_inl, hout_inr]
    rw [← sum_ne_add_at x₀ (fun u => w₀ u * ∑ v ∈ outN D₀ u, w₀ v)]
    have h1 : (∑ u : {u : V₀ // u ≠ x₀}, w (Sum.inl u) * ∑ v ∈ outN D₀ u.1, w₀ v) =
        ∑ u : {u : V₀ // u ≠ x₀}, w₀ u.1 * ∑ v ∈ outN D₀ u.1, w₀ v :=
      Finset.sum_congr rfl fun u _ => by rw [hw₀_ne u]
    have h2 : (∑ a : U, w (Sum.inr a) * ((∑ v ∈ outN D₀ x₀, w₀ v) + ∑ b ∈ outN H a, wH b)) =
        w₀ x₀ * (∑ v ∈ outN D₀ x₀, w₀ v) + ∑ a : U, wH a * ∑ b ∈ outN H a, wH b := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hw₀_x]
    rw [h1, h2]
    ring
  -- 3. Exact second-neighborhood characterization in `D`
  have hN2_inl_inl : ∀ u v : {u : V₀ // u ≠ x₀},
      Sum.inl v ∈ exactSecondN D (Sum.inl u) ↔ v.1 ∈ exactSecondN D₀ u.1 := by
    intro u v
    rw [mem_exactSecondN, mem_exactSecondN]
    constructor
    · rintro ⟨hne, hnot, m, hum, hmv⟩
      refine ⟨fun h => hne (by congr 1; exact Subtype.ext h), hnot, ?_⟩
      cases m with
      | inl z => exact ⟨z.1, hum, hmv⟩
      | inr _ => exact ⟨x₀, hum, hmv⟩
    · rintro ⟨hne, hnot, z, huz, hzv⟩
      refine ⟨fun h => hne (by injection h with h'; exact congrArg Subtype.val h'), hnot, ?_⟩
      by_cases hz : z = x₀
      · subst hz
        obtain ⟨a, _⟩ := hU_nonempty
        exact ⟨Sum.inr a, huz, hzv⟩
      · exact ⟨Sum.inl ⟨z, hz⟩, huz, hzv⟩
  have hN2_inl_inr : ∀ (u : {u : V₀ // u ≠ x₀}) (a : U),
      Sum.inr a ∈ exactSecondN D (Sum.inl u) ↔ x₀ ∈ exactSecondN D₀ u.1 := by
    intro u a
    rw [mem_exactSecondN, mem_exactSecondN]
    constructor
    · rintro ⟨_, hnot, m, hum, hma⟩
      refine ⟨u.2.symm, hnot, ?_⟩
      cases m with
      | inl z => exact ⟨z.1, hum, hma⟩
      | inr _ => exact absurd hum hnot
    · rintro ⟨_, hnot, z, huz, hzx⟩
      refine ⟨Sum.inr_ne_inl, hnot, ?_⟩
      have hz : z ≠ x₀ := fun h => by rw [h] at hzx; exact hirr₀ x₀ hzx
      exact ⟨Sum.inl ⟨z, hz⟩, huz, hzx⟩
  have hN2_inr_inl : ∀ (a : U) (v : {u : V₀ // u ≠ x₀}),
      Sum.inl v ∈ exactSecondN D (Sum.inr a) ↔ v.1 ∈ exactSecondN D₀ x₀ := by
    intro a v
    rw [mem_exactSecondN, mem_exactSecondN]
    constructor
    · rintro ⟨_, hnot, m, ham, hmv⟩
      refine ⟨v.2, hnot, ?_⟩
      cases m with
      | inl z => exact ⟨z.1, ham, hmv⟩
      | inr _ => exact absurd hmv hnot
    · rintro ⟨_, hnot, z, hxz, hzv⟩
      refine ⟨Sum.inl_ne_inr, hnot, ?_⟩
      have hz : z ≠ x₀ := fun h => by rw [h] at hxz; exact hirr₀ x₀ hxz
      exact ⟨Sum.inl ⟨z, hz⟩, hxz, hzv⟩
  have hN2_inr_inr : ∀ a b : U,
      Sum.inr b ∈ exactSecondN D (Sum.inr a) ↔ b ∈ exactSecondN H a := by
    intro a b
    rw [mem_exactSecondN, mem_exactSecondN]
    constructor
    · rintro ⟨hne, hnot, m, ham, hmb⟩
      refine ⟨fun h => hne (by rw [h]), hnot, ?_⟩
      cases m with
      | inl z => exact absurd hmb (hasym₀ x₀ z.1 ham)
      | inr c => exact ⟨c, ham, hmb⟩
    · rintro ⟨hne, hnot, c, hac, hcb⟩
      exact ⟨fun h => hne (by injection h), hnot, Sum.inr c, hac, hcb⟩
  have hN2_self_x₀ : x₀ ∉ exactSecondN D₀ x₀ := fun h => (mem_exactSecondN.mp h).1 rfl
  -- 4. Second-neighborhood weighted sum decomposition
  have hN2_inl : ∀ u : {u : V₀ // u ≠ x₀},
      (∑ v ∈ exactSecondN D (Sum.inl u), w v) = ∑ v ∈ exactSecondN D₀ u.1, w₀ v := by
    intro u
    have hfilt1 : (∑ v ∈ exactSecondN D (Sum.inl u), w v) =
        ∑ v : {u : V₀ // u ≠ x₀} ⊕ U, if v ∈ exactSecondN D (Sum.inl u) then w v else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
    have hfilt2 : (∑ v ∈ exactSecondN D₀ u.1, w₀ v) =
        ∑ v : V₀, if v ∈ exactSecondN D₀ u.1 then w₀ v else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
    rw [hfilt1, hfilt2, Fintype.sum_sum_type, ← sum_ne_add_at x₀]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => by simp only [hN2_inl_inl, hw₀_ne v]
    · by_cases hx : x₀ ∈ exactSecondN D₀ u.1
      · simp [hN2_inl_inr, hx, hw₀_x, WH, wH]
      · simp [hN2_inl_inr, hx]
  have hN2_inr : ∀ a : U,
      (∑ v ∈ exactSecondN D (Sum.inr a), w v) =
        (∑ v ∈ exactSecondN D₀ x₀, w₀ v) + ∑ b ∈ exactSecondN H a, wH b := by
    intro a
    have hfilt1 : (∑ v ∈ exactSecondN D (Sum.inr a), w v) =
        ∑ v : {u : V₀ // u ≠ x₀} ⊕ U, if v ∈ exactSecondN D (Sum.inr a) then w v else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
    have hfilt2 : (∑ v ∈ exactSecondN D₀ x₀, w₀ v) =
        ∑ v : V₀, if v ∈ exactSecondN D₀ x₀ then w₀ v else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
    have hfilt3 : (∑ b ∈ exactSecondN H a, wH b) =
        ∑ b : U, if b ∈ exactSecondN H a then wH b else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext b; simp
    rw [hfilt1, hfilt2, hfilt3, Fintype.sum_sum_type]
    congr 1
    · rw [← sum_ne_add_at x₀]
      simp only [hN2_self_x₀, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun v _ => by simp only [hN2_inr_inl, hw₀_ne v]
    · refine Finset.sum_congr rfl fun b _ => by simp only [hN2_inr_inr, wH]
  have hN2_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, ∑ v ∈ exactSecondN D u, w u * w v) =
      (∑ u : V₀, ∑ v ∈ exactSecondN D₀ u, w₀ u * w₀ v) +
      ∑ a : U, ∑ b ∈ exactSecondN H a, wH a * wH b := by
    have hpullD : ∀ u, (∑ v ∈ exactSecondN D u, w u * w v) = w u * ∑ v ∈ exactSecondN D u, w v :=
      fun u => (Finset.mul_sum _ _ _).symm
    have hpull0 : ∀ u, (∑ v ∈ exactSecondN D₀ u, w₀ u * w₀ v) = w₀ u * ∑ v ∈ exactSecondN D₀ u, w₀ v :=
      fun u => (Finset.mul_sum _ _ _).symm
    have hpullH : ∀ a, (∑ b ∈ exactSecondN H a, wH a * wH b) = wH a * ∑ b ∈ exactSecondN H a, wH b :=
      fun a => (Finset.mul_sum _ _ _).symm
    simp_rw [hpullD, hpull0, hpullH]
    rw [Fintype.sum_sum_type]
    simp_rw [hN2_inl, hN2_inr]
    rw [← sum_ne_add_at x₀ (fun u => w₀ u * ∑ v ∈ exactSecondN D₀ u, w₀ v)]
    have h1 : (∑ u : {u : V₀ // u ≠ x₀}, w (Sum.inl u) * ∑ v ∈ exactSecondN D₀ u.1, w₀ v) =
        ∑ u : {u : V₀ // u ≠ x₀}, w₀ u.1 * ∑ v ∈ exactSecondN D₀ u.1, w₀ v :=
      Finset.sum_congr rfl fun u _ => by rw [hw₀_ne u]
    have h2 : (∑ a : U, w (Sum.inr a) *
          ((∑ v ∈ exactSecondN D₀ x₀, w₀ v) + ∑ b ∈ exactSecondN H a, wH b)) =
        w₀ x₀ * (∑ v ∈ exactSecondN D₀ x₀, w₀ v) + ∑ a : U, wH a * ∑ b ∈ exactSecondN H a, wH b := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hw₀_x]
    rw [h1, h2]
    ring
  -- 5. Shifted score-squared cancellation
  let s₀ : V₀ → ℝ := fun v => (∑ y ∈ outN D₀ v, w₀ y) - ∑ x ∈ inN D₀ v, w₀ x
  let sH : U → ℝ := fun a => (∑ y ∈ outN H a, wH y) - ∑ x ∈ inN H a, wH x
  have hsq_eq : (∑ v : {u : V₀ // u ≠ x₀} ⊕ U,
        ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x) - c) ^ 2) - c ^ 2 =
      ((∑ v : V₀, (s₀ v - c) ^ 2) - c ^ 2) +
      ((∑ a : U, (sH a - (c - s₀ x₀)) ^ 2) - (c - s₀ x₀) ^ 2) := by
    rw [Fintype.sum_sum_type]
    have h1 : (∑ u : {u : V₀ // u ≠ x₀},
          ((∑ y ∈ outN D (Sum.inl u), w y) - (∑ x ∈ inN D (Sum.inl u), w x) - c) ^ 2) =
        ∑ u : {u : V₀ // u ≠ x₀}, (s₀ u.1 - c) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [hout_inl u, hin_inl u]
    have h2 : (∑ a : U,
          ((∑ y ∈ outN D (Sum.inr a), w y) - (∑ x ∈ inN D (Sum.inr a), w x) - c) ^ 2) =
        ∑ a : U, (sH a - (c - s₀ x₀)) ^ 2 :=
      Finset.sum_congr rfl fun a _ => by
        rw [hout_inr a, hin_inr a]
        dsimp only [sH, s₀]; ring
    rw [h1, h2, ← sum_ne_add_at x₀ (fun v => (s₀ v - c) ^ 2)]
    ring
  unfold mquadShift
  change 2 * (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, ∑ v ∈ exactSecondN D u, w u * w v) -
      2 * (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, ∑ v ∈ outN D u, w u * w v) +
      (∑ v : {u : V₀ // u ≠ x₀} ⊕ U, ((∑ y ∈ outN D v, w y) - (∑ x ∈ inN D v, w x) - c) ^ 2) - c ^ 2 =
    (2 * (∑ u : V₀, ∑ v ∈ exactSecondN D₀ u, w₀ u * w₀ v) -
      2 * (∑ u : V₀, ∑ v ∈ outN D₀ u, w₀ u * w₀ v) +
      (∑ v : V₀, (s₀ v - c) ^ 2) - c ^ 2) +
    (2 * (∑ a : U, ∑ b ∈ exactSecondN H a, wH a * wH b) -
      2 * (∑ a : U, ∑ b ∈ outN H a, wH a * wH b) +
      (∑ a : U, (sH a - (c - s₀ x₀)) ^ 2) - (c - s₀ x₀) ^ 2)
  linarith [hN2_eq, hA_eq, hsq_eq]

/-- Modular substitution preserves `0 ≤ mquadShift` with zero loss. -/
theorem mquadShift_subst_nonneg {V₀ U : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype U] [DecidableEq U] [Nonempty U]
    (D₀ : V₀ → V₀ → Prop) [DecidableRel D₀] (hf₀ : IsQFree D₀ 2)
    (x₀ : V₀) (H : U → U → Prop) [DecidableRel H]
    (hD₀ : ∀ w₀ : V₀ → ℝ, (∀ v, 0 ≤ w₀ v) → ∀ c, 0 ≤ mquadShift D₀ w₀ c)
    (hH : ∀ wH : U → ℝ, (∀ a, 0 ≤ wH a) → ∀ c, 0 ≤ mquadShift H wH c)
    (w : ({u : V₀ // u ≠ x₀} ⊕ U) → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ) :
    0 ≤ mquadShift (substAdj D₀ x₀ H) w c := by
  rw [mquadShift_subst_eq D₀ hf₀ x₀ H w c]
  have hw₀ : ∀ v : V₀, 0 ≤ substWeight x₀ w v := fun v => by
    unfold substWeight
    split_ifs
    · exact Finset.sum_nonneg fun a _ => hw (Sum.inr a)
    · exact hw _
  exact add_nonneg (hD₀ _ hw₀ c) (hH _ (fun a => hw (Sum.inr a)) _)

/-- Base case: on the 2-vertex single arc `0 → 1`, `mquadShift = (w 0 - w 1 + c)² ≥ 0`
    for ALL signed `w : Fin 2 → ℝ` and ALL `c : ℝ`. -/
theorem mquadShift_arc2 (w : Fin 2 → ℝ) (c : ℝ) :
    0 ≤ mquadShift (fun i j : Fin 2 => i < j) w c := by
  classical
  have heq : mquadShift (fun i j : Fin 2 => i < j) w c = (w 0 - w 1 + c) ^ 2 := by
    unfold mquadShift
    have hn2 : ∀ i : Fin 2, exactSecondN (fun a b : Fin 2 => a < b) i = ∅ := by
      intro i; ext j
      simp only [mem_exactSecondN, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, k, hik, hkj⟩
      omega
    have ho0 : outN (fun a b : Fin 2 => a < b) 0 = {1} := by decide
    have ho1 : outN (fun a b : Fin 2 => a < b) 1 = ∅ := by decide
    have hi0 : inN (fun a b : Fin 2 => a < b) 0 = ∅ := by decide
    have hi1 : inN (fun a b : Fin 2 => a < b) 1 = {0} := by decide
    simp [Fin.sum_univ_two, hn2, ho0, ho1, hi0, hi1]
    ring
  rw [heq]
  exact sq_nonneg _

/-- Base case: on any edgeless digraph on a nonempty vertex set, `mquadShift ≥ 0`. -/
theorem mquadShift_empty {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (w : V → ℝ) (c : ℝ) :
    0 ≤ mquadShift (fun _ _ : V => False) w c := by
  classical
  unfold mquadShift
  have hn2 : ∀ u : V, exactSecondN (fun _ _ : V => False) u = ∅ := fun u => by
    ext v; simp [mem_exactSecondN]
  have ho : ∀ u : V, outN (fun _ _ : V => False) u = ∅ := fun u => by
    ext v; simp [outN]
  have hi : ∀ u : V, inN (fun _ _ : V => False) u = ∅ := fun u => by
    ext v; simp [inN]
  simp only [hn2, ho, hi, Finset.sum_empty, Finset.sum_const_zero, mul_zero, sub_zero, zero_add,
    zero_sub, neg_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := V)
  nlinarith [sq_nonneg c]


/-- **Universal 3-Line Shift Lift:**
    Whenever `wᵀ A w ≤ wᵀ N₂ w` on a nonempty digraph with `w ≥ 0`, `mquadShift D w c ≥ 0`
    for EVERY real shift `c`. Proof: skew-symmetry `∑ w_v s_v = 0` gives some `j` with
    `s_j ≤ 0` (when `c ≥ 0`) or `s_j ≥ 0` (when `c ≤ 0`), so `(s_j - c)² ≥ c²` at that vertex alone. -/
theorem mquadShift_of_conjectureE_nonneg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ)
    (hE : (∑ u : V, ∑ v ∈ outN D u, w u * w v) ≤ ∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v) :
    0 ≤ mquadShift D w c := by
  let s : V → ℝ := fun v => (∑ y ∈ outN D v, w y) - ∑ x ∈ inN D v, w x
  have hskew : (∑ v : V, w v * s v) = 0 := sum_weight_mul_score_eq_zero D w
  have hex : ∃ j : V, c ^ 2 ≤ (s j - c) ^ 2 := by
    by_cases hc : 0 ≤ c
    · by_contra hno
      push Not at hno
      have hpos : ∀ v : V, 0 < s v := by
        intro v
        by_contra hv
        push Not at hv
        have : c ^ 2 ≤ (s v - c) ^ 2 := by nlinarith
        exact (hno v).not_ge this
      have hw0 : ∀ v : V, w v = 0 := by
        intro v
        by_contra hv
        have hwp : 0 < w v := lt_of_le_of_ne (hw v) (Ne.symm hv)
        have hlt : 0 < ∑ u : V, w u * s u := by
          refine (Finset.sum_lt_sum (s := Finset.univ)
            (f := fun _ => (0 : ℝ)) (g := fun u => w u * s u)
            (fun u _ => mul_nonneg (hw u) (hpos u).le)
            ⟨v, Finset.mem_univ v, mul_pos hwp (hpos v)⟩).trans_eq' (by simp)
        linarith
      let v0 : V := Classical.arbitrary V
      have hs0 : s v0 = 0 := by
        dsimp only [s]; simp [hw0]
      linarith [hpos v0]
    · push Not at hc
      by_contra hno
      push Not at hno
      have hneg : ∀ v : V, s v < 0 := by
        intro v
        by_contra hv
        push Not at hv
        have : c ^ 2 ≤ (s v - c) ^ 2 := by nlinarith
        exact (hno v).not_ge this
      have hw0 : ∀ v : V, w v = 0 := by
        intro v
        by_contra hv
        have hwp : 0 < w v := lt_of_le_of_ne (hw v) (Ne.symm hv)
        have hlt : (∑ u : V, w u * s u) < 0 := by
          refine (Finset.sum_lt_sum (s := Finset.univ)
            (f := fun u => w u * s u) (g := fun _ => (0 : ℝ))
            (fun u _ => mul_nonpos_of_nonneg_of_nonpos (hw u) (hneg u).le)
            ⟨v, Finset.mem_univ v, mul_neg_of_pos_of_neg hwp (hneg v)⟩).trans_eq (by simp)
        linarith
      let v0 : V := Classical.arbitrary V
      have hs0 : s v0 = 0 := by
        dsimp only [s]; simp [hw0]
      linarith [hneg v0]
  obtain ⟨j, hj⟩ := hex
  have hsum_sq : c ^ 2 ≤ ∑ v : V, (s v - c) ^ 2 :=
    le_trans hj (Finset.single_le_sum (fun v _ => sq_nonneg (s v - c)) (Finset.mem_univ j))
  unfold mquadShift
  change 0 ≤ 2 * (∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v) -
      2 * (∑ u : V, ∑ v ∈ outN D u, w u * w v) + (∑ v : V, (s v - c) ^ 2) - c ^ 2
  linarith

/-- Free arcs of a tournament `T`: arcs `u → v` not lying in any directed 3-cycle. -/
def freeArc {V : Type*} (T : V → V → Prop) (u v : V) : Prop :=
  T u v ∧ ¬ ∃ z : V, T v z ∧ T z u

/-- On any finite tournament `T`, `mquadShift T w c = ∑ (s_v - c)² - c² - 2 ∑_{freeArc T u v} w u * w v`. -/
private lemma tournament_mquadShift_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → V → Prop) [DecidableRel T]
    (hirr : ∀ v, ¬ T v v) (hasym : ∀ u v, T u v → ¬ T v u)
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u)
    (w : V → ℝ) (c : ℝ) :
    mquadShift T w c =
      (∑ v : V, ((∑ y ∈ outN T v, w y) - (∑ x ∈ inN T v, w x) - c) ^ 2) - c ^ 2 -
      2 * ∑ u : V, ∑ v : V,
        haveI := Classical.propDecidable (freeArc T u v)
        if freeArc T u v then w u * w v else 0 := by
  classical
  have hdiff : (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) -
      (∑ u : V, ∑ v ∈ outN T u, w u * w v) =
      - ∑ u : V, ∑ v : V, if freeArc T u v then w u * w v else 0 := by
    have h1 : (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) =
        ∑ v : V, ∑ u : V, if T v u ∧ ∃ z, T u z ∧ T z v then w v * w u else 0 := by
      have hf1 : ∀ u : V, (∑ v ∈ exactSecondN T u, w u * w v) =
          ∑ v : V, if v ∈ exactSecondN T u then w u * w v else 0 := fun u => by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
      simp_rw [hf1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      have hiff : v ∈ exactSecondN T u ↔ T v u ∧ ∃ z, T u z ∧ T z v := by
        rw [mem_exactSecondN]
        constructor
        · rintro ⟨hne, hnot, z, huz, hzv⟩
          refine ⟨?_, z, huz, hzv⟩
          rcases htot u v hne.symm with h | h
          · exact absurd h hnot
          · exact h
        · rintro ⟨hvu, z, huz, hzv⟩
          exact ⟨fun h => hirr u (h ▸ hvu), fun huv => hasym v u hvu huv, z, huz, hzv⟩
      by_cases h : v ∈ exactSecondN T u
      · simp only [h, hiff.mp h, and_self, ↓reduceIte]; ring
      · simp only [h, mt hiff.mpr h, ↓reduceIte]
    have h2 : (∑ u : V, ∑ v ∈ outN T u, w u * w v) =
        ∑ u : V, ∑ v : V, if T u v then w u * w v else 0 := by
      refine Finset.sum_congr rfl fun u _ => sum_outN_eq T u _
    rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : T u v
    · by_cases hcy : ∃ z, T v z ∧ T z u
      · simp [freeArc, huv, hcy]
      · simp [freeArc, huv, hcy]
    · simp [freeArc, huv]
  unfold mquadShift
  linarith

/-- On any finite tournament `T`, if `freeArc T u v` and `w ≥ 0`, then `s u - s v ≥ w u + w v`. -/
private lemma tournament_freeArc_score_diff {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → V → Prop) [DecidableRel T]
    (hirr : ∀ v, ¬ T v v) (hasym : ∀ u v, T u v → ¬ T v u)
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u)
    (w : V → ℝ) (hw : ∀ z, 0 ≤ w z) {u v : V} (hfree : freeArc T u v) :
    w u + w v ≤ ((∑ y ∈ outN T u, w y) - ∑ x ∈ inN T u, w x) -
      ((∑ y ∈ outN T v, w y) - ∑ x ∈ inN T v, w x) := by
  have huv : T u v := hfree.1
  have hne : u ≠ v := fun h => hirr u (h ▸ huv)
  have hvu : ¬ T v u := hasym u v huv
  have hsc : ∀ a : V, ((∑ y ∈ outN T a, w y) - ∑ x ∈ inN T a, w x) =
      ∑ z : V, ((if T a z then w z else 0) - (if T z a then w z else 0)) := fun a => by
    rw [sum_outN_eq, sum_inN_eq, Finset.sum_sub_distrib]
  rw [hsc u, hsc v, ← Finset.sum_sub_distrib]
  let g : V → ℝ := fun z =>
    ((if T u z then w z else 0) - (if T z u then w z else 0)) -
    ((if T v z then w z else 0) - (if T z v then w z else 0))
  change w u + w v ≤ ∑ z : V, g z
  have hgu : g u = w u := by simp [g, hirr u, huv, hvu]
  have hgv : g v = w v := by simp [g, hirr v, huv, hvu]
  have hgnn : ∀ z : V, 0 ≤ g z := by
    intro z
    by_cases hzu : z = u
    · subst hzu; rw [hgu]; exact hw z
    by_cases hzv : z = v
    · subst hzv; rw [hgv]; exact hw z
    have hnot_cyc : ¬ (T v z ∧ T z u) := fun hc => hfree.2 ⟨z, hc⟩
    rcases htot u z (Ne.symm hzu) with huz | hzu'
    · rcases htot v z (Ne.symm hzv) with hvz | hzv'
      · simp [g, huz, hasym u z huz, hvz, hasym v z hvz]
      · simp only [g, huz, hasym u z huz, hasym z v hzv', hzv', ↓reduceIte, sub_zero, zero_sub,
          sub_neg_eq_add]
        linarith [hw z]
    · rcases htot v z (Ne.symm hzv) with hvz | hzv'
      · exact absurd ⟨hvz, hzu'⟩ hnot_cyc
      · simp [g, hasym z u hzu', hzu', hasym z v hzv', hzv']
  have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hgnn z)
  rw [Finset.sum_pair hne, hgu, hgv] at hle
  exact hle

/-- **Unconditional `mquadShift ≥ 0` on Every 3-Cycle-Covered Tournament (`F(T) = ∅`):**
    Covers `C_3`, all regular tournaments, and any tournament where every arc lies in a 3-cycle. -/
theorem mquadShift_of_threeCycleCovered_tournament {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : V → V → Prop) [DecidableRel T]
    (hirr : ∀ v, ¬ T v v) (hasym : ∀ u v, T u v → ¬ T v u)
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u)
    (hcov : ∀ u v, T u v → ∃ z, T v z ∧ T z u)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ) :
    0 ≤ mquadShift T w c := by
  classical
  have hno : ∀ u v : V, ¬ freeArc T u v := fun u v h => h.2 (hcov u v h.1)
  have heq := tournament_mquadShift_eq T hirr hasym htot w c
  have hzero : (∑ u : V, ∑ v : V, if freeArc T u v then w u * w v else 0) = 0 := by
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by simp [hno u v]
  have hE : (∑ u : V, ∑ v ∈ outN T u, w u * w v) ≤ ∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v := by
    have h0 := tournament_mquadShift_eq T hirr hasym htot w 0
    rw [hzero] at h0
    unfold mquadShift at h0
    linarith
  exact mquadShift_of_conjectureE_nonneg T w hw c hE

/-- Helper: universal single-pair algebraic bound for Case 3 of the free-arc matching theorem. -/
private lemma pair_shift_factorization {su sv wu wv c : ℝ}
    (hwu : 0 < wu) (hwv : 0 < wv) (hdiff : wu + wv ≤ su - sv)
    (hsum_pos : 0 < su + sv) (hwsum : wu * su + wv * sv ≤ 0) :
    0 ≤ (su - c) ^ 2 + (sv - c) ^ 2 - c ^ 2 - 2 * (wu * wv) := by
  have hsu : 0 < su := by linarith
  have ht_pos : 0 < -sv := by nlinarith
  let t : ℝ := -sv
  have hsu_gt_t : t < su := by dsimp only [t]; linarith
  have hadd : wu + wv ≤ su + t := by dsimp only [t]; linarith
  have hbal : wu * su ≤ wv * t := by dsimp only [t]; linarith
  have hw_lt : wu < wv := by nlinarith
  have hfac : su * t * (wu + wv) ^ 2 - wu * wv * (su + t) ^ 2 =
      (wv * t - wu * su) * (wv * su - wu * t) := by ring
  have hprod_nonneg : 0 ≤ (wv * t - wu * su) * (wv * su - wu * t) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hst_ge : wu * wv ≤ su * t := by
    have h1 : wu * wv * (wu + wv) ^ 2 ≤ wu * wv * (su + t) ^ 2 := by
      have hsq : (wu + wv) ^ 2 ≤ (su + t) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hwu.le hwv.le)
    have h2 : wu * wv * (wu + wv) ^ 2 ≤ su * t * (wu + wv) ^ 2 := by linarith
    have hpos : 0 < (wu + wv) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have hid : (su - c) ^ 2 + (sv - c) ^ 2 - c ^ 2 - 2 * (wu * wv) =
      (su + sv - c) ^ 2 + 2 * (su * t - wu * wv) := by dsimp only [t]; ring
  rw [hid]
  linarith [sq_nonneg (su + sv - c)]

/-- Core `0 ≤ c` proof of `mquadShift_tournament_of_freeArc_matching`. -/
private lemma mquadShift_tournament_of_freeArc_matching_nonneg_c
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : V → V → Prop) [DecidableRel T]
    (hirr : ∀ v, ¬ T v v) (hasym : ∀ u v, T u v → ¬ T v u)
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u)
    (M : Finset (V × V))
    (hM_free : ∀ p ∈ M, freeArc T p.1 p.2)
    (hM_cov : ∀ u v, freeArc T u v → (u, v) ∈ M)
    (hM_disj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ mquadShift T w c := by
  classical
  let s : V → ℝ := fun v => (∑ y ∈ outN T v, w y) - ∑ x ∈ inN T v, w x
  have hdiff : ∀ p ∈ M, w p.1 + w p.2 ≤ s p.1 - s p.2 := fun p hp =>
    tournament_freeArc_score_diff T hirr hasym htot w hw (hM_free p hp)
  have hne_pair : ∀ p ∈ M, p.1 ≠ p.2 := fun p hp h => hirr p.1 (h ▸ (hM_free p hp).1)
  let U : Finset V := M.biUnion fun p => ({p.1, p.2} : Finset V)
  have hpw_disj : (M : Set (V × V)).PairwiseDisjoint (fun p => ({p.1, p.2} : Finset V)) := by
    intro p hp q hq hpq
    have hd := hM_disj p hp q hq hpq
    change Disjoint ({p.1, p.2} : Finset V) ({q.1, q.2} : Finset V)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hd.1 h
    · exact hd.2.1 h
    · exact hd.2.2.1 h
    · exact hd.2.2.2 h
  have hsum_split : ∀ f : V → ℝ,
      (∑ v : V, f v) = (∑ v ∈ Finset.univ \ U, f v) + ∑ p ∈ M, (f p.1 + f p.2) := by
    intro f
    rw [← Finset.sum_sdiff (Finset.subset_univ U)]
    congr 1
    rw [Finset.sum_biUnion hpw_disj]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_pair (hne_pair p hp)
  have hF_sum : (∑ u : V, ∑ v : V, if freeArc T u v then w u * w v else 0) =
      ∑ p ∈ M, w p.1 * w p.2 := by
    rw [← Fintype.sum_prod_type']
    have h1 : (∑ p : V × V, if freeArc T p.1 p.2 then w p.1 * w p.2 else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : V × V => freeArc T p.1 p.2), w p.1 * w p.2 := by
      rw [Finset.sum_filter]
    rw [h1]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hM_cov u v h, fun h => hM_free (u, v) h⟩
  have hbase : mquadShift T w c =
      (∑ v ∈ Finset.univ \ U, (s v - c) ^ 2) +
      (∑ p ∈ M, ((s p.1 - c) ^ 2 + (s p.2 - c) ^ 2 - 2 * (w p.1 * w p.2))) - c ^ 2 := by
    rw [tournament_mquadShift_eq T hirr hasym htot w c, hF_sum]
    change (∑ v : V, (s v - c) ^ 2) - c ^ 2 - 2 * ∑ p ∈ M, w p.1 * w p.2 = _
    rw [hsum_split (fun v => (s v - c) ^ 2), Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  rw [hbase]
  let pm : V × V → ℝ := fun p => (s p.1 - c) ^ 2 + (s p.2 - c) ^ 2 - 2 * (w p.1 * w p.2)
  have hpm_nn : ∀ p ∈ M, 0 ≤ pm p := fun p hp => by
    have hd := hdiff p hp
    have hid : pm p = ((s p.1 + s p.2 - 2 * c) ^ 2 + (s p.1 - s p.2) ^ 2 - 4 * (w p.1 * w p.2)) / 2 := by
      dsimp only [pm]; ring
    rw [hid]
    have hsq1 : (w p.1 + w p.2) ^ 2 ≤ (s p.1 - s p.2) ^ 2 := by
      have hwsum : 0 ≤ w p.1 + w p.2 := add_nonneg (hw p.1) (hw p.2)
      nlinarith
    nlinarith [sq_nonneg (s p.1 + s p.2 - 2 * c), sq_nonneg (w p.1 - w p.2)]
  -- Case 1: some unmatched vertex has `s z ≤ 0`
  by_cases hC1 : ∃ z ∈ Finset.univ \ U, s z ≤ 0
  · obtain ⟨z, hz, hsz⟩ := hC1
    have hzc : c ^ 2 ≤ (s z - c) ^ 2 := by nlinarith
    have h1 : c ^ 2 ≤ ∑ v ∈ Finset.univ \ U, (s v - c) ^ 2 :=
      le_trans hzc (Finset.single_le_sum (fun v _ => sq_nonneg (s v - c)) hz)
    have h2 : 0 ≤ ∑ p ∈ M, pm p := Finset.sum_nonneg hpm_nn
    linarith
  -- Case 2: some matched pair has `s p.1 + s p.2 ≤ 0`
  by_cases hC2 : ∃ p ∈ M, s p.1 + s p.2 ≤ 0
  · obtain ⟨p, hp, hsp⟩ := hC2
    have hd := hdiff p hp
    have hpc : c ^ 2 ≤ pm p := by
      have hid : pm p - c ^ 2 =
          ((s p.1 + s p.2 - 2 * c) ^ 2 - 2 * c ^ 2 + (s p.1 - s p.2) ^ 2 - 4 * (w p.1 * w p.2)) / 2 := by
        dsimp only [pm]; ring
      have hsq1 : (w p.1 + w p.2) ^ 2 ≤ (s p.1 - s p.2) ^ 2 := by
        have hwsum : 0 ≤ w p.1 + w p.2 := add_nonneg (hw p.1) (hw p.2)
        nlinarith
      have hsq2 : 4 * c ^ 2 ≤ (s p.1 + s p.2 - 2 * c) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (w p.1 - w p.2)]
    have h1 : 0 ≤ ∑ v ∈ Finset.univ \ U, (s v - c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : c ^ 2 ≤ ∑ q ∈ M, pm q := le_trans hpc (Finset.single_le_sum hpm_nn hp)
    linarith
  -- Case 3: every unmatched `z` has `0 < s z` and every pair has `0 < s p.1 + s p.2`
  push Not at hC1 hC2
  -- Subcase 3a: some pair has `s p.2 ≤ 0` and `(w p.1 = 0 ∨ w p.2 = 0)`
  by_cases h3a : ∃ p ∈ M, s p.2 ≤ 0 ∧ (w p.1 = 0 ∨ w p.2 = 0)
  · obtain ⟨p, hp, hsp2, hw0⟩ := h3a
    have hprod0 : w p.1 * w p.2 = 0 := by rcases hw0 with h | h <;> simp [h]
    have hpc : c ^ 2 ≤ pm p := by
      dsimp only [pm]; rw [hprod0]; nlinarith [sq_nonneg (s p.1 - c)]
    have h1 : 0 ≤ ∑ v ∈ Finset.univ \ U, (s v - c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : c ^ 2 ≤ ∑ q ∈ M, pm q := le_trans hpc (Finset.single_le_sum hpm_nn hp)
    linarith
  -- Subcase 3b: some pair has `0 < w p.1 ∧ 0 < w p.2 ∧ w p.1 * s p.1 + w p.2 * s p.2 ≤ 0`
  by_cases h3b : ∃ p ∈ M, 0 < w p.1 ∧ 0 < w p.2 ∧ w p.1 * s p.1 + w p.2 * s p.2 ≤ 0
  · obtain ⟨p, hp, hwu, hwv, hwsum⟩ := h3b
    have hpc : c ^ 2 ≤ pm p := by
      have hf := pair_shift_factorization (c := c) hwu hwv (hdiff p hp) (hC2 p hp) hwsum
      dsimp only [pm]; linarith
    have h1 : 0 ≤ ∑ v ∈ Finset.univ \ U, (s v - c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : c ^ 2 ≤ ∑ q ∈ M, pm q := le_trans hpc (Finset.single_le_sum hpm_nn hp)
    linarith
  -- Otherwise derive contradiction from `∑ w_v s_v = 0`
  push Not at h3a h3b
  exfalso
  have hskew : (∑ v : V, w v * s v) = 0 := sum_weight_mul_score_eq_zero T w
  rw [hsum_split (fun v => w v * s v)] at hskew
  have hall_pair_nn : ∀ p ∈ M, 0 ≤ w p.1 * s p.1 + w p.2 * s p.2 := by
    intro p hp
    by_cases hw1 : w p.1 = 0
    · by_cases hs2 : s p.2 ≤ 0
      · exact absurd hw1 (h3a p hp hs2).1
      · push Not at hs2; rw [hw1, zero_mul, zero_add]; exact mul_nonneg (hw p.2) hs2.le
    · by_cases hw2 : w p.2 = 0
      · by_cases hs2 : s p.2 ≤ 0
        · exact absurd hw2 (h3a p hp hs2).2
        · push Not at hs2
          have hs1 : 0 < s p.1 := by linarith [hdiff p hp, hw p.1, hw p.2]
          rw [hw2, zero_mul, add_zero]; exact mul_nonneg (hw p.1) hs1.le
      · exact (h3b p hp (lt_of_le_of_ne (hw p.1) (Ne.symm hw1))
          (lt_of_le_of_ne (hw p.2) (Ne.symm hw2))).le
  have hall_z_nn : ∀ z ∈ Finset.univ \ U, 0 ≤ w z * s z := fun z hz =>
    mul_nonneg (hw z) (hC1 z hz).le
  have hsum_z_zero : (∑ z ∈ Finset.univ \ U, w z * s z) = 0 := by
    have h1 := Finset.sum_nonneg hall_z_nn
    have h2 := Finset.sum_nonneg hall_pair_nn
    linarith
  have hsum_p_zero : (∑ p ∈ M, (w p.1 * s p.1 + w p.2 * s p.2)) = 0 := by
    have h1 := Finset.sum_nonneg hall_z_nn
    have h2 := Finset.sum_nonneg hall_pair_nn
    linarith
  have hw_zero : ∀ v : V, w v = 0 := by
    intro v
    by_cases hvU : v ∈ U
    · simp only [U, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hvU
      obtain ⟨p, hp, hvp⟩ := hvU
      have hp0 : w p.1 * s p.1 + w p.2 * s p.2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hall_pair_nn).mp hsum_p_zero p hp
      have hnot_both : ¬ (0 < w p.1 ∧ 0 < w p.2) := fun ⟨h1, h2⟩ =>
        (h3b p hp h1 h2).ne' hp0
      have hw_or : w p.1 = 0 ∨ w p.2 = 0 := by
        by_contra h
        push Not at h
        exact hnot_both ⟨lt_of_le_of_ne (hw p.1) (Ne.symm h.1),
          lt_of_le_of_ne (hw p.2) (Ne.symm h.2)⟩
      have hs2 : 0 < s p.2 := by
        by_contra h
        push Not at h
        rcases hw_or with h1 | h2
        · exact (h3a p hp h).1 h1
        · exact (h3a p hp h).2 h2
      have hs1 : 0 < s p.1 := by linarith [hdiff p hp, hw p.1, hw p.2]
      have hw1 : w p.1 = 0 := by nlinarith [hw p.1, hw p.2]
      have hw2 : w p.2 = 0 := by nlinarith [hw p.1, hw p.2]
      rcases hvp with rfl | rfl <;> assumption
    · have hv_mem : v ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩
      have hv0 : w v * s v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hall_z_nn).mp hsum_z_zero v hv_mem
      have hsv : 0 < s v := hC1 v hv_mem
      nlinarith
  let v0 : V := Classical.arbitrary V
  have hs0 : ∀ v : V, s v = 0 := fun v => by dsimp only [s]; simp [hw_zero]
  by_cases hv0U : v0 ∈ U
  · simp only [U, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hv0U
    obtain ⟨p, hp, _⟩ := hv0U
    have := hC2 p hp
    rw [hs0 p.1, hs0 p.2] at this
    linarith
  · have := hC1 v0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v0, hv0U⟩)
    rw [hs0 v0] at this
    linarith

/-- **Universal Tournament Free-Arc Matching Theorem for `mquadShift` (Arbitrary Order `n`):**
    If the free arcs of a finite tournament `T` are pairwise vertex-disjoint (e.g., `|F(T)| ≤ 1`),
    then `0 ≤ mquadShift T w c` for ALL `w ≥ 0` and ALL `c ∈ ℝ`. -/
theorem mquadShift_tournament_of_freeArc_matching
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : V → V → Prop) [DecidableRel T]
    (hirr : ∀ v, ¬ T v v) (hasym : ∀ u v, T u v → ¬ T v u)
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u)
    (M : Finset (V × V))
    (hM_free : ∀ p ∈ M, freeArc T p.1 p.2)
    (hM_cov : ∀ u v, freeArc T u v → (u, v) ∈ M)
    (hM_disj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ) :
    0 ≤ mquadShift T w c := by
  by_cases hc : 0 ≤ c
  · exact mquadShift_tournament_of_freeArc_matching_nonneg_c T hirr hasym htot M
      hM_free hM_cov hM_disj w hw hc
  · push Not at hc
    rw [← mquadShift_revAdj T w c]
    have hnc : 0 ≤ -c := by linarith
    have hirr' : ∀ v, ¬ revAdj T v v := fun v h => hirr v h
    have hasym' : ∀ u v, revAdj T u v → ¬ revAdj T v u := fun u v h1 h2 => hasym v u h1 h2
    have htot' : ∀ u v, u ≠ v → revAdj T u v ∨ revAdj T v u := fun u v hne =>
      (htot u v hne).symm
    let M' : Finset (V × V) := M.image Prod.swap
    have hfree_rev : ∀ u v, freeArc (revAdj T) u v ↔ freeArc T v u := fun u v => by
      simp only [freeArc, revAdj]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ⟨z, h3, h4⟩ => h2 ⟨z, h4, h3⟩⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun ⟨z, h3, h4⟩ => h2 ⟨z, h4, h3⟩⟩⟩
    have hM'_free : ∀ p ∈ M', freeArc (revAdj T) p.1 p.2 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact (hfree_rev q.2 q.1).mpr (hM_free q hq)
    have hM'_cov : ∀ u v, freeArc (revAdj T) u v → (u, v) ∈ M' := by
      intro u v huv
      exact Finset.mem_image.mpr ⟨(v, u), hM_cov v u ((hfree_rev u v).mp huv), rfl⟩
    have hM'_disj : ∀ p ∈ M', ∀ q ∈ M', p ≠ q →
        p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
      intro p hp q hq hpq
      obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
      have hne0 : p0 ≠ q0 := fun h => hpq (by rw [h])
      have hd := hM_disj p0 hp0 q0 hq0 hne0
      exact ⟨hd.2.2.2, hd.2.2.1, hd.2.1, hd.1⟩
    exact mquadShift_tournament_of_freeArc_matching_nonneg_c (revAdj T) hirr' hasym' htot' M'
      hM'_free hM'_cov hM'_disj w hw hnc

/-- Corollary: `0 ≤ mquadShift T w c` for EVERY finite tournament `T` with at most one free arc. -/
theorem mquadShift_tournament_of_atMostOne_freeArc
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : V → V → Prop) [DecidableRel T]
    (hirr : ∀ v, ¬ T v v) (hasym : ∀ u v, T u v → ¬ T v u)
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u)
    (u₀ v₀ : V) (hfree_u₀v₀ : freeArc T u₀ v₀)
    (huniq : ∀ u v, freeArc T u v → u = u₀ ∧ v = v₀)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ) :
    0 ≤ mquadShift T w c := by
  refine mquadShift_tournament_of_freeArc_matching T hirr hasym htot {(u₀, v₀)} ?_ ?_ ?_ w hw c
  · intro p hp
    rw [Finset.mem_singleton.mp hp]; exact hfree_u₀v₀
  · intro u v huv
    obtain ⟨rfl, rfl⟩ := huniq u v huv
    exact Finset.mem_singleton_self _
  · intro p hp q hq hpq
    rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq] at hpq
    exact absurd rfl hpq

/-- Boolean adjacency matrix of the unique `|F| = 3` prime 5-tournament (whose free-arc poset
    is the `N`-poset `3 → 1, 3 → 2, 4 → 2`). -/
def primeNPoset5Bool : Fin 5 → Fin 5 → Bool
  | 0, 2 | 0, 4 | 1, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 | 4, 1 | 4, 2 | 4, 3 => true
  | _, _ => false

/-- The unique `|F| = 3` prime 5-tournament (whose free-arc poset is the `N`-poset
    `3 → 1, 3 → 2, 4 → 2`). -/
def primeNPoset5 (i j : Fin 5) : Prop := primeNPoset5Bool i j = true

instance : DecidableRel primeNPoset5 := fun i j => by
  unfold primeNPoset5; infer_instance

/-- **Exact Rational SOS Closure of the Prime `N`-Poset 5-Tournament (`mquadShift ≥ 0`):**
    Holds for ALL signed weights `w : Fin 5 → ℝ` and ALL `c ∈ ℝ` via an explicit 6-square LDLᵀ
    certificate. Together with modular substitution, 3-cycle-covered closure, and single-free-arc
    closure, this settles `mquadShift ≥ 0` on every tournament of order `≤ 5`. -/
theorem mquadShift_prime_Nposet_five (w : Fin 5 → ℝ) (c : ℝ) :
    0 ≤ mquadShift primeNPoset5 w c := by
  have hirr : ∀ v : Fin 5, ¬ primeNPoset5 v v := by decide
  have hasym : ∀ u v : Fin 5, primeNPoset5 u v → ¬ primeNPoset5 v u := by decide
  have htot : ∀ u v : Fin 5, u ≠ v → primeNPoset5 u v ∨ primeNPoset5 v u := by decide
  have hF : ∀ u v : Fin 5,
      freeArc primeNPoset5 u v ↔ (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 2) := by
    intro u v
    unfold freeArc
    revert u v
    decide
  have ho0 : outN primeNPoset5 0 = {2, 4} := by decide
  have ho1 : outN primeNPoset5 1 = {0} := by decide
  have ho2 : outN primeNPoset5 2 = {1} := by decide
  have ho3 : outN primeNPoset5 3 = {0, 1, 2} := by decide
  have ho4 : outN primeNPoset5 4 = {1, 2, 3} := by decide
  have hi0 : inN primeNPoset5 0 = {1, 3} := by decide
  have hi1 : inN primeNPoset5 1 = {2, 3, 4} := by decide
  have hi2 : inN primeNPoset5 2 = {0, 3, 4} := by decide
  have hi3 : inN primeNPoset5 3 = {4} := by decide
  have hi4 : inN primeNPoset5 4 = {0} := by decide
  rw [tournament_mquadShift_eq primeNPoset5 hirr hasym htot w c]
  have hF_sum : (∑ u : Fin 5, ∑ v : Fin 5,
      haveI := Classical.propDecidable (freeArc primeNPoset5 u v)
      if freeArc primeNPoset5 u v then w u * w v else 0) =
      w 3 * w 1 + w 3 * w 2 + w 4 * w 2 := by
    have h1 : ∀ u v : Fin 5,
        (haveI := Classical.propDecidable (freeArc primeNPoset5 u v)
         if freeArc primeNPoset5 u v then w u * w v else 0) =
        if (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 2) then w u * w v else 0 := by
      intro u v
      by_cases h : freeArc primeNPoset5 u v
      · simp [h, (hF u v).mp h]
      · simp [h, mt (hF u v).mpr h]
    simp_rw [h1]
    simp [Fin.sum_univ_five]
  rw [hF_sum, Fin.sum_univ_five]
  simp only [ho0, ho1, ho2, ho3, ho4, hi0, hi1, hi2, hi3, hi4,
    Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  have hsos :
      ((w 2 + w 4) - (w 1 + w 3) - c) ^ 2 +
      (w 0 - (w 2 + (w 3 + w 4)) - c) ^ 2 +
      (w 1 - (w 0 + (w 3 + w 4)) - c) ^ 2 +
      ((w 0 + (w 1 + w 2)) - w 4 - c) ^ 2 +
      ((w 1 + (w 2 + w 3)) - w 0 - c) ^ 2 - c ^ 2 -
      2 * (w 3 * w 1 + w 3 * w 2 + w 4 * w 2) =
      4 * (w 0 - w 1 / 4 - w 2 / 4 - w 3 / 4 - w 4 / 4) ^ 2 +
      (15 / 4) * (-8 * c / 15 + w 1 + w 2 / 5 - w 3 / 15 - 13 * w 4 / 15) ^ 2 +
      (18 / 5) * (-4 * c / 9 + w 2 - w 3 / 18 + w 4 / 9) ^ 2 +
      (67 / 18) * (32 * c / 67 + w 3 + 10 * w 4 / 67) ^ 2 +
      (54 / 67) * (2 * c / 9 + w 4) ^ 2 +
      (4 / 3) * c ^ 2 := by ring
  rw [hsos]
  positivity


/-- **Theorem T (Balanced Tournaments Are Purely PSD for `mquadShift`):**
    If a tournament `D` admits a strictly positive balanced weight `w₀ > 0` (`K w₀ = 0`,
    i.e., weighted out-degree equals weighted in-degree at every vertex), then:
    (1) every arc lies on a directed 3-cycle (`¬ freeArc D u v`), and
    (2) `0 ≤ mquadShift D x c` for EVERY *signed* `x : V → ℝ` and EVERY `c ∈ ℝ`!
    In particular, every regular tournament (and every tournament with a positive kernel vector)
    satisfies `M_Ψ ⪰ 0` unconditionally. -/
theorem mquadShift_of_balanced_tournament_signed {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D]
    (hirr : ∀ v, ¬ D v v) (hasym : ∀ u v, D u v → ¬ D v u)
    (htot : ∀ u v, u ≠ v → D u v ∨ D v u)
    (w₀ : V → ℝ) (hw₀_pos : ∀ u, 0 < w₀ u)
    (hbal : ∀ u, (∑ v ∈ outN D u, w₀ v) = ∑ v ∈ inN D u, w₀ v)
    (x : V → ℝ) (c : ℝ) :
    0 ≤ mquadShift D x c := by
  have hno_free : ∀ u v : V, ¬ freeArc D u v := by
    intro u v hfree
    have hduv : D u v := hfree.1
    have hne : u ≠ v := fun h => hirr u (h ▸ hduv)
    have hsub_out : outN D v ⊆ (outN D u).erase v := by
      intro z hz
      simp only [Finset.mem_erase, outN, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      refine ⟨fun hzv => hirr v (hzv ▸ hz), ?_⟩
      by_cases hzu : z = u
      · exact absurd (hzu ▸ hz) (hasym u v hduv)
      · rcases htot u z (Ne.symm hzu) with h | h
        · exact h
        · exact absurd ⟨z, hz, h⟩ hfree.2
    have hsub_in : inN D u ⊆ (inN D v).erase u := by
      intro z hz
      simp only [Finset.mem_erase, inN, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      refine ⟨fun hzu => hirr u (hzu ▸ hz), ?_⟩
      by_cases hzv : z = v
      · exact absurd (hzv ▸ hz) (hasym u v hduv)
      · rcases htot z v hzv with h | h
        · exact h
        · exact absurd ⟨z, h, hz⟩ hfree.2
    have hv_mem : v ∈ outN D u := by simp [outN, hduv]
    have hu_mem : u ∈ inN D v := by simp [inN, hduv]
    have hout_le : (∑ z ∈ outN D v, w₀ z) + w₀ v ≤ ∑ z ∈ outN D u, w₀ z := by
      have h1 : (∑ z ∈ outN D v, w₀ z) ≤ ∑ z ∈ (outN D u).erase v, w₀ z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_out (fun z _ _ => (hw₀_pos z).le)
      have h2 := Finset.add_sum_erase (outN D u) w₀ hv_mem
      linarith
    have hin_le : (∑ z ∈ inN D u, w₀ z) + w₀ u ≤ ∑ z ∈ inN D v, w₀ z := by
      have h1 : (∑ z ∈ inN D u, w₀ z) ≤ ∑ z ∈ (inN D v).erase u, w₀ z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_in (fun z _ _ => (hw₀_pos z).le)
      have h2 := Finset.add_sum_erase (inN D v) w₀ hu_mem
      linarith
    linarith [hbal u, hbal v, hw₀_pos u, hw₀_pos v]
  rw [tournament_mquadShift_eq D hirr hasym htot x c]
  have hF0 : (∑ u : V, ∑ v : V,
      haveI := Classical.propDecidable (freeArc D u v)
      if freeArc D u v then x u * x v else 0) = 0 := by
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    simp [hno_free u v]
  rw [hF0, mul_zero, sub_zero]
  let s : V → ℝ := fun u => (∑ v ∈ outN D u, x v) - ∑ v ∈ inN D u, x v
  have horth : (∑ u : V, w₀ u * s u) = 0 := by
    have h1 : (∑ u : V, w₀ u * ∑ v ∈ outN D u, x v) = ∑ v : V, x v * ∑ u ∈ inN D v, w₀ u := by
      have hl : ∀ u : V, w₀ u * ∑ v ∈ outN D u, x v = ∑ v : V, if D u v then w₀ u * x v else 0 := fun u => by
        rw [sum_outN_eq D u x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have hr : ∀ v : V, x v * ∑ u ∈ inN D v, w₀ u = ∑ u : V, if D u v then w₀ u * x v else 0 := fun v => by
        rw [sum_inN_eq D v w₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      simp_rw [hl, hr]
      exact Finset.sum_comm
    have h2 : (∑ u : V, w₀ u * ∑ v ∈ inN D u, x v) = ∑ v : V, x v * ∑ u ∈ outN D v, w₀ u := by
      have hl : ∀ u : V, w₀ u * ∑ v ∈ inN D u, x v = ∑ v : V, if D v u then w₀ u * x v else 0 := fun u => by
        rw [sum_inN_eq D u x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have hr : ∀ v : V, x v * ∑ u ∈ outN D v, w₀ u = ∑ u : V, if D v u then w₀ u * x v else 0 := fun v => by
        rw [sum_outN_eq D v w₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      simp_rw [hl, hr]
      exact Finset.sum_comm
    have hsub : (∑ u : V, w₀ u * s u) =
        (∑ u : V, w₀ u * ∑ v ∈ outN D u, x v) - ∑ u : V, w₀ u * ∑ v ∈ inN D u, x v := by
      dsimp only [s]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, h1, h2]
    have heq : (∑ v : V, x v * ∑ u ∈ inN D v, w₀ u) = ∑ v : V, x v * ∑ u ∈ outN D v, w₀ u :=
      Finset.sum_congr rfl fun v _ => by rw [hbal v]
    linarith
  by_cases hcard : Fintype.card V ≤ 1
  · have hzero : ∀ u : V, s u = 0 := fun u => by
      have hall : ∀ v : V, ¬ D u v ∧ ¬ D v u := fun v => by
        have huv : u = v := Fintype.card_le_one_iff.mp hcard u v
        subst huv; exact ⟨hirr u, hirr u⟩
      have ho : outN D u = ∅ := by ext v; simp [outN, (hall v).1]
      have hi : inN D u = ∅ := by ext v; simp [inN, (hall v).2]
      dsimp only [s]; rw [ho, hi]; simp
    let v0 : V := Classical.arbitrary V
    have hterm : c ^ 2 ≤ (s v0 - c) ^ 2 := by rw [hzero v0]; ring_nf; exact le_rfl
    have hsum : c ^ 2 ≤ ∑ u : V, (s u - c) ^ 2 :=
      le_trans hterm (Finset.single_le_sum (f := fun u => (s u - c) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ v0))
    change 0 ≤ (∑ u : V, (s u - c) ^ 2) - c ^ 2
    linarith
  push Not at hcard
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  let W₀ : ℝ := ∑ u : V, w₀ u
  let S₂₀ : ℝ := ∑ u : V, (w₀ u) ^ 2
  have hS₂₀_pos : 0 < S₂₀ := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let v0 : V := Classical.arbitrary V
    have h1 : 0 < (w₀ v0) ^ 2 := sq_pos_of_pos (hw₀_pos v0)
    have h2 : (w₀ v0) ^ 2 ≤ S₂₀ :=
      Finset.single_le_sum (f := fun u => (w₀ u) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ v0)
    linarith
  have hS₂₀_le : S₂₀ ≤ W₀ ^ 2 := sum_sq_le_sq_sum_of_nonneg w₀ (fun u => (hw₀_pos u).le)
  let a : V → ℝ := fun u => 1 - (W₀ / S₂₀) * w₀ u
  have hdot : (∑ u : V, a u * s u) = ∑ u : V, s u := by
    have hterm : ∀ u : V, a u * s u = s u - (W₀ / S₂₀) * (w₀ u * s u) := fun u => by
      dsimp only [a]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, horth, mul_zero, sub_zero]
  have ha2 : (∑ u : V, (a u) ^ 2) = (Fintype.card V : ℝ) - W₀ ^ 2 / S₂₀ := by
    have hterm : ∀ u : V, (a u) ^ 2 =
        1 - (2 * (W₀ / S₂₀)) * w₀ u + (W₀ / S₂₀) ^ 2 * (w₀ u) ^ 2 := fun u => by
      dsimp only [a]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change (Fintype.card V : ℝ) - 2 * (W₀ / S₂₀) * W₀ + (W₀ / S₂₀) ^ 2 * S₂₀ = _
    field_simp [hS₂₀_pos.ne']
    ring
  have hratio : 1 ≤ W₀ ^ 2 / S₂₀ := (one_le_div hS₂₀_pos).mpr hS₂₀_le
  have ha2_le : (∑ u : V, (a u) ^ 2) ≤ (Fintype.card V : ℝ) - 1 := by linarith
  have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq a s
  rw [hdot] at hcs
  have hs_sq_le : (∑ u : V, s u) ^ 2 ≤ ((Fintype.card V : ℝ) - 1) * ∑ u : V, (s u) ^ 2 :=
    le_trans hcs (mul_le_mul_of_nonneg_right ha2_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hexp : (∑ u : V, (s u - c) ^ 2) - c ^ 2 =
      ((Fintype.card V : ℝ) - 1) * c ^ 2 - 2 * c * (∑ u : V, s u) + ∑ u : V, (s u) ^ 2 := by
    have hterm : ∀ u : V, (s u - c) ^ 2 = (s u) ^ 2 - (2 * c) * s u + c ^ 2 := fun u => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hmul_nn : 0 ≤ ((Fintype.card V : ℝ) - 1) * ((∑ u : V, (s u - c) ^ 2) - c ^ 2) := by
    rw [hexp]
    have hid : ((Fintype.card V : ℝ) - 1) *
        (((Fintype.card V : ℝ) - 1) * c ^ 2 - 2 * c * (∑ u : V, s u) + ∑ u : V, (s u) ^ 2) =
        (((Fintype.card V : ℝ) - 1) * c - ∑ u : V, s u) ^ 2 +
        (((Fintype.card V : ℝ) - 1) * (∑ u : V, (s u) ^ 2) - (∑ u : V, s u) ^ 2) := by ring
    rw [hid]
    have h1 : 0 ≤ (((Fintype.card V : ℝ) - 1) * c - ∑ u : V, s u) ^ 2 := sq_nonneg _
    linarith
  change 0 ≤ (∑ u : V, (s u - c) ^ 2) - c ^ 2
  nlinarith only [hn1_pos, hmul_nn]


/-- **Exact All-Shift Sum-of-Squares Identity for `mquadShift` on Every Transitive Tournament `T_k`:**
    For every `k ≥ 1`, every signed `w : Fin k → ℝ`, and every `c ∈ ℝ`,
    `mquadShift (· < ·) w c = ∑ r : Fin (k - 1), (∑_{b > r} w b - ∑_{a ≤ r} w a - c)² ≥ 0`. -/
theorem mquadShift_transitive_tournament (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℝ) (c : ℝ) :
    mquadShift (fun i j : Fin k => i < j) w c =
      ∑ r : Fin (k - 1),
        ((∑ b : Fin k, if r.val < b.val then w b else 0) -
         (∑ a : Fin k, if a.val ≤ r.val then w a else 0) - c) ^ 2 := by
  let T : Fin k → Fin k → Prop := fun i j => i < j
  let s : Fin k → ℝ := fun i =>
    (∑ j : Fin k, if i < j then w j else 0) - (∑ j : Fin k, if j < i then w j else 0)
  let d : Fin (k - 1) → ℝ := fun r =>
    (∑ b : Fin k, if r.val < b.val then w b else 0) -
    (∑ a : Fin k, if a.val ≤ r.val then w a else 0)
  have hN2_empty : ∀ u : Fin k, exactSecondN T u = ∅ := by
    intro u; ext v
    simp only [Finset.notMem_empty, iff_false]
    intro hv
    obtain ⟨_, hnot, z, huz, hzv⟩ := mem_exactSecondN.mp hv
    exact hnot (lt_trans huz hzv)
  have hmquad0 : mquad T w = ∑ r : Fin (k - 1), (d r) ^ 2 := by
    have hbase := Mquad_transitive_tournament k w
    unfold mquad
    simp_rw [hN2_empty, Finset.sum_empty, Finset.sum_const_zero, mul_zero, zero_sub,
      sum_outN_eq T, sum_inN_eq T]
    have hA : (∑ u : Fin k, ∑ v : Fin k, if T u v then w u * w v else 0) =
        ∑ a : Fin k, ∑ b : Fin k, if a < b then w a * w b else 0 := rfl
    have hsq_d : (∑ r : Fin (k - 1), (d r) ^ 2) =
        ∑ r : Fin (k - 1), ((∑ a : Fin k, if a.val ≤ r.val then w a else 0) -
          (∑ b : Fin k, if r.val < b.val then w b else 0)) ^ 2 :=
      Finset.sum_congr rfl fun r _ => by dsimp only [d]; ring
    rw [hA, hsq_d]
    linarith
  have hsum_s_eq_d : (∑ i : Fin k, s i) = ∑ r : Fin (k - 1), d r := by
    have hs_rew : (∑ i : Fin k, s i) =
        ∑ a : Fin k, w a * (((a.val : ℕ) : ℝ) - (((k - 1 - a.val : ℕ) : ℝ))) := by
      dsimp only [s]
      simp_rw [Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i j : Fin k => if i < j then w j else 0),
          Finset.sum_comm (f := fun i j : Fin k => if j < i then w j else 0),
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : (∑ i : Fin k, if i < a then w a else 0) = ((a.val : ℕ) : ℝ) * w a := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun i : Fin k => i < a)).card = a.val := by
          have himg : Finset.univ.filter (fun i : Fin k => i < a) =
              (Finset.range a.val).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) a.isLt⟩) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hi; exact ⟨i.val, hi, Fin.ext rfl⟩
            · rintro ⟨x, hx, rfl⟩; exact hx
          rw [himg, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
        exact_mod_cast hcard
      have h2 : (∑ i : Fin k, if a < i then w a else 0) = ((k - 1 - a.val : ℕ) : ℝ) * w a := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun i : Fin k => a < i)).card = k - 1 - a.val := by
          have himg : Finset.univ.filter (fun i : Fin k => a < i) =
              (Finset.range (k - 1 - a.val)).attach.image
                (fun x => ⟨a.val + 1 + x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hi
              have : a.val < i.val := hi
              refine ⟨i.val - a.val - 1, by omega, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨x, hx, rfl⟩; change a.val < a.val + 1 + x; omega
          rw [himg, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by
              have := congrArg Fin.val h; dsimp at this; omega)),
            Finset.card_attach, Finset.card_range]
        exact_mod_cast hcard
      rw [h1, h2]; ring
    have hd_rew : (∑ r : Fin (k - 1), d r) =
        ∑ a : Fin k, w a * (((a.val : ℕ) : ℝ) - (((k - 1 - a.val : ℕ) : ℝ))) := by
      dsimp only [d]
      simp_rw [Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun (r : Fin (k - 1)) (b : Fin k) => if r.val < b.val then w b else 0),
          Finset.sum_comm (f := fun (r : Fin (k - 1)) (a : Fin k) => if a.val ≤ r.val then w a else 0),
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : (∑ r : Fin (k - 1), if r.val < a.val then w a else 0) = ((a.val : ℕ) : ℝ) * w a := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun r : Fin (k - 1) => r.val < a.val)).card = a.val := by
          have himg : Finset.univ.filter (fun r : Fin (k - 1) => r.val < a.val) =
              (Finset.range a.val).attach.image
                (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; have := a.isLt; omega⟩) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hr; exact ⟨r.val, hr, Fin.ext rfl⟩
            · rintro ⟨x, hx, rfl⟩; exact hx
          rw [himg, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
        exact_mod_cast hcard
      have h2 : (∑ r : Fin (k - 1), if a.val ≤ r.val then w a else 0) =
          ((k - 1 - a.val : ℕ) : ℝ) * w a := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun r : Fin (k - 1) => a.val ≤ r.val)).card = k - 1 - a.val := by
          have himg : Finset.univ.filter (fun r : Fin (k - 1) => a.val ≤ r.val) =
              (Finset.range (k - 1 - a.val)).attach.image
                (fun x => ⟨a.val + x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hr
              have := r.isLt
              exact ⟨r.val - a.val, by omega, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨x, hx, rfl⟩; dsimp; omega
          rw [himg, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by
              have := congrArg Fin.val h; dsimp at this; omega)),
            Finset.card_attach, Finset.card_range]
        exact_mod_cast hcard
      rw [h1, h2]; ring
    rw [hs_rew, hd_rew]
  have hshift_L : mquadShift T w c = mquad T w - 2 * c * (∑ i : Fin k, s i) +
      (((k - 1 : ℕ) : ℝ)) * c ^ 2 := by
    unfold mquadShift mquad
    simp_rw [sum_outN_eq T, sum_inN_eq T]
    have hterm : ∀ i : Fin k, (s i - c) ^ 2 = (s i) ^ 2 - (2 * c) * s i + c ^ 2 := fun i => by ring
    change _ + (∑ i : Fin k, (s i - c) ^ 2) - c ^ 2 = _
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]; simp
    rw [hk_cast]
    dsimp only [s]
    ring
  have hshift_R : (∑ r : Fin (k - 1), (d r - c) ^ 2) =
      (∑ r : Fin (k - 1), (d r) ^ 2) - 2 * c * (∑ r : Fin (k - 1), d r) +
      (((k - 1 : ℕ) : ℝ)) * c ^ 2 := by
    have hterm : ∀ r : Fin (k - 1), (d r - c) ^ 2 = (d r) ^ 2 - (2 * c) * d r + c ^ 2 :=
      fun r => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change mquadShift T w c = ∑ r : Fin (k - 1), (d r - c) ^ 2
  rw [hshift_L, hshift_R, hmquad0, hsum_s_eq_d]

/-- **All-Shift Weak-Order Tournament Closure for `mquadShift` (All `w ≥ 0`, All `c ∈ ℝ`):**
    Upgrades `Mquad_weak_order_tournament` from `c = 0` to every shift `c ∈ ℝ` in ~30 lines via
    componentwise sign selection + `mquadShift_transitive_tournament`. -/
theorem mquadShift_weak_order_tournament {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {m : ℕ}
    (T : V → V → Prop) [DecidableRel T]
    (hori : OAI.SeymourSecondNeighborhood.IsOriented T)
    (htourn : ∀ u v : V, u ≠ v → T u v ∨ T v u)
    (comp : V → Fin m) (hsurj : Function.Surjective comp)
    (hord : ∀ u v : V, comp u < comp v → T u v)
    (htri : ∀ u v : V, comp u = comp v → T u v → ∃ z : V, T v z ∧ T z u)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ) :
    0 ≤ mquadShift T w c := by
  classical
  have hirr : ∀ v, ¬ T v v := hori.loopless
  have hasym : ∀ u v, T u v → ¬ T v u := fun _ _ h1 h2 => hori.asymmetric h1 h2
  have hm1 : 1 ≤ m := by
    let v0 : V := Classical.arbitrary V
    have := (comp v0).isLt; omega
  let C : Fin m → Finset V := fun k => Finset.univ.filter (fun v => comp v = k)
  let Wc : Fin m → ℝ := fun k => ∑ v ∈ C k, w v
  have hfree_iff : ∀ u v : V, freeArc T u v ↔ comp u < comp v := by
    intro u v
    constructor
    · intro ⟨huv, hno3⟩
      rcases lt_trichotomy (comp u) (comp v) with hlt | heq | hgt
      · exact hlt
      · exact absurd (htri u v heq huv) hno3
      · exact absurd (hord v u hgt) (hasym u v huv)
    · intro hlt
      refine ⟨hord u v hlt, ?_⟩
      rintro ⟨z, hvz, hzu⟩
      have h1 : comp v ≤ comp z := by
        by_contra hlt2; push Not at hlt2
        exact hasym z v (hord z v hlt2) hvz
      have h2 : comp z ≤ comp u := by
        by_contra hlt2; push Not at hlt2
        exact hasym u z (hord u z hlt2) hzu
      exact not_lt_of_ge (le_trans h1 h2) hlt
  let s0 : Fin m → ℝ := fun k =>
    (∑ j : Fin m, if k < j then Wc j else 0) - (∑ j : Fin m, if j < k then Wc j else 0)
  let sint : V → ℝ := fun v =>
    (∑ y ∈ C (comp v), if T v y then w y else 0) - (∑ x ∈ C (comp v), if T x v then w x else 0)
  have hs_split : ∀ v : V,
      ((∑ y ∈ outN T v, w y) - (∑ x ∈ inN T v, w x)) = s0 (comp v) + sint v := by
    intro v
    have hout : (∑ y ∈ outN T v, w y) =
        (∑ j : Fin m, if comp v < j then Wc j else 0) +
        (∑ y ∈ C (comp v), if T v y then w y else 0) := by
      rw [sum_outN_eq T v w]
      have hpart : (∑ y : V, if T v y then w y else 0) =
          ∑ j : Fin m, ∑ y ∈ C j, if T v y then w y else 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      rw [hpart, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (comp v)), add_comm]
      congr 1
      have hother : ∀ j ∈ Finset.univ.erase (comp v),
          (∑ y ∈ C j, if T v y then w y else 0) = if comp v < j then Wc j else 0 := by
        intro j hj
        have hne : j ≠ comp v := (Finset.mem_erase.mp hj).1
        rcases lt_or_gt_of_ne hne.symm with hlt | hgt
        · rw [ite_eq_left hlt]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hjy : comp y = j := (Finset.mem_filter.mp hy).2
          rw [ite_eq_left (hord v y (hjy.symm ▸ hlt))]
        · rw [ite_eq_right (not_lt_of_gt hgt)]
          refine Finset.sum_eq_zero fun y hy => ?_
          have hjy : comp y = j := (Finset.mem_filter.mp hy).2
          rw [ite_eq_right (hasym y v (hord y v (hjy.symm ▸ hgt)))]
      rw [Finset.sum_congr rfl hother]
      have hself : (if comp v < comp v then Wc (comp v) else 0) = 0 := by simp
      rw [← Finset.add_sum_erase Finset.univ (fun j => if comp v < j then Wc j else 0)
        (Finset.mem_univ (comp v)), hself, zero_add]
    have hin : (∑ x ∈ inN T v, w x) =
        (∑ j : Fin m, if j < comp v then Wc j else 0) +
        (∑ x ∈ C (comp v), if T x v then w x else 0) := by
      rw [sum_inN_eq T v w]
      have hpart : (∑ x : V, if T x v then w x else 0) =
          ∑ j : Fin m, ∑ x ∈ C j, if T x v then w x else 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      rw [hpart, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (comp v)), add_comm]
      congr 1
      have hother : ∀ j ∈ Finset.univ.erase (comp v),
          (∑ x ∈ C j, if T x v then w x else 0) = if j < comp v then Wc j else 0 := by
        intro j hj
        have hne : j ≠ comp v := (Finset.mem_erase.mp hj).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [ite_eq_left hlt]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hjx : comp x = j := (Finset.mem_filter.mp hx).2
          rw [ite_eq_left (hord x v (hjx.symm ▸ hlt))]
        · rw [ite_eq_right (not_lt_of_gt hgt)]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hjx : comp x = j := (Finset.mem_filter.mp hx).2
          rw [ite_eq_right (hasym v x (hord v x (hjx.symm ▸ hgt)))]
      rw [Finset.sum_congr rfl hother]
      have hself : (if comp v < comp v then Wc (comp v) else 0) = 0 := by simp
      rw [← Finset.add_sum_erase Finset.univ (fun j => if j < comp v then Wc j else 0)
        (Finset.mem_univ (comp v)), hself, zero_add]
    rw [hout, hin]; dsimp only [s0, sint]; ring
  have hcomp_lb : ∀ k : Fin m, (s0 k - c) ^ 2 ≤ ∑ v ∈ C k, (s0 k + sint v - c) ^ 2 := by
    intro k
    obtain ⟨v0, hv0⟩ := hsurj k
    have hv0C : v0 ∈ C k := Finset.mem_filter.mpr ⟨Finset.mem_univ v0, hv0⟩
    have hskew_k : (∑ v ∈ C k, w v * sint v) = 0 := by
      have heq : ∀ v ∈ C k, sint v =
          (∑ y ∈ C k, if T v y then w y else 0) - (∑ x ∈ C k, if T x v then w x else 0) := by
        intro v hv
        have hkv : comp v = k := (Finset.mem_filter.mp hv).2
        dsimp only [sint]; rw [hkv]
      have h1 : (∑ v ∈ C k, w v * sint v) =
          (∑ v ∈ C k, ∑ y ∈ C k, if T v y then w v * w y else 0) -
          (∑ v ∈ C k, ∑ x ∈ C k, if T x v then w v * w x else 0) := by
        rw [Finset.sum_congr rfl fun v hv => by rw [heq v hv]]
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero]
      rw [h1, Finset.sum_comm (s := C k) (t := C k) (f := fun v x => if T x v then w v * w x else 0)]
      have h2 : (∑ x ∈ C k, ∑ v ∈ C k, if T x v then w v * w x else 0) =
          ∑ x ∈ C k, ∑ v ∈ C k, if T x v then w x * w v else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [h2, sub_self]
    by_cases hsign : 0 ≤ s0 k - c
    · have hex : ∃ u ∈ C k, 0 ≤ sint u := by
        by_contra hall; push Not at hall
        have hw0 : ∀ u ∈ C k, w u = 0 := fun u hu => by
          by_contra hne
          have hpos : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm hne)
          have hlt : (∑ v ∈ C k, w v * sint v) < 0 :=
            (Finset.sum_lt_sum (fun v hv => mul_nonpos_of_nonneg_of_nonpos (hw v) (hall v hv).le)
              ⟨u, hu, mul_neg_of_pos_of_neg hpos (hall u hu)⟩).trans_eq (by simp)
          linarith
        have hs0 : sint v0 = 0 := by
          dsimp only [sint]; rw [hv0]
          have h1 : (∑ y ∈ C k, if T v0 y then w y else 0) = 0 :=
            Finset.sum_eq_zero fun y hy => by simp [hw0 y hy]
          have h2 : (∑ x ∈ C k, if T x v0 then w x else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [hw0 x hx]
          rw [h1, h2, sub_self]
        linarith [hall v0 hv0C]
      obtain ⟨u, huC, hus⟩ := hex
      have hterm : (s0 k - c) ^ 2 ≤ (s0 k + sint u - c) ^ 2 := by nlinarith only [hsign, hus]
      exact le_trans hterm
        (Finset.single_le_sum (f := fun v => (s0 k + sint v - c) ^ 2) (fun _ _ => sq_nonneg _) huC)
    · push Not at hsign
      have hex : ∃ u ∈ C k, sint u ≤ 0 := by
        by_contra hall; push Not at hall
        have hw0 : ∀ u ∈ C k, w u = 0 := fun u hu => by
          by_contra hne
          have hpos : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm hne)
          have hgt : 0 < ∑ v ∈ C k, w v * sint v :=
            (Finset.sum_lt_sum (fun v hv => mul_nonneg (hw v) (hall v hv).le)
              ⟨u, hu, mul_pos hpos (hall u hu)⟩).trans_eq' (by simp)
          linarith
        have hs0 : sint v0 = 0 := by
          dsimp only [sint]; rw [hv0]
          have h1 : (∑ y ∈ C k, if T v0 y then w y else 0) = 0 :=
            Finset.sum_eq_zero fun y hy => by simp [hw0 y hy]
          have h2 : (∑ x ∈ C k, if T x v0 then w x else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [hw0 x hx]
          rw [h1, h2, sub_self]
        linarith [hall v0 hv0C]
      obtain ⟨u, huC, hus⟩ := hex
      have hterm : (s0 k - c) ^ 2 ≤ (s0 k + sint u - c) ^ 2 := by nlinarith only [hsign, hus]
      exact le_trans hterm
        (Finset.single_le_sum (f := fun v => (s0 k + sint v - c) ^ 2) (fun _ _ => sq_nonneg _) huC)
  have hsq_ge : (∑ k : Fin m, (s0 k - c) ^ 2) ≤
      ∑ v : V, ((∑ y ∈ outN T v, w y) - (∑ x ∈ inN T v, w x) - c) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum fun k _ => ?_
    have hcongr : (∑ v ∈ C k, ((∑ y ∈ outN T v, w y) - (∑ x ∈ inN T v, w x) - c) ^ 2) =
        ∑ v ∈ C k, (s0 k + sint v - c) ^ 2 :=
      Finset.sum_congr rfl fun v hv => by
        rw [hs_split v, (Finset.mem_filter.mp hv).2]
    rw [hcongr]
    exact hcomp_lb k
  have hF_eq : (∑ u : V, ∑ v : V, if freeArc T u v then w u * w v else 0) =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then Wc i * Wc j else 0 := by
    simp_rw [hfree_iff]
    rw [← Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∀ u ∈ C i, (∑ v : V, if comp u < comp v then w u * w v else 0) =
        ∑ j : Fin m, if i < j then w u * Wc j else 0 := fun u hu => by
      have hiu : comp u = i := (Finset.mem_filter.mp hu).2
      rw [← Finset.sum_fiberwise_of_maps_to (g := comp) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · rw [ite_eq_left hij]
        have h1 : (∑ v ∈ C j, if comp u < comp v then w u * w v else 0) = ∑ v ∈ C j, w u * w v :=
          Finset.sum_congr rfl fun v hv => by rw [hiu, (Finset.mem_filter.mp hv).2, ite_eq_left hij]
        rw [h1, ← Finset.mul_sum]
      · rw [ite_eq_right hij]
        exact Finset.sum_eq_zero fun v hv => by rw [hiu, (Finset.mem_filter.mp hv).2, ite_eq_right hij]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, ← Finset.sum_mul]; rfl
    · simp [hij]
  have hbase_nn : 0 ≤ mquadShift (fun i j : Fin m => i < j) Wc c := by
    rw [mquadShift_transitive_tournament m hm1 Wc c]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbase_eq : mquadShift (fun i j : Fin m => i < j) Wc c =
      (∑ k : Fin m, (s0 k - c) ^ 2) - c ^ 2 -
      2 * ∑ i : Fin m, ∑ j : Fin m, if i < j then Wc i * Wc j else 0 := by
    rw [tournament_mquadShift_eq (fun i j : Fin m => i < j)
      (fun v => lt_irrefl v) (fun u v h => not_lt_of_gt h) (fun u v h => lt_or_gt_of_ne h) Wc c]
    have hfree_lt : ∀ i j : Fin m, freeArc (fun a b : Fin m => a < b) i j ↔ i < j := fun i j => by
      constructor
      · exact fun h => h.1
      · intro hij; refine ⟨hij, ?_⟩
        rintro ⟨z, hjz, hzi⟩; exact not_lt_of_gt (lt_trans hij hjz) hzi
    have hsum_f : (∑ i : Fin m, ∑ j : Fin m,
        haveI := Classical.propDecidable (freeArc (fun a b : Fin m => a < b) i j)
        if freeArc (fun a b : Fin m => a < b) i j then Wc i * Wc j else 0) =
        ∑ i : Fin m, ∑ j : Fin m, if i < j then Wc i * Wc j else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : freeArc (fun a b : Fin m => a < b) i j
        · simp [h, (hfree_lt i j).mp h]
        · simp [h, mt (hfree_lt i j).mpr h]
    rw [hsum_f]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_outN_eq (fun a b : Fin m => a < b), sum_inN_eq (fun a b : Fin m => a < b)]
  rw [tournament_mquadShift_eq T hirr hasym htourn w c]
  have hF_congr : (∑ u : V, ∑ v : V,
      haveI := Classical.propDecidable (freeArc T u v)
      if freeArc T u v then w u * w v else 0) =
      ∑ u : V, ∑ v : V, if freeArc T u v then w u * w v else 0 :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      by_cases h : freeArc T u v <;> simp [h]
  rw [hF_congr, hF_eq]
  linarith


/-- Direct bridge: on any oriented graph without transitive triangles, `Ψ(D, w, c) ≥ 0` holds for
    every Eulerian nonnegative weight `w ≥ 0` and every `c ∈ ℝ`. -/
theorem mquadShift_of_no_transitive_triangle_eulerian {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (heul : ∀ v, (∑ y ∈ outN D v, w y) = ∑ x ∈ inN D v, w x) (c : ℝ) :
    0 ≤ mquadShift D w c := by
  have hE := conjectureE_of_no_transitive_triangle_eulerian D hf ht w hw heul
  exact mquadShift_of_conjectureE_nonneg D w hw c hE


/-! ### Part 29A: 100% Unconditional Universal Tournament Closure (`FARKAS-PAIR` → `FLOW-F` → `R(T, w, t) ≥ 0` → `mquadShift ≥ 0`) -/

namespace TournamentClosure

/-! ### Part 29A: Universal Tournament Closure (`FARKAS-PAIR` → `FLOW-F` → `Φ_abs`, `R`, `Ψ ≥ 0`) -/

/-- **Skew-Symmetric Minimax (Von Neumann / Fisher):**
    For any nonempty finite type `α` and any skew-symmetric payoff matrix `Q : α → α → ℝ`
    (`Q i j = -Q j i`), there exists a probability distribution `π` on `α` (`π ≥ 0`, `∑ π = 1`)
    such that `∑ i, π i * Q i j ≥ 0` for all `j : α`. -/
theorem skew_minimax {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (Q : α → α → ℝ) (hskew : ∀ i j : α, Q i j = -Q j i) :
    ∃ π : α → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ (∀ j, 0 ≤ ∑ i, π i * Q i j) := by
  by_contra hno
  let L : Set (α → ℝ) := {y | ∀ j, 0 < y j}
  let K : Set (α → ℝ) := {y | ∃ π : α → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧
    y = fun j => ∑ i, π i * Q i j}
  have hL_open : IsOpen L := by
    have hEq : L = Set.pi Set.univ fun _ : α => Set.Ioi (0 : ℝ) := by
      ext y; simp [L]
    rw [hEq]
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
  have hL_conv : Convex ℝ L := by
    intro x hx y hy a b ha hb hab j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy j
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      linarith [mul_pos hap (hx j), mul_nonneg hb (hy j).le]
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨π₁, hπ₁_nn, hπ₁_sum, rfl⟩ _ ⟨π₂, hπ₂_nn, hπ₂_sum, rfl⟩ a b ha hb hab
    refine ⟨fun i => a * π₁ i + b * π₂ i,
      fun i => add_nonneg (mul_nonneg ha (hπ₁_nn i)) (mul_nonneg hb (hπ₂_nn i)), ?_, ?_⟩
    · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hπ₁_sum, hπ₂_sum]; linarith
    · ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ht : ∀ i, (a * π₁ i + b * π₂ i) * Q i j = a * (π₁ i * Q i j) + b * (π₂ i * Q i j) :=
        fun i => by ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdisj : Disjoint L K := by
    rw [Set.disjoint_left]
    rintro y hyL ⟨π, hπ_nn, hπ_sum, rfl⟩
    exact hno ⟨π, hπ_nn, hπ_sum, fun j => (hyL j).le⟩
  obtain ⟨f, s, hL_lt, hK_ge⟩ := geometric_hahn_banach_open hL_conv hL_open hK_conv hdisj
  let c : α → ℝ := fun j => f (Pi.single j 1)
  have hf_eq : ∀ y : α → ℝ, f y = ∑ j, c j * y j := fun y => by
    have hy : y = ∑ j : α, y j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul]; dsimp [c]; ring
  have hc_nonpos : ∀ j : α, c j ≤ 0 := fun j => by
    by_contra hpos; push Not at hpos
    let M : ℝ := (|s| + |∑ k, c k| + 1) / c j
    have hM_pos : 0 < M := div_pos (by positivity) hpos
    let y : α → ℝ := fun k => 1 + if k = j then M else 0
    have hyL : y ∈ L := fun k => by
      dsimp only [y]; split_ifs <;> linarith
    have hlt := hL_lt y hyL
    rw [hf_eq y] at hlt
    have hfy : ∑ k, c k * y k = (∑ k, c k) + M * c j := by
      have ht : ∀ k, c k * y k = c k + if k = j then c j * M else 0 := fun k => by
        dsimp only [y]; by_cases hkj : k = j
        · simp [hkj]; ring
        · simp [hkj]
      simp_rw [ht, Finset.sum_add_distrib]; simp [mul_comm]
    have hMc : M * c j = |s| + |∑ k, c k| + 1 := div_mul_cancel₀ _ hpos.ne'
    have hs1 : s ≤ |s| := le_abs_self s
    have hs2 : -(∑ k, c k) ≤ |∑ k, c k| := neg_le_abs _
    linarith
  have hs_nonneg : 0 ≤ s := by
    by_contra hneg; push Not at hneg
    let B : ℝ := |∑ k, c k| + 1
    have hB_pos : 0 < B := by positivity
    let ε : ℝ := (-s) / (2 * B)
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    have hlt := hL_lt (fun _ => ε) (fun _ => hε_pos)
    rw [hf_eq] at hlt
    have hsum : ∑ k, c k * ε = (∑ k, c k) * ε := (Finset.sum_mul _ _ _).symm
    have hlb : -B * ε ≤ (∑ k, c k) * ε :=
      mul_le_mul_of_nonneg_right (by linarith [neg_le_abs (∑ k, c k)]) hε_pos.le
    have hBe : -B * ε = s / 2 := by dsimp only [ε]; field_simp [hB_pos.ne']
    linarith
  have hS_pos : 0 < ∑ j : α, (-c j) := by
    have hnn : ∀ j, 0 ≤ -c j := fun j => neg_nonneg.mpr (hc_nonpos j)
    have hne : ∑ j : α, (-c j) ≠ 0 := by
      intro h0
      have hall : ∀ j, c j = 0 := fun j => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k).mp h0 j (Finset.mem_univ j)
        linarith
      obtain ⟨i₀⟩ := ‹Nonempty α›
      have hyK : (fun j => Q i₀ j) ∈ K :=
        ⟨Pi.single i₀ 1, fun i => by by_cases h : i = i₀ <;> simp [h], by simp,
          funext fun j => by
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro i _ hi; simp [Pi.single_eq_of_ne hi]
            · intro h; exact absurd (Finset.mem_univ i₀) h⟩
      have h1 := hL_lt (fun _ => 1) (fun _ => zero_lt_one)
      have h2 := hK_ge _ hyK
      rw [hf_eq] at h1 h2
      simp only [hall, zero_mul, Finset.sum_const_zero] at h1 h2
      linarith
    exact lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hnn j) (Ne.symm hne)
  let q : α → ℝ := fun j => (-c j) / ∑ k, (-c k)
  refine hno ⟨q, fun j => div_nonneg (neg_nonneg.mpr (hc_nonpos j)) hS_pos.le, ?_, ?_⟩
  · dsimp only [q]; rw [← Finset.sum_div, div_self hS_pos.ne']
  · intro i₀
    have hyK : (fun j => Q i₀ j) ∈ K :=
      ⟨Pi.single i₀ 1, fun i => by by_cases h : i = i₀ <;> simp [h], by simp,
        funext fun j => by
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · intro h; exact absurd (Finset.mem_univ i₀) h⟩
    have hge := hK_ge _ hyK
    rw [hf_eq] at hge
    have hrew : ∑ j, q j * Q j i₀ = (∑ j, c j * Q i₀ j) / ∑ k, (-c k) := by
      dsimp only [q]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hskew j i₀]; ring
    rw [hrew]
    exact div_nonneg (by linarith) hS_pos.le

/-- Skew-adjacency of a digraph `T`. -/
def tourSkew {V : Type*} (T : V → V → Prop) [DecidableRel T] (u v : V) : ℝ :=
  (if T u v then (1 : ℝ) else 0) - (if T v u then (1 : ℝ) else 0)

/-- Free arc of a tournament `T`: `u → v` with `N⁺(v) ⊆ N⁺(u)` (equivalently, lies in no directed 3-cycle). -/
def tourFreeArc {V : Type*} (T : V → V → Prop) (u v : V) : Prop :=
  T u v ∧ ∀ z : V, T v z → T u z

instance instDecidableRelFreeArc {V : Type*} [Fintype V] (T : V → V → Prop) [DecidableRel T] :
    DecidableRel (tourFreeArc T) := fun u v => by
  unfold tourFreeArc; infer_instance

/-- Tournament predicate: irreflexive, asymmetric, and complete on distinct pairs. -/
def IsTour {V : Type*} (T : V → V → Prop) : Prop :=
  (∀ u, ¬ T u u) ∧ (∀ u v, u ≠ v → (T u v ∧ ¬ T v u) ∨ (T v u ∧ ¬ T u v))

lemma tourSkew_skew {V : Type*} (T : V → V → Prop) [DecidableRel T] (u v : V) :
    tourSkew T u v = -tourSkew T v u := by
  unfold tourSkew; ring

lemma tourSkew_mono_of_freeArc {V : Type*} (T : V → V → Prop) [DecidableRel T]
    (hT : IsTour T) {u v : V} (huv : tourFreeArc T u v) (z : V) :
    tourSkew T v z ≤ tourSkew T u z := by
  unfold tourSkew
  by_cases hzu : z = u
  · subst hzu
    have hvu : ¬ T v z := by
      rcases hT.2 z v (fun h => hT.1 z (h ▸ huv.1)) with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact absurd huv.1 h2
    simp [hT.1 z, huv.1, hvu]
  · by_cases hzv : z = v
    · subst hzv
      have hvu : ¬ T z u := by
        rcases hT.2 u z (fun h => hT.1 u (h ▸ huv.1)) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact absurd huv.1 h2
      simp [hT.1 z, huv.1, hvu]
    · by_cases hvz : T v z
      · have huz : T u z := huv.2 z hvz
        have hnzu : ¬ T z u := by
          rcases hT.2 u z (Ne.symm hzu) with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2
          · exact absurd huz h2
        have hnzv : ¬ T z v := by
          rcases hT.2 v z (Ne.symm hzv) with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2
          · exact absurd hvz h2
        simp [hvz, huz, hnzu, hnzv]
      · have hzv_t : T z v := by
          rcases hT.2 v z (Ne.symm hzv) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hvz
          · exact h1
        by_cases huz : T u z
        · have hnzu : ¬ T z u := by
            rcases hT.2 u z (Ne.symm hzu) with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2
            · exact absurd huz h2
          simp [hvz, hzv_t, huz, hnzu]
        · have hzu_t : T z u := by
            rcases hT.2 u z (Ne.symm hzu) with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 huz
            · exact h1
          simp [hvz, hzv_t, huz, hzu_t]

/-- Every vertex in a finite acyclic strict partial order `P` with an outgoing `P`-arc reaches a `P`-minimal vertex;
    dually, every vertex with an incoming `P`-arc is reached from a `P`-maximal vertex. -/
lemma exists_minimal_below {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → Prop) [DecidableRel P]
    (hirr : ∀ x, ¬ P x x) (htrans : ∀ x y z, P x y → P y z → P x z)
    {a b : V} (hab : P a b) :
    ∃ v : V, P a v ∧ (∀ y, ¬ P v y) := by
  suffices h : ∀ (k : ℕ) (x : V), (Finset.univ.filter (fun y => P x y)).card ≤ k →
      (∃ z, P x z) → ∃ v : V, P x v ∧ (∀ y, ¬ P v y) by
    exact h (Fintype.card V) a (Finset.card_le_univ _) ⟨b, hab⟩
  intro k
  induction k with
  | zero =>
    intro x hle ⟨z, hxz⟩
    have hpos : 0 < (Finset.univ.filter (fun y => P x y)).card :=
      Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hxz⟩⟩
    omega
  | succ k ih =>
    intro x hle ⟨z, hxz⟩
    by_cases hzmin : ∀ y, ¬ P z y
    · exact ⟨z, hxz, hzmin⟩
    · push Not at hzmin
      obtain ⟨w, hzw⟩ := hzmin
      have hsub : Finset.univ.filter (fun y => P z y) ⊂ Finset.univ.filter (fun y => P x y) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hxz⟩,
            fun hz => hirr z (Finset.mem_filter.mp hz).2⟩
        · intro y hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, htrans x z y hxz (Finset.mem_filter.mp hy).2⟩
      have hcard : (Finset.univ.filter (fun y => P z y)).card ≤ k := by
        have := Finset.card_lt_card hsub; omega
      obtain ⟨v, hzv, hvmin⟩ := ih z hcard ⟨w, hzw⟩
      exact ⟨v, htrans x z v hxz hzv, hvmin⟩

lemma exists_maximal_above {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → Prop) [DecidableRel P]
    (hirr : ∀ x, ¬ P x x) (htrans : ∀ x y z, P x y → P y z → P x z)
    {a b : V} (hab : P a b) :
    ∃ u : V, P u b ∧ (∀ x, ¬ P x u) :=
  exists_minimal_below (fun x y => P y x) hirr (fun _ _ _ h1 h2 => htrans _ _ _ h2 h1) hab

/-- **Theorem B (`FARKAS-PAIR`):**
    For any finite tournament `T`, any nonempty irreflexive transitive sub-poset `P ⊆ tourFreeArc T`,
    and any `w ≥ 0`, there exists an extremal pair `(u, v) ∈ P` (`d_P⁻(u) = 0`, `d_P⁺(v) = 0`)
    satisfying `h_{T, w}(u) - h_{T, w}(v) ≥ ∑_{x : P u x} w x + ∑_{y : P y v} w y`! -/
theorem farkas_pair {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → V → Prop) [DecidableRel T] (hT : IsTour T)
    (P : V → V → Prop) [DecidableRel P]
    (hP_sub : ∀ u v, P u v → tourFreeArc T u v)
    (hP_trans : ∀ x y z, P x y → P y z → P x z)
    (hP_ne : ∃ a b : V, P a b)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ u v : V, P u v ∧ (∀ x, ¬ P x u) ∧ (∀ y, ¬ P v y) ∧
      (∑ z : V, tourSkew T u z * w z) - (∑ z : V, tourSkew T v z * w z) ≥
        (∑ x : V, if P u x then w x else 0) + (∑ y : V, if P y v then w y else 0) := by
  have hP_irr : ∀ x, ¬ P x x := fun x h => hT.1 x (hP_sub x x h).1
  have hP_asym : ∀ x y, P x y → ¬ P y x := fun x y hxy hyx => hP_irr x (hP_trans x y x hxy hyx)
  let isU : V → Prop := fun u => (∃ v, P u v) ∧ (∀ x, ¬ P x u)
  let isW : V → Prop := fun v => (∃ u, P u v) ∧ (∀ y, ¬ P v y)
  let E : Finset (V × V) := Finset.univ.filter (fun p => isU p.1 ∧ isW p.2 ∧ P p.1 p.2)
  have hE_ne : E.Nonempty := by
    obtain ⟨a, b, hab⟩ := hP_ne
    obtain ⟨u, hub, humax⟩ := exists_maximal_above P hP_irr hP_trans hab
    obtain ⟨v, huv, hvmin⟩ := exists_minimal_below P hP_irr hP_trans hub
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨v, huv⟩, humax⟩, ⟨⟨u, huv⟩, hvmin⟩, huv⟩⟩
  have : Nonempty {p : V × V // p ∈ E} := ⟨⟨hE_ne.choose, hE_ne.choose_spec⟩⟩
  let Q1 : {p : V × V // p ∈ E} → {p : V × V // p ∈ E} → ℝ :=
    fun e1 e2 => tourSkew T e1.1.1 e2.1.1 - tourSkew T e1.1.2 e2.1.2
  have hQ1_skew : ∀ e1 e2, Q1 e1 e2 = -Q1 e2 e1 := fun e1 e2 => by
    dsimp only [Q1]; rw [tourSkew_skew T e1.1.1 e2.1.1, tourSkew_skew T e1.1.2 e2.1.2]; ring
  obtain ⟨π, hπ_nn, hπ_sum, hπ_ge⟩ := skew_minimax Q1 hQ1_skew
  let piE : V × V → ℝ := fun p => if hp : p ∈ E then π ⟨p, hp⟩ else 0
  have hpiE_nn : ∀ p, 0 ≤ piE p := fun p => by dsimp [piE]; split_ifs with h; exact hπ_nn _; rfl
  have hpiE_sum : ∑ p ∈ E, piE p = 1 := by
    have : ∑ p ∈ E, piE p = ∑ e : {p : V × V // p ∈ E}, π e := by
      rw [← Finset.sum_coe_sort E]
      refine Finset.sum_congr rfl fun e _ => by simp [piE, e.2]
    rw [this, hπ_sum]
  have hpiE_ge : ∀ u0 v0, (u0, v0) ∈ E →
      0 ≤ ∑ p ∈ E, piE p * (tourSkew T p.1 u0 - tourSkew T p.2 v0) := fun u0 v0 hmem => by
    have h := hπ_ge ⟨(u0, v0), hmem⟩
    have heq : ∑ p ∈ E, piE p * (tourSkew T p.1 u0 - tourSkew T p.2 v0) =
        ∑ e : {p : V × V // p ∈ E}, π e * Q1 e ⟨(u0, v0), hmem⟩ := by
      rw [← Finset.sum_coe_sort E]
      refine Finset.sum_congr rfl fun e _ => by simp [piE, e.2, Q1]
    rw [heq]; exact h
  let Uset : Finset V := Finset.univ.filter isU
  let Wset : Finset V := Finset.univ.filter isW
  let pu : V → ℝ := fun u => ∑ p ∈ E, if p.1 = u then piE p else 0
  let qv : V → ℝ := fun v => ∑ p ∈ E, if p.2 = v then piE p else 0
  have hpu_nn : ∀ u, 0 ≤ pu u := fun u => Finset.sum_nonneg fun p _ => by split_ifs; exact hpiE_nn p; rfl
  have hqv_nn : ∀ v, 0 ≤ qv v := fun v => Finset.sum_nonneg fun p _ => by split_ifs; exact hpiE_nn p; rfl
  have hsum_U : ∀ f : V → ℝ, ∑ p ∈ E, piE p * f p.1 = ∑ u ∈ Uset, pu u * f u := fun f => by
    have h1 : ∑ u ∈ Uset, pu u * f u = ∑ p ∈ E, ∑ u ∈ Uset, if p.1 = u then piE p * f u else 0 := by
      simp_rw [pu, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [h1]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpU : p.1 ∈ Uset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro u _ hne; simp [hne.symm]
    · intro h; exact absurd hpU h
  have hsum_W : ∀ f : V → ℝ, ∑ p ∈ E, piE p * f p.2 = ∑ v ∈ Wset, qv v * f v := fun f => by
    have h1 : ∑ v ∈ Wset, qv v * f v = ∑ p ∈ E, ∑ v ∈ Wset, if p.2 = v then piE p * f v else 0 := by
      simp_rw [qv, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [h1]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpW : p.2 ∈ Wset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2.1⟩
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro v _ hne; simp [hne.symm]
    · intro h; exact absurd hpW h
  have hQ1_marg : ∀ u0 v0, (u0, v0) ∈ E →
      0 ≤ (∑ u ∈ Uset, pu u * tourSkew T u u0) - (∑ v ∈ Wset, qv v * tourSkew T v v0) := fun u0 v0 hmem => by
    have h := hpiE_ge u0 v0 hmem
    simp_rw [mul_sub, Finset.sum_sub_distrib] at h
    rw [hsum_U (fun u => tourSkew T u u0), hsum_W (fun v => tourSkew T v v0)] at h
    exact h
  -- Skew-averaging helpers on nonempty subsets of Uset / Wset:
  have hex_v0 : ∀ (D : Finset V), D.Nonempty → ∃ v0 ∈ D, 0 ≤ ∑ v ∈ D, qv v * tourSkew T v v0 := by
    intro D hD
    by_cases hsum0 : ∑ v ∈ D, qv v = 0
    · obtain ⟨v0, hv0⟩ := hD
      refine ⟨v0, hv0, ?_⟩
      have hall : ∀ v ∈ D, qv v = 0 := fun v hv =>
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hqv_nn x).mp hsum0 v hv
      rw [Finset.sum_eq_zero fun v hv => by rw [hall v hv, zero_mul]]
    · by_contra hall; push Not at hall
      have hsum_pos : 0 < ∑ v ∈ D, qv v :=
        lt_of_le_of_ne (Finset.sum_nonneg fun v _ => hqv_nn v) (Ne.symm hsum0)
      have hex_pos : ∃ v1 ∈ D, 0 < qv v1 := by
        by_contra h0; push Not at h0
        have : ∑ v ∈ D, qv v ≤ 0 := Finset.sum_nonpos h0
        linarith
      obtain ⟨v1, hv1, hqv1⟩ := hex_pos
      have hneg : ∑ v0 ∈ D, qv v0 * (∑ v ∈ D, qv v * tourSkew T v v0) < 0 :=
        (Finset.sum_lt_sum (fun v0 hv0 => mul_nonpos_of_nonneg_of_nonpos (hqv_nn v0) (hall v0 hv0).le)
          ⟨v1, hv1, mul_neg_of_pos_of_neg hqv1 (hall v1 hv1)⟩).trans_eq (by simp)
      have hzero : ∑ v0 ∈ D, qv v0 * (∑ v ∈ D, qv v * tourSkew T v v0) = 0 := by
        have hswap : ∑ v0 ∈ D, qv v0 * (∑ v ∈ D, qv v * tourSkew T v v0) =
            -(∑ v0 ∈ D, qv v0 * (∑ v ∈ D, qv v * tourSkew T v v0)) := by
          simp_rw [Finset.mul_sum]
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => by rw [tourSkew_skew T a b]; ring
        linarith
      linarith
  have hex_u0 : ∀ (A : Finset V), A.Nonempty → ∃ u0 ∈ A, ∑ u ∈ A, pu u * tourSkew T u u0 ≤ 0 := by
    intro A hA
    by_cases hsum0 : ∑ u ∈ A, pu u = 0
    · obtain ⟨u0, hu0⟩ := hA
      refine ⟨u0, hu0, ?_⟩
      have hall : ∀ u ∈ A, pu u = 0 := fun u hu =>
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hpu_nn x).mp hsum0 u hu
      rw [Finset.sum_eq_zero fun u hu => by rw [hall u hu, zero_mul]]
    · by_contra hall; push Not at hall
      have hsum_pos : 0 < ∑ u ∈ A, pu u :=
        lt_of_le_of_ne (Finset.sum_nonneg fun u _ => hpu_nn u) (Ne.symm hsum0)
      have hex_pos : ∃ u1 ∈ A, 0 < pu u1 := by
        by_contra h0; push Not at h0
        have : ∑ u ∈ A, pu u ≤ 0 := Finset.sum_nonpos h0
        linarith
      obtain ⟨u1, hu1, hpu1⟩ := hex_pos
      have hpos : 0 < ∑ u0 ∈ A, pu u0 * (∑ u ∈ A, pu u * tourSkew T u u0) :=
        (Finset.sum_lt_sum (fun u0 hu0 => mul_nonneg (hpu_nn u0) (hall u0 hu0).le)
          ⟨u1, hu1, mul_pos hpu1 (hall u1 hu1)⟩).trans_eq' (by simp)
      have hzero : ∑ u0 ∈ A, pu u0 * (∑ u ∈ A, pu u * tourSkew T u u0) = 0 := by
        have hswap : ∑ u0 ∈ A, pu u0 * (∑ u ∈ A, pu u * tourSkew T u u0) =
            -(∑ u0 ∈ A, pu u0 * (∑ u ∈ A, pu u * tourSkew T u u0)) := by
          simp_rw [Finset.mul_sum]
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => by rw [tourSkew_skew T a b]; ring
        linarith
      linarith
  -- Pointwise kernel `K(z) ≥ 0` for EVERY `z : V`!
  let S_CP : V → V → ℝ := fun x y => if P x y ∨ P y x then 0 else tourSkew T x y
  have hKz : ∀ z : V, 0 ≤ ∑ p ∈ E, piE p * (S_CP p.1 z - S_CP p.2 z) := by
    intro z
    let Uz : Finset V := Uset.filter (fun u => P u z)
    let Dz : Finset V := Wset.filter (fun v => P z v)
    have hK_eq : ∑ p ∈ E, piE p * (S_CP p.1 z - S_CP p.2 z) =
        (∑ u ∈ Uset \ Uz, pu u * tourSkew T u z) - (∑ v ∈ Wset \ Dz, qv v * tourSkew T v z) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsum_U (fun u => S_CP u z), hsum_W (fun v => S_CP v z)]
      congr 1
      · rw [Finset.sum_sdiff_eq_sub (Finset.filter_subset _ _)]
        have hU1 : ∑ u ∈ Uset, pu u * S_CP u z = ∑ u ∈ Uset, if P u z then 0 else pu u * tourSkew T u z := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hno : ¬ P z u := (Finset.mem_filter.mp hu).2.2 z
          dsimp only [S_CP]; by_cases h : P u z <;> simp [h, hno]
        rw [hU1, ← Finset.sum_filter_not_add_sum_filter Uset (fun u => P u z)]
        have hfilt : Uset.filter (fun u => ¬ P u z) = Uset \ Uz := by ext u; simp [Uz]; tauto
        have hsum_add := Finset.sum_sdiff (Finset.filter_subset (fun u => P u z) Uset)
          (f := fun u => pu u * tourSkew T u z)
        have h0 : ∑ u ∈ Uset.filter (fun u => P u z), (if P u z then (0 : ℝ) else pu u * tourSkew T u z) = 0 :=
          Finset.sum_eq_zero fun u hu => by simp [(Finset.mem_filter.mp hu).2]
        have h1 : ∑ u ∈ Uset.filter (fun u => ¬ P u z), (if P u z then (0 : ℝ) else pu u * tourSkew T u z) =
            ∑ u ∈ Uset \ Uz, pu u * tourSkew T u z := by
          rw [hfilt]; refine Finset.sum_congr rfl fun u hu => by
            have hnp : ¬ P u z := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, h⟩)
            simp [hnp]
        rw [h0, h1, add_zero]; linarith
      · rw [Finset.sum_sdiff_eq_sub (Finset.filter_subset _ _)]
        have hW1 : ∑ v ∈ Wset, qv v * S_CP v z = ∑ v ∈ Wset, if P z v then 0 else qv v * tourSkew T v z := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hno : ¬ P v z := (Finset.mem_filter.mp hv).2.2 z
          dsimp only [S_CP]; by_cases h : P z v <;> simp [h, hno]
        rw [hW1, ← Finset.sum_filter_not_add_sum_filter Wset (fun v => P z v)]
        have hfilt : Wset.filter (fun v => ¬ P z v) = Wset \ Dz := by ext v; simp [Dz]; tauto
        have hsum_add := Finset.sum_sdiff (Finset.filter_subset (fun v => P z v) Wset)
          (f := fun v => qv v * tourSkew T v z)
        have h0 : ∑ v ∈ Wset.filter (fun v => P z v), (if P z v then (0 : ℝ) else qv v * tourSkew T v z) = 0 :=
          Finset.sum_eq_zero fun v hv => by simp [(Finset.mem_filter.mp hv).2]
        have h1 : ∑ v ∈ Wset.filter (fun v => ¬ P z v), (if P z v then (0 : ℝ) else qv v * tourSkew T v z) =
            ∑ v ∈ Wset \ Dz, qv v * tourSkew T v z := by
          rw [hfilt]; refine Finset.sum_congr rfl fun v hv => by
            have hnp : ¬ P z v := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, h⟩)
            simp [hnp]
        rw [h0, h1, add_zero]; linarith
    -- Case split on Uz, Dz empty/nonempty:
    by_cases hUz : Uz.Nonempty
    · by_cases hDz : Dz.Nonempty
      · -- Case 4: both nonempty
        obtain ⟨u0, hu0, hu0_le⟩ := hex_u0 Uz hUz
        obtain ⟨v0, hv0, hv0_ge⟩ := hex_v0 Dz hDz
        have hu0_mem : u0 ∈ Uset ∧ P u0 z := Finset.mem_filter.mp hu0
        have hv0_mem : v0 ∈ Wset ∧ P z v0 := Finset.mem_filter.mp hv0
        have he_mem : (u0, v0) ∈ E := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu0_mem.1).2,
           (Finset.mem_filter.mp hv0_mem.1).2, hP_trans u0 z v0 hu0_mem.2 hv0_mem.2⟩
        have hU_lb : ∑ u ∈ Uset \ Uz, pu u * tourSkew T u u0 ≤ ∑ u ∈ Uset \ Uz, pu u * tourSkew T u z :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (by
            have h := tourSkew_mono_of_freeArc T hT (hP_sub u0 z hu0_mem.2) u
            rw [tourSkew_skew T u0 u, tourSkew_skew T z u] at h; linarith) (hpu_nn u)
        have hW_ub : ∑ v ∈ Wset \ Dz, qv v * tourSkew T v z ≤ ∑ v ∈ Wset \ Dz, qv v * tourSkew T v v0 :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by
            have h := tourSkew_mono_of_freeArc T hT (hP_sub z v0 hv0_mem.2) v
            rw [tourSkew_skew T z v, tourSkew_skew T v0 v] at h; linarith) (hqv_nn v)
        have hU_sp := Finset.sum_sdiff (Finset.filter_subset (fun u => P u z) Uset)
          (f := fun u => pu u * tourSkew T u u0)
        have hW_sp := Finset.sum_sdiff (Finset.filter_subset (fun v => P z v) Wset)
          (f := fun v => qv v * tourSkew T v v0)
        have hq1 := hQ1_marg u0 v0 he_mem
        rw [hK_eq]; linarith
      · -- Case 3: Uz nonempty, Dz empty ⇒ z ∈ Wset!
        rw [Finset.not_nonempty_iff_eq_empty] at hDz
        obtain ⟨u0, hu0, hu0_le⟩ := hex_u0 Uz hUz
        have hu0_mem : u0 ∈ Uset ∧ P u0 z := Finset.mem_filter.mp hu0
        have hzW : isW z := ⟨⟨u0, hu0_mem.2⟩, fun y hzy => by
          obtain ⟨v, hzv, hvmin⟩ := exists_minimal_below P hP_irr hP_trans hzy
          have hvDz : v ∈ Dz := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨z, hzv⟩, hvmin⟩⟩, hzv⟩
          rw [hDz] at hvDz; exact Finset.notMem_empty v hvDz⟩
        have he_mem : (u0, z) ∈ E := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu0_mem.1).2, hzW, hu0_mem.2⟩
        have hU_lb : ∑ u ∈ Uset \ Uz, pu u * tourSkew T u u0 ≤ ∑ u ∈ Uset \ Uz, pu u * tourSkew T u z :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (by
            have h := tourSkew_mono_of_freeArc T hT (hP_sub u0 z hu0_mem.2) u
            rw [tourSkew_skew T u0 u, tourSkew_skew T z u] at h; linarith) (hpu_nn u)
        have hU_sp := Finset.sum_sdiff (Finset.filter_subset (fun u => P u z) Uset)
          (f := fun u => pu u * tourSkew T u u0)
        have hq1 := hQ1_marg u0 z he_mem
        rw [hK_eq, hDz, Finset.sdiff_empty]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hUz
      by_cases hDz : Dz.Nonempty
      · -- Case 2: Uz empty, Dz nonempty ⇒ z ∈ Uset!
        obtain ⟨v0, hv0, hv0_ge⟩ := hex_v0 Dz hDz
        have hv0_mem : v0 ∈ Wset ∧ P z v0 := Finset.mem_filter.mp hv0
        have hzU : isU z := ⟨⟨v0, hv0_mem.2⟩, fun x hxz => by
          obtain ⟨u, huz, humax⟩ := exists_maximal_above P hP_irr hP_trans hxz
          have huUz : u ∈ Uz := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨z, huz⟩, humax⟩⟩, huz⟩
          rw [hUz] at huUz; exact Finset.notMem_empty u huUz⟩
        have he_mem : (z, v0) ∈ E := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hzU, (Finset.mem_filter.mp hv0_mem.1).2, hv0_mem.2⟩
        have hW_ub : ∑ v ∈ Wset \ Dz, qv v * tourSkew T v z ≤ ∑ v ∈ Wset \ Dz, qv v * tourSkew T v v0 :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by
            have h := tourSkew_mono_of_freeArc T hT (hP_sub z v0 hv0_mem.2) v
            rw [tourSkew_skew T z v, tourSkew_skew T v0 v] at h; linarith) (hqv_nn v)
        have hW_sp := Finset.sum_sdiff (Finset.filter_subset (fun v => P z v) Wset)
          (f := fun v => qv v * tourSkew T v v0)
        have hq1 := hQ1_marg z v0 he_mem
        rw [hK_eq, hUz, Finset.sdiff_empty]; linarith
      · -- Case 1: both empty!
        rw [Finset.not_nonempty_iff_eq_empty] at hDz
        have hK1 : ∑ p ∈ E, piE p * (S_CP p.1 z - S_CP p.2 z) =
            ∑ p ∈ E, piE p * (tourSkew T p.1 z - tourSkew T p.2 z) := by
          rw [hK_eq, hUz, hDz, Finset.sdiff_empty, Finset.sdiff_empty]
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          rw [hsum_U (fun u => tourSkew T u z), hsum_W (fun v => tourSkew T v z)]
        rw [hK1]
        exact Finset.sum_nonneg fun p hp =>
          mul_nonneg (hpiE_nn p) (sub_nonneg.mpr (tourSkew_mono_of_freeArc T hT
            (hP_sub p.1 p.2 (Finset.mem_filter.mp hp).2.2.2) z))
  -- Dot `K(z) ≥ 0` with `w ≥ 0` to extract `(u, v) ∈ E`!
  have havg : 0 ≤ ∑ p ∈ E, piE p *
      ((∑ z : V, S_CP p.1 z * w z) - (∑ z : V, S_CP p.2 z * w z)) := by
    have hswap : ∑ p ∈ E, piE p * ((∑ z : V, S_CP p.1 z * w z) - (∑ z : V, S_CP p.2 z * w z)) =
        ∑ z : V, w z * (∑ p ∈ E, piE p * (S_CP p.1 z - S_CP p.2 z)) := by
      have h1 : ∀ p ∈ E, piE p * ((∑ z : V, S_CP p.1 z * w z) - (∑ z : V, S_CP p.2 z * w z)) =
          ∑ z : V, w z * (piE p * (S_CP p.1 z - S_CP p.2 z)) := fun p _ => by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hw z) (hKz z)
  have hex_pair : ∃ p ∈ E, 0 ≤ (∑ z : V, S_CP p.1 z * w z) - (∑ z : V, S_CP p.2 z * w z) := by
    by_contra hall; push Not at hall
    have hneg : ∑ p ∈ E, piE p * ((∑ z : V, S_CP p.1 z * w z) - (∑ z : V, S_CP p.2 z * w z)) < 0 := by
      have hex_pos : ∃ p1 ∈ E, 0 < piE p1 := by
        by_contra h0; push Not at h0
        have : ∑ p ∈ E, piE p ≤ 0 := Finset.sum_nonpos h0
        linarith [hpiE_sum]
      obtain ⟨p1, hp1, hpi1⟩ := hex_pos
      exact (Finset.sum_lt_sum (fun p hp => mul_nonpos_of_nonneg_of_nonpos (hpiE_nn p) (hall p hp).le)
        ⟨p1, hp1, mul_neg_of_pos_of_neg hpi1 (hall p1 hp1)⟩).trans_eq (by simp)
    linarith
  obtain ⟨⟨u, v⟩, huvE, huv_ge⟩ := hex_pair
  have hmem := (Finset.mem_filter.mp huvE).2
  refine ⟨u, v, hmem.2.2, hmem.1.2, hmem.2.1.2, ?_⟩
  have hu_eq : ∑ z : V, tourSkew T u z * w z =
      (∑ z : V, S_CP u z * w z) + (∑ x : V, if P u x then w x else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hno : ¬ P z u := hmem.1.2 z
    dsimp only [S_CP]
    by_cases h : P u z
    · have hTuz : T u z := (hP_sub u z h).1
      have hTnzu : ¬ T z u := by
        rcases hT.2 u z (fun heq => hT.1 u (heq ▸ hTuz)) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact absurd hTuz h2
      simp [h, hno, tourSkew, hTuz, hTnzu]
    · simp [h, hno]
  have hv_eq : ∑ z : V, tourSkew T v z * w z =
      (∑ z : V, S_CP v z * w z) - (∑ y : V, if P y v then w y else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hno : ¬ P v z := hmem.2.1.2 z
    dsimp only [S_CP]
    by_cases h : P z v
    · have hTzv : T z v := (hP_sub z v h).1
      have hTnvz : ¬ T v z := by
        rcases hT.2 z v (fun heq => hT.1 z (heq ▸ hTzv)) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact absurd hTzv h2
      simp [h, hno, tourSkew, hTzv, hTnvz]
    · simp [h, hno]
  linarith

/-- **Theorem C1 (`FLOW-F` — Direct Weighted Support-Induction, ZERO Blowups!):**
    For EVERY finite tournament `T`, EVERY `w ≥ 0`, EVERY irreflexive transitive `P ⊆ tourFreeArc T`,
    and EVERY `P`-monotone `z : V → ℝ` (`P a b → z b ≤ z a`):
    `∑ x, w x * |h_{T, w} x + z x| ≥ ∑ a, ∑ b, if P a b then w a * w b else 0`! -/
theorem weighted_flow_F {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → V → Prop) [DecidableRel T] (hT : IsTour T)
    (P : V → V → Prop) [DecidableRel P]
    (hP_sub : ∀ u v, P u v → tourFreeArc T u v)
    (hP_trans : ∀ x y z, P x y → P y z → P x z) :
    ∀ (k : ℕ) (w : V → ℝ) (z : V → ℝ),
      (∀ x, 0 ≤ w x) →
      (Finset.univ.filter (fun x => 0 < w x)).card ≤ k →
      (∀ a b, P a b → z b ≤ z a) →
      (∑ a : V, ∑ b : V, if P a b then w a * w b else 0) ≤
        ∑ x : V, w x * |(∑ y : V, tourSkew T x y * w y) + z x| := by
  intro k
  induction k with
  | zero =>
    intro w z hw hcard _
    have hw0 : ∀ x, w x = 0 := fun x => by
      by_contra hne
      have hpos : 0 < w x := lt_of_le_of_ne (hw x) (Ne.symm hne)
      have hpos_card : 0 < (Finset.univ.filter (fun y => 0 < w y)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩⟩
      omega
    simp [hw0]
  | succ k ih =>
    intro w z hw hcard hz_mono
    let Ps : V → V → Prop := fun a b => P a b ∧ 0 < w a ∧ 0 < w b
    by_cases hPs_ne : ∃ a b : V, Ps a b
    · have hPs_sub : ∀ u v, Ps u v → tourFreeArc T u v := fun u v h => hP_sub u v h.1
      have hPs_trans : ∀ x y a, Ps x y → Ps y a → Ps x a := fun x y a h1 h2 =>
        ⟨hP_trans x y a h1.1 h2.1, h1.2.1, h2.2.2⟩
      obtain ⟨u, v, huvPs, humax, hvmin, hdiff⟩ := farkas_pair T hT Ps hPs_sub hPs_trans hPs_ne w hw
      have hwu_pos : 0 < w u := huvPs.2.1
      have hwv_pos : 0 < w v := huvPs.2.2
      have huv_ne : u ≠ v := fun heq => hT.1 u (heq ▸ (hP_sub u v huvPs.1).1)
      let δ : ℝ := min (w u) (w v)
      have hδ_pos : 0 < δ := lt_min hwu_pos hwv_pos
      let w' : V → ℝ := fun x => w x - (if x = u then δ else 0) - (if x = v then δ else 0)
      let z' : V → ℝ := fun x => z x + δ * (tourSkew T x u + tourSkew T x v)
      have hw'_nn : ∀ x, 0 ≤ w' x := fun x => by
        dsimp only [w', δ]
        by_cases hxu : x = u
        · subst hxu; simp [huv_ne]
        · by_cases hxv : x = v
          · subst hxv; simp [huv_ne.symm]
          · simp [hxu, hxv, hw x]
      have hcard' : (Finset.univ.filter (fun x => 0 < w' x)).card ≤ k := by
        have hsub : Finset.univ.filter (fun x => 0 < w' x) ⊆ Finset.univ.filter (fun x => 0 < w x) := by
          intro x hx; rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ x, ?_⟩
          have hle : w' x ≤ w x := by
            dsimp only [w']; split_ifs <;> linarith
          linarith [hx.2]
        have hssub : Finset.univ.filter (fun x => 0 < w' x) ⊂ Finset.univ.filter (fun x => 0 < w x) := by
          rw [Finset.ssubset_iff_of_subset hsub]
          rcases le_total (w u) (w v) with hle | hle
          · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hwu_pos⟩, fun hu => ?_⟩
            have h1 := (Finset.mem_filter.mp hu).2
            have : w' u = 0 := by dsimp [w', δ]; simp [huv_ne, min_eq_left hle]
            linarith
          · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hwv_pos⟩, fun hv => ?_⟩
            have h1 := (Finset.mem_filter.mp hv).2
            have : w' v = 0 := by dsimp [w', δ]; simp [huv_ne.symm, min_eq_right hle]
            linarith
        have := Finset.card_lt_card hssub; omega
      have hz'_mono : ∀ a b, P a b → z' b ≤ z' a := fun a b hab => by
        dsimp only [z']
        have h1 := hz_mono a b hab
        have h2 := tourSkew_mono_of_freeArc T hT (hP_sub a b hab) u
        have h3 := tourSkew_mono_of_freeArc T hT (hP_sub a b hab) v
        nlinarith
      have hih := ih w' z' hw'_nn hcard' hz'_mono
      -- Exact invariance `h_{w'}(x) + z'(x) = h_w(x) + z(x)`!
      have hinv : ∀ x : V, (∑ y : V, tourSkew T x y * w' y) + z' x =
          (∑ y : V, tourSkew T x y * w y) + z x := fun x => by
        have hsum : ∑ y : V, tourSkew T x y * w' y =
            (∑ y : V, tourSkew T x y * w y) - δ * tourSkew T x u - δ * tourSkew T x v := by
          have ht : ∀ y : V, tourSkew T x y * w' y =
              tourSkew T x y * w y - (if y = u then δ * tourSkew T x u else 0) -
              (if y = v then δ * tourSkew T x v else 0) := fun y => by
            dsimp only [w']; by_cases hyu : y = u
            · subst hyu; simp [huv_ne]; ring
            · by_cases hyv : y = v
              · subst hyv; simp [huv_ne.symm]; ring
              · simp [hyu, hyv]
          simp_rw [ht, Finset.sum_sub_distrib]; simp
        rw [hsum]; dsimp only [z']; ring
      simp_rw [hinv] at hih
      -- LHS drop: `δ * (|h_w u + z u| + |h_w v + z v|)`!
      have hlhs_diff : (∑ x : V, w x * |(∑ y : V, tourSkew T x y * w y) + z x|) -
          (∑ x : V, w' x * |(∑ y : V, tourSkew T x y * w y) + z x|) =
          δ * (|(∑ y : V, tourSkew T u y * w y) + z u| + |(∑ y : V, tourSkew T v y * w y) + z v|) := by
        rw [← Finset.sum_sub_distrib]
        have ht : ∀ x : V, w x * |(∑ y : V, tourSkew T x y * w y) + z x| -
            w' x * |(∑ y : V, tourSkew T x y * w y) + z x| =
            (if x = u then δ * |(∑ y : V, tourSkew T u y * w y) + z u| else 0) +
            (if x = v then δ * |(∑ y : V, tourSkew T v y * w y) + z v| else 0) := fun x => by
          dsimp only [w']
          by_cases hxu : x = u
          · subst hxu; simp [huv_ne]; ring
          · by_cases hxv : x = v
            · subst hxv; simp [huv_ne.symm]; ring
            · simp [hxu, hxv]
        simp_rw [ht, Finset.sum_add_distrib]; simp; ring
      -- RHS drop: `δ * (∑_{Ps u x} w x + ∑_{Ps y v} w y) - δ²`!
      have hrhs_diff : (∑ a : V, ∑ b : V, if P a b then w a * w b else 0) -
          (∑ a : V, ∑ b : V, if P a b then w' a * w' b else 0) =
          δ * ((∑ x : V, if Ps u x then w x else 0) + (∑ y : V, if Ps y v then w y else 0)) - δ ^ 2 := by
        have hP_to_Ps : ∀ a b : V, (if P a b then w a * w b else 0) - (if P a b then w' a * w' b else 0) =
            (if a = u ∧ Ps u b then δ * w b else 0) +
            (if b = v ∧ Ps a v then δ * w a else 0) -
            (if a = u ∧ b = v then δ ^ 2 else 0) := fun a b => by
          by_cases hab : P a b
          · by_cases hau : a = u
            · by_cases hbv : b = v
              · rw [hau, hbv]; dsimp only [w']; simp [huvPs.1, huvPs, huv_ne, huv_ne.symm]; ring
              · have hnbu : b ≠ u := fun h => by rw [hau, h] at hab; exact hT.1 u (hP_sub u u hab).1
                by_cases hwb : 0 < w b
                · have hPs_ub : Ps u b := ⟨hau ▸ hab, hwu_pos, hwb⟩
                  rw [hau]; dsimp only [w']; simp [hPs_ub.1, hPs_ub, hbv, hnbu, huv_ne]; ring
                · have hwb0 : w b = 0 := le_antisymm (not_lt.mp hwb) (hw b)
                  have hwb'0 : w' b = 0 := by dsimp [w']; simp [hbv, hnbu, hwb0]
                  have hnPs : ¬ Ps u b := fun h => hwb h.2.2
                  rw [hau]; simp [hau ▸ hab, hbv, hnPs, hwb0, hwb'0]
            · by_cases hbv : b = v
              · have hnav : a ≠ v := fun h => by rw [hbv, h] at hab; exact hT.1 v (hP_sub v v hab).1
                by_cases hwa : 0 < w a
                · have hPs_av : Ps a v := ⟨hbv ▸ hab, hwa, hwv_pos⟩
                  rw [hbv]; dsimp only [w']; simp [hPs_av.1, hPs_av, hau, hnav, huv_ne.symm]; ring
                · have hwa0 : w a = 0 := le_antisymm (not_lt.mp hwa) (hw a)
                  have hwa'0 : w' a = 0 := by dsimp [w']; simp [hau, hnav, hwa0]
                  have hnPs : ¬ Ps a v := fun h => hwa h.2.1
                  rw [hbv]; simp [hbv ▸ hab, hau, hnPs, hwa0, hwa'0]
              · by_cases hwa : 0 < w a
                · by_cases hwb : 0 < w b
                  · have hPs_ab : Ps a b := ⟨hab, hwa, hwb⟩
                    have hnav : a ≠ v := fun h => hvmin b (h ▸ hPs_ab)
                    have hnbu : b ≠ u := fun h => humax a (h ▸ hPs_ab)
                    dsimp only [w']; simp [hab, hau, hbv, hnav, hnbu]
                  · have hwb0 : w b = 0 := le_antisymm (not_lt.mp hwb) (hw b)
                    have hnbu : b ≠ u := fun h => by subst h; linarith
                    have hwb'0 : w' b = 0 := by dsimp [w']; simp [hnbu, hbv, hwb0]
                    simp [hab, hau, hbv, hwb0, hwb'0]
                · have hwa0 : w a = 0 := le_antisymm (not_lt.mp hwa) (hw a)
                  have hnav : a ≠ v := fun h => by subst h; linarith
                  have hwa'0 : w' a = 0 := by dsimp [w']; simp [hau, hnav, hwa0]
                  simp [hab, hau, hbv, hwa0, hwa'0]
          · have hn1 : ¬ (a = u ∧ Ps u b) := fun ⟨h1, h2⟩ => hab (h1 ▸ h2.1)
            have hn2 : ¬ (b = v ∧ Ps a v) := fun ⟨h1, h2⟩ => hab (h1 ▸ h2.1)
            have hn3 : ¬ (a = u ∧ b = v) := fun ⟨h1, h2⟩ => hab (h1 ▸ h2 ▸ huvPs.1)
            simp [hab, hn1, hn2, hn3]
        rw [← Finset.sum_sub_distrib]
        have h1 : ∑ a : V, ((∑ b : V, if P a b then w a * w b else 0) -
            (∑ b : V, if P a b then w' a * w' b else 0)) =
            ∑ a : V, ∑ b : V, ((if a = u ∧ Ps u b then δ * w b else 0) +
              (if b = v ∧ Ps a v then δ * w a else 0) - (if a = u ∧ b = v then δ ^ 2 else 0)) := by
          refine Finset.sum_congr rfl fun a _ => by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => hP_to_Ps a b
        rw [h1]
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hS1 : ∑ a : V, ∑ b : V, (if a = u ∧ Ps u b then δ * w b else 0) =
            δ * ∑ b : V, if Ps u b then w b else 0 := by
          rw [Finset.sum_eq_single u]
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by by_cases h : Ps u b <;> simp [h]
          · intro a _ hau; exact Finset.sum_eq_zero fun b _ => by simp [hau]
          · intro h; exact absurd (Finset.mem_univ u) h
        have hS2 : ∑ a : V, ∑ b : V, (if b = v ∧ Ps a v then δ * w a else 0) =
            δ * ∑ a : V, if Ps a v then w a else 0 := by
          rw [Finset.sum_comm, Finset.sum_eq_single v]
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by by_cases h : Ps a v <;> simp [h]
          · intro b _ hbv; exact Finset.sum_eq_zero fun a _ => by simp [hbv]
          · intro h; exact absurd (Finset.mem_univ v) h
        have hS3 : ∑ a : V, ∑ b : V, (if a = u ∧ b = v then δ ^ 2 else 0) = δ ^ 2 := by
          rw [Finset.sum_eq_single u]
          · rw [Finset.sum_eq_single v]; simp; intro b _ hbv; simp [hbv]; intro h; exact absurd (Finset.mem_univ v) h
          · intro a _ hau; exact Finset.sum_eq_zero fun b _ => by simp [hau]
          · intro h; exact absurd (Finset.mem_univ u) h
        rw [hS1, hS2, hS3]; ring
      -- Combine triangle inequality + `hdiff` + `hz_mono`!
      have htri : (∑ y : V, tourSkew T u y * w y) - (∑ y : V, tourSkew T v y * w y) ≤
          |(∑ y : V, tourSkew T u y * w y) + z u| + |(∑ y : V, tourSkew T v y * w y) + z v| := by
        have h1 : (∑ y : V, tourSkew T u y * w y) + z u ≤ |(∑ y : V, tourSkew T u y * w y) + z u| := le_abs_self _
        have h2 : -((∑ y : V, tourSkew T v y * w y) + z v) ≤ |(∑ y : V, tourSkew T v y * w y) + z v| := neg_le_abs _
        have h3 := hz_mono u v huvPs.1
        linarith
      nlinarith [hih, hlhs_diff, hrhs_diff, hdiff, htri, sq_nonneg δ]
    · -- No active `P`-arcs on `supp(w)`: RHS = 0!
      push Not at hPs_ne
      have h0 : ∑ a : V, ∑ b : V, (if P a b then w a * w b else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        split_ifs with hab
        · have hnot := hPs_ne a b
          dsimp only [Ps] at hnot
          by_cases hwa : 0 < w a
          · have hwb : ¬ 0 < w b := fun h => hnot ⟨hab, hwa, h⟩
            have hwb0 : w b = 0 := le_antisymm (not_lt.mp hwb) (hw b)
            simp [hwb0]
          · have hwa0 : w a = 0 := le_antisymm (not_lt.mp hwa) (hw a)
            simp [hwa0]
        · rfl
      rw [h0]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (abs_nonneg _)

/-- Huber potential `ψ_b(y) = y²/2` if `|y| ≤ b`, else `b|y| - b²/2`. -/
noncomputable def huber (b y : ℝ) : ℝ :=
  if |y| ≤ b then y ^ 2 / 2 else b * |y| - b ^ 2 / 2

lemma huber_le_half_sq (b y : ℝ) : huber b y ≤ y ^ 2 / 2 := by
  unfold huber; split_ifs with h
  · exact le_rfl
  · have : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    rw [this]; nlinarith [sq_nonneg (|y| - b)]

lemma huber_sink_identity {W t : ℝ} (hW : 0 ≤ W) (ht : 0 ≤ t) :
    huber t (-W) - t * W = -huber W t := by
  unfold huber
  rw [abs_neg, abs_of_nonneg hW, abs_of_nonneg ht]
  by_cases h : W ≤ t
  · have h2 : ¬ t ≤ W ∨ t = W := by rcases lt_or_eq_of_le h with hlt | rfl; exact Or.inl (not_le.mpr hlt); exact Or.inr rfl
    rcases h2 with h2 | rfl
    · simp [h, h2]; ring
    · simp; ring
  · have h2 : t ≤ W := le_of_not_ge h
    simp [h, h2]

/-- **Exact Zero-Error Midpoint Riemann Upper Bound (ZERO Integrals!):**
    For EVERY `b ≥ 0`, `y : ℝ`, and `K ≥ 1`:
    `(b / K) * ∑_{j : Fin K} |y + ((K - 1 - 2j) / K) * b| ≤ huber b y + b² / 2`! -/
lemma riemann_abs_le_huber {b : ℝ} (hb : 0 ≤ b) (y : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (b / (K : ℝ)) * ∑ j : Fin K, |y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b| ≤
      huber b y + b ^ 2 / 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hsum_lin : ∑ j : Fin K, (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) = 0 := by
    rw [← Finset.sum_div, div_eq_zero_iff]; left
    have h2 : ∑ j : Fin K, ((K : ℝ) - 1 - 2 * (j.val : ℝ)) =
        (K : ℝ) * ((K : ℝ) - 1) - 2 * ∑ j : Fin K, (j.val : ℝ) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]; ring
    have hgauss : 2 * ∑ j : Fin K, (j.val : ℝ) = (K : ℝ) * ((K : ℝ) - 1) := by
      have hnat : 2 * ∑ j ∈ Finset.range K, j = K * (K - 1) := by
        have := Finset.sum_range_id_mul_two K; linarith
      have hfin : ∑ j : Fin K, (j.val : ℝ) = ∑ j ∈ Finset.range K, (j : ℝ) := by
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℝ)) K]
      rw [hfin]
      have hcast : ((2 * ∑ j ∈ Finset.range K, j : ℕ) : ℝ) = ((K * (K - 1) : ℕ) : ℝ) := by rw [hnat]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_sub hK] at hcast
      push_cast at hcast; exact hcast
    linarith
  by_cases hy_ge : b ≤ y
  · have hpos : ∀ j : Fin K, 0 ≤ y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b := fun j => by
      have hj : (j.val : ℝ) ≤ (K : ℝ) - 1 := by exact_mod_cast (by omega : j.val ≤ K - 1)
      have hfrac : -1 ≤ ((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ) := by
        rw [le_div_iff₀ hK_pos]; linarith
      nlinarith
    have hrew : ∑ j : Fin K, |y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b| = (K : ℝ) * y := by
      simp_rw [fun j => abs_of_nonneg (hpos j), Finset.sum_add_distrib, ← Finset.sum_mul, hsum_lin,
        zero_mul, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrew]
    have hl : (b / (K : ℝ)) * ((K : ℝ) * y) = b * y := by field_simp [hK_pos.ne']
    rw [hl]; unfold huber
    have hyabs : |y| = y := abs_of_nonneg (by linarith)
    rw [hyabs]; split_ifs with h
    · have : y = b := le_antisymm h hy_ge; rw [this]; ring_nf; exact le_rfl
    · ring_nf; exact le_rfl
  · by_cases hy_le : y ≤ -b
    · have hneg : ∀ j : Fin K, y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b ≤ 0 := fun j => by
        have hfrac : ((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ) ≤ 1 := by
          rw [div_le_iff₀ hK_pos]; linarith [Nat.cast_nonneg (α := ℝ) j.val]
        nlinarith
      have hrew : ∑ j : Fin K, |y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b| = -((K : ℝ) * y) := by
        simp_rw [fun j => abs_of_nonpos (hneg j), neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.sum_mul, hsum_lin, zero_mul, neg_zero, add_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hrew]
      have hl : (b / (K : ℝ)) * -((K : ℝ) * y) = -b * y := by field_simp [hK_pos.ne']
      rw [hl]; unfold huber
      have hyabs : |y| = -y := abs_of_nonpos (by linarith)
      rw [hyabs]; split_ifs with h
      · have : y = -b := by linarith
        rw [this]; ring_nf; exact le_rfl
      · ring_nf; exact le_rfl
    · -- Interior `-b < y < b`:
      push Not at hy_ge hy_le
      have hy_abs : |y| ≤ b := abs_le.mpr ⟨hy_le.le, hy_ge.le⟩
      have hhuber : huber b y + b ^ 2 / 2 = (y ^ 2 + b ^ 2) / 2 := by
        unfold huber; simp [hy_abs]; ring
      rw [hhuber]
      let posSet : Finset (Fin K) := Finset.univ.filter (fun j => 0 ≤ y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b)
      set m : ℕ := posSet.card
      have hm_le : m ≤ K := by
        have := Finset.card_le_univ posSet; simpa using this
      -- `posSet` is downward-closed in `j.val`, hence `posSet = {j : Fin K | j.val < m}`!
      have hpos_iff : ∀ j : Fin K, j ∈ posSet ↔ j.val < m := fun j => by
        have hdown : ∀ a b' : Fin K, a.val ≤ b'.val → b' ∈ posSet → a ∈ posSet := fun a b' hab hb' => by
          rw [Finset.mem_filter] at hb' ⊢
          refine ⟨Finset.mem_univ a, ?_⟩
          have hab' : (a.val : ℝ) ≤ (b'.val : ℝ) := by exact_mod_cast hab
          have hfrac : ((K : ℝ) - 1 - 2 * (b'.val : ℝ)) / (K : ℝ) ≤ ((K : ℝ) - 1 - 2 * (a.val : ℝ)) / (K : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hK_pos.le
          nlinarith [hb'.2, hb]
        constructor
        · intro hj
          by_contra hge; push Not at hge
          have hsub : Finset.univ.filter (fun a : Fin K => a.val ≤ j.val) ⊆ posSet :=
            fun a ha => hdown a j (Finset.mem_filter.mp ha).2 hj
          have hc1 : (Finset.univ.filter (fun a : Fin K => a.val ≤ j.val)).card = j.val + 1 := by
            have hbij : (Finset.univ.filter (fun a : Fin K => a.val ≤ j.val)).card = (Finset.range (j.val + 1)).card := by
              refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
              · intro a ha; rw [Finset.mem_range]; have := (Finset.mem_filter.mp ha).2; omega
              · intro a1 _ a2 _ h; exact Fin.ext h
              · intro x hx; rw [Finset.mem_range] at hx
                exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
            rw [hbij, Finset.card_range]
          have hc2 := Finset.card_le_card hsub
          omega
        · intro hlt
          by_contra hnot
          have hsub : posSet ⊆ Finset.univ.filter (fun a : Fin K => a.val < j.val) := fun a ha => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
            by_contra hge; push Not at hge
            exact hnot (hdown j a hge ha)
          have hc1 : (Finset.univ.filter (fun a : Fin K => a.val < j.val)).card = j.val := by
            have hbij : (Finset.univ.filter (fun a : Fin K => a.val < j.val)).card = (Finset.range j.val).card := by
              refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
              · intro a ha; rw [Finset.mem_range]; exact (Finset.mem_filter.mp ha).2
              · intro a1 _ a2 _ h; exact Fin.ext h
              · intro x hx; rw [Finset.mem_range] at hx
                exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
            rw [hbij, Finset.card_range]
          have hc2 := Finset.card_le_card hsub
          omega
      -- Compute `∑_{j ∈ posSet} (y + s_j)` = `m * (y + b) - (m² / K) * b`!
      have hsum_pos : ∑ j ∈ posSet, (y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b) =
          (m : ℝ) * (y + b) - ((m : ℝ) ^ 2 / (K : ℝ)) * b := by
        have hsum_j : 2 * ∑ j ∈ posSet, (j.val : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
          have hbij : ∑ j ∈ posSet, (j.val : ℝ) = ∑ x ∈ Finset.range m, (x : ℝ) := by
            refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_range]; exact (hpos_iff j).mp hj
            · intro j1 _ j2 _ h; exact Fin.ext h
            · intro x hx; rw [Finset.mem_range] at hx
              exact ⟨⟨x, by omega⟩, (hpos_iff ⟨x, by omega⟩).mpr hx, rfl⟩
            · intro _ _; rfl
          rw [hbij]
          have hnat : 2 * ∑ x ∈ Finset.range m, x = m * (m - 1) := by
            have := Finset.sum_range_id_mul_two m; linarith
          by_cases hm0 : m = 0
          · rw [hm0]; simp
          · have hcast : ((2 * ∑ x ∈ Finset.range m, x : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by rw [hnat]
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_sub (by omega : 1 ≤ m)] at hcast
            push_cast at hcast; exact hcast
        have hexp : ∀ j : Fin K, y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b =
            (y + ((K : ℝ) - 1) / (K : ℝ) * b) - (b / (K : ℝ)) * (2 * (j.val : ℝ)) := fun j => by
          field_simp [hK_pos.ne']; ring
        simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rw [hsum_j]; field_simp [hK_pos.ne']; ring
      have hsum_all : ∑ j : Fin K, (y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b) = (K : ℝ) * y := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_lin, zero_mul, add_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have habs_eq : ∑ j : Fin K, |y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b| =
          2 * (∑ j ∈ posSet, (y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b)) - (K : ℝ) * y := by
        have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin K => 0 ≤ y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b)
          (fun j : Fin K => |y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b|)).symm
        have hsp2 := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin K => 0 ≤ y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b)
          (fun j : Fin K => y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b)).symm
        have hp1 : ∑ j ∈ posSet, |y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b| =
            ∑ j ∈ posSet, (y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b) :=
          Finset.sum_congr rfl fun j hj => abs_of_nonneg (Finset.mem_filter.mp hj).2
        have hn1 : ∑ j ∈ Finset.univ.filter (fun j : Fin K => ¬ 0 ≤ y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b),
              |y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b| =
            -(∑ j ∈ Finset.univ.filter (fun j : Fin K => ¬ 0 ≤ y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b),
              (y + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => abs_of_neg (not_le.mp (Finset.mem_filter.mp hj).2)
        change _ = 2 * _ - _
        linarith [hsp, hsp2, hp1, hn1, hsum_all]
      rw [habs_eq, hsum_pos]
      set u : ℝ := (2 * (m : ℝ) - (K : ℝ)) / (K : ℝ) * b
      have hsq : (y ^ 2 + b ^ 2) / 2 - (b / (K : ℝ)) * (2 * ((m : ℝ) * (y + b) - (m : ℝ) ^ 2 / (K : ℝ) * b) - (K : ℝ) * y) =
          (y - u) ^ 2 / 2 := by
        dsimp only [u]; field_simp [hK_pos.ne']; ring
      linarith [sq_nonneg (y - u)]

/-- **Theorem C2 (`R(T, w, t) ≥ 0` — Universal Translated Huber Positivity for ALL Finite Tournaments!):**
    For EVERY finite tournament `T`, EVERY `w ≥ 0`, and EVERY `t : ℝ`:
    `∑ v, huber (w v) (h_{T, w} v + t) - huber (∑ v, w v) t ≥ e_{F(T)}(w)`! -/
theorem translatedHuber_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → V → Prop) [DecidableRel T] (hT : IsTour T)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (t : ℝ) :
    (∑ a : V, ∑ b : V, if tourFreeArc T a b then w a * w b else 0) ≤
      (∑ v : V, huber (w v) ((∑ y : V, tourSkew T v y * w y) + t)) - huber (∑ v : V, w v) t := by
  -- Reduce to `0 ≤ t` via tournament reversal `T^{rev}`!
  suffices hnonneg : ∀ (T0 : V → V → Prop) [DecidableRel T0], IsTour T0 →
      ∀ (t0 : ℝ), 0 ≤ t0 →
        (∑ a : V, ∑ b : V, if tourFreeArc T0 a b then w a * w b else 0) ≤
          (∑ v : V, huber (w v) ((∑ y : V, tourSkew T0 v y * w y) + t0)) - huber (∑ v : V, w v) t0 by
    by_cases ht : 0 ≤ t
    · exact hnonneg T hT t ht
    · push Not at ht
      let Trev : V → V → Prop := fun a b => T b a
      have hTrev : IsTour Trev := ⟨fun u => hT.1 u, fun u v huv => (hT.2 u v huv).symm⟩
      have h := hnonneg Trev hTrev (-t) (by linarith)
      have hfree_rev : ∀ a b : V, tourFreeArc Trev a b ↔ tourFreeArc T b a := fun a b => by
        constructor
        · rintro ⟨hba, hsub⟩
          refine ⟨hba, fun z haz => ?_⟩
          by_contra hnbz
          have hzb_ne : z ≠ b := fun heq => by
            subst heq
            rcases hT.2 a z (fun h => hT.1 a (h ▸ haz)) with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2 hba
            · exact h2 haz
          have hzb : T z b := by rcases hT.2 b z hzb_ne.symm with ⟨h1, _⟩ | ⟨h1, _⟩; exact absurd h1 hnbz; exact h1
          have hza : T z a := hsub z hzb
          rcases hT.2 a z (fun heq => hT.1 a (heq ▸ haz)) with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2 hza
          · exact h2 haz
        · rintro ⟨hba, hsub⟩
          refine ⟨hba, fun z hzb => ?_⟩
          by_contra hnza
          have haz_ne : a ≠ z := fun heq => by
            subst heq
            rcases hT.2 a b (fun h => hT.1 a (h ▸ hzb)) with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2 hba
            · exact h2 hzb
          have haz : T a z := by rcases hT.2 a z haz_ne with ⟨h1, _⟩ | ⟨h1, _⟩; exact h1; exact absurd h1 hnza
          have hbz : T b z := hsub z haz
          rcases hT.2 b z (fun heq => by subst heq; exact hT.1 b hzb) with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2 hzb
          · exact h2 hbz
      have he_eq : (∑ a : V, ∑ b : V, if tourFreeArc Trev a b then w a * w b else 0) =
          (∑ a : V, ∑ b : V, if tourFreeArc T a b then w a * w b else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        by_cases h1 : tourFreeArc Trev a b
        · have h2 := (hfree_rev a b).mp h1
          simp only [h1, h2, ↓reduceIte]; ring
        · have h2 : ¬ tourFreeArc T b a := fun h => h1 ((hfree_rev a b).mpr h)
          simp only [h1, h2, ↓reduceIte]
      have hhub_neg : ∀ b y : ℝ, huber b (-y) = huber b y := fun b y => by simp [huber]
      have hsum_eq : ∑ v : V, huber (w v) ((∑ y : V, tourSkew Trev v y * w y) + (-t)) =
          ∑ v : V, huber (w v) ((∑ y : V, tourSkew T v y * w y) + t) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have hs : (∑ y : V, tourSkew Trev v y * w y) + (-t) = -((∑ y : V, tourSkew T v y * w y) + t) := by
          have : ∑ y : V, tourSkew Trev v y * w y = -(∑ y : V, tourSkew T v y * w y) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun y _ => by unfold tourSkew Trev; ring
          linarith
        rw [hs, hhub_neg]
      rw [he_eq, hsum_eq, hhub_neg] at h; exact h
  -- Main case: `0 ≤ t0`. For every `K ≥ 1`, apply `weighted_flow_F` (with `z = 0`) to `T[T_K] ▷ T_K(sink)`!
  intro T0 _ hT0 t0 ht0
  set W : ℝ := ∑ v : V, w v
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun v _ => hw v
  set C : ℝ := (∑ v : V, (w v) ^ 2) + t0 ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hstep : ∀ K : ℕ, 1 ≤ K →
      (∑ a : V, ∑ b : V, if tourFreeArc T0 a b then w a * w b else 0) ≤
        (∑ v : V, huber (w v) ((∑ y : V, tourSkew T0 v y * w y) + t0)) - huber W t0 + C / (2 * (K : ℝ)) := by
    intro K hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    let Vhat := Option V × Fin K
    let That : Vhat → Vhat → Prop := fun p q =>
      match p.1, q.1 with
      | some u, some v => if u = v then p.2.val < q.2.val else T0 u v
      | some _, none => True
      | none, some _ => False
      | none, none => p.2.val < q.2.val
    let _ : DecidableRel That := fun p q => by
      dsimp only [That]
      cases p.1 <;> cases q.1 <;> infer_instance
    have hThat : IsTour That := by
      constructor
      · rintro ⟨a, j⟩; cases a <;> simp [That]
      · rintro ⟨a, i⟩ ⟨b, j⟩ hne
        cases a with
        | none =>
          cases b with
          | none =>
            have hij : i ≠ j := fun h => hne (by subst h; rfl)
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
            · exact Or.inl ⟨h, by simp [That]; omega⟩
            · exact Or.inr ⟨h, by simp [That]; omega⟩
          | some v => exact Or.inr ⟨trivial, by simp [That]⟩
        | some u =>
          cases b with
          | none => exact Or.inl ⟨trivial, by simp [That]⟩
          | some v =>
            by_cases huv : u = v
            · subst huv
              have hij : i ≠ j := fun h => hne (by subst h; rfl)
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
              · exact Or.inl ⟨by simp [That]; exact h, by simp [That]; omega⟩
              · exact Or.inr ⟨by simp [That]; exact h, by simp [That]; omega⟩
            · rcases hT0.2 u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨by simp [That, huv, h1], by simp [That, Ne.symm huv, h2]⟩
              · exact Or.inr ⟨by simp [That, Ne.symm huv, h1], by simp [That, huv, h2]⟩
    let what : Vhat → ℝ := fun p => match p.1 with
      | some v => w v / (K : ℝ)
      | none => t0 / (K : ℝ)
    have hwhat_nn : ∀ p, 0 ≤ what p := fun p => by
      dsimp only [what]
      cases p.1 with
      | none => exact div_nonneg ht0 hK_pos.le
      | some v => exact div_nonneg (hw v) hK_pos.le
    -- Free arcs in `That`:
    have hfree_trans : ∀ x y z : Vhat, tourFreeArc That x y → tourFreeArc That y z → tourFreeArc That x z :=
      fun x y z h1 h2 => ⟨h1.2 z h2.1, fun a ha => h1.2 a (h2.2 a ha)⟩
    have hflow := weighted_flow_F That hThat (tourFreeArc That) (fun _ _ h => h) hfree_trans
      (Fintype.card Vhat) what (fun _ => 0) hwhat_nn (Finset.card_le_univ _) (fun _ _ _ => le_rfl)
    -- Compute scores `h_{That}` on `(some v, j)` and `(none, j)`:
    have hskew_inner : ∀ (b : ℝ) (j : Fin K),
        ∑ l : Fin K, ((if j.val < l.val then (1 : ℝ) else 0) - (if l.val < j.val then (1 : ℝ) else 0)) * (b / (K : ℝ)) =
        (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * b := fun b j => by
      rw [← Finset.sum_mul]
      have h1 : ∑ l : Fin K, ((if j.val < l.val then (1 : ℝ) else 0) - (if l.val < j.val then (1 : ℝ) else 0)) =
          (K : ℝ) - 1 - 2 * (j.val : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
        have hc1 : (Finset.univ.filter (fun l : Fin K => j.val < l.val)).card = K - 1 - j.val := by
          have hbij : (Finset.univ.filter (fun l : Fin K => j.val < l.val)).card = (Finset.range (K - 1 - j.val)).card := by
            refine Finset.card_bij (fun l _ => l.val - j.val - 1) ?_ ?_ ?_
            · intro l hl; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hl).2; omega
            · intro l1 hl1 l2 hl2 h
              have h1' := (Finset.mem_filter.mp hl1).2; have h2' := (Finset.mem_filter.mp hl2).2
              exact Fin.ext (by omega)
            · intro x hx; rw [Finset.mem_range] at hx
              exact ⟨⟨j.val + 1 + x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
          rw [hbij, Finset.card_range]
        have hc2 : (Finset.univ.filter (fun l : Fin K => l.val < j.val)).card = j.val := by
          have hbij : (Finset.univ.filter (fun l : Fin K => l.val < j.val)).card = (Finset.range j.val).card := by
            refine Finset.card_bij (fun l _ => l.val) ?_ ?_ ?_
            · intro l hl; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hl).2
            · intro l1 _ l2 _ h; exact Fin.ext h
            · intro x hx; rw [Finset.mem_range] at hx
              exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
          rw [hbij, Finset.card_range]
        rw [hc1, hc2, Nat.cast_sub (by omega : j.val ≤ K - 1), Nat.cast_sub hK]; push_cast; ring
      rw [h1]; ring
    have hscore_some : ∀ (v : V) (j : Fin K),
        ∑ q : Vhat, tourSkew That (some v, j) q * what q =
        (∑ y : V, tourSkew T0 v y * w y) + t0 + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * w v := fun v j => by
      rw [Fintype.sum_prod_type, Fintype.sum_option]
      have hnone : ∑ l : Fin K, tourSkew That (some v, j) (none, l) * what (none, l) = t0 := by
        have ht : ∀ l : Fin K, tourSkew That (some v, j) (none, l) * what (none, l) = t0 / (K : ℝ) := fun l => by
          simp [tourSkew, That, what]
        simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hK_pos.ne']
      have hsome : ∑ y : V, ∑ l : Fin K, tourSkew That (some v, j) (some y, l) * what (some y, l) =
          (∑ y : V, tourSkew T0 v y * w y) + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * w v := by
        have hpt : ∀ y : V, ∑ l : Fin K, tourSkew That (some v, j) (some y, l) * what (some y, l) =
            if y = v then (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * w v else tourSkew T0 v y * w y := fun y => by
          by_cases hyv : y = v
          · subst hyv; simp only [↓reduceIte]
            have : ∀ l : Fin K, tourSkew That (some y, j) (some y, l) * what (some y, l) =
                ((if j.val < l.val then (1 : ℝ) else 0) - (if l.val < j.val then (1 : ℝ) else 0)) * (w y / (K : ℝ)) :=
              fun l => by simp [tourSkew, That, what]
            simp_rw [this]; exact hskew_inner (w y) j
          · simp only [hyv, ↓reduceIte]
            have : ∀ l : Fin K, tourSkew That (some v, j) (some y, l) * what (some y, l) =
                tourSkew T0 v y * (w y / (K : ℝ)) := fun l => by
              simp [tourSkew, That, what, hyv, Ne.symm hyv]
            simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hK_pos.ne']
        simp_rw [hpt]
        have hdiag0 : tourSkew T0 v v * w v = 0 := by simp [tourSkew, hT0.1 v]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
        rw [← Finset.add_sum_erase Finset.univ (fun y => tourSkew T0 v y * w y) (Finset.mem_univ v)]
        simp only [↓reduceIte, hdiag0, zero_add]
        have hrest : ∑ y ∈ Finset.univ.erase v, (if y = v then (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * w v else tourSkew T0 v y * w y) =
            ∑ y ∈ Finset.univ.erase v, tourSkew T0 v y * w y :=
          Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_erase.mp hy).1]
        rw [hrest]; ring
      rw [hnone, hsome]; ring
    have hscore_none : ∀ j : Fin K,
        ∑ q : Vhat, tourSkew That (none, j) q * what q =
        -W + (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * t0 := fun j => by
      rw [Fintype.sum_prod_type, Fintype.sum_option]
      have hnone : ∑ l : Fin K, tourSkew That (none, j) (none, l) * what (none, l) =
          (((K : ℝ) - 1 - 2 * (j.val : ℝ)) / (K : ℝ)) * t0 := by
        have : ∀ l : Fin K, tourSkew That (none, j) (none, l) * what (none, l) =
            ((if j.val < l.val then (1 : ℝ) else 0) - (if l.val < j.val then (1 : ℝ) else 0)) * (t0 / (K : ℝ)) :=
          fun l => by simp [tourSkew, That, what]
        simp_rw [this]; exact hskew_inner t0 j
      have hsome : ∑ y : V, ∑ l : Fin K, tourSkew That (none, j) (some y, l) * what (some y, l) = -W := by
        have hpt : ∀ y : V, ∑ l : Fin K, tourSkew That (none, j) (some y, l) * what (some y, l) = -w y := fun y => by
          have : ∀ l : Fin K, tourSkew That (none, j) (some y, l) * what (some y, l) = -(w y / (K : ℝ)) := fun l => by
            simp [tourSkew, That, what]
          simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hK_pos.ne']
        simp_rw [hpt, Finset.sum_neg_distrib]; rfl
      rw [hnone, hsome]; ring
    -- Upper bound the LHS of `hflow` via `riemann_abs_le_huber`!
    have hlhs_ub : ∑ p : Vhat, what p * |(∑ q : Vhat, tourSkew That p q * what q) + 0| ≤
        (∑ v : V, (huber (w v) ((∑ y : V, tourSkew T0 v y * w y) + t0) + (w v) ^ 2 / 2)) +
        (huber t0 (-W) + t0 ^ 2 / 2) := by
      simp_rw [add_zero]
      rw [Fintype.sum_prod_type, Fintype.sum_option]
      have h1 : ∑ j : Fin K, what (none, j) * |∑ q : Vhat, tourSkew That (none, j) q * what q| ≤
          huber t0 (-W) + t0 ^ 2 / 2 := by
        simp_rw [hscore_none, what, ← Finset.mul_sum]
        exact riemann_abs_le_huber ht0 (-W) hK
      have h2 : ∑ v : V, ∑ j : Fin K, what (some v, j) * |∑ q : Vhat, tourSkew That (some v, j) q * what q| ≤
          ∑ v : V, (huber (w v) ((∑ y : V, tourSkew T0 v y * w y) + t0) + (w v) ^ 2 / 2) := by
        refine Finset.sum_le_sum fun v _ => ?_
        simp_rw [hscore_some v, what, ← Finset.mul_sum]
        exact riemann_abs_le_huber (hw v) ((∑ y : V, tourSkew T0 v y * w y) + t0) hK
      linarith
    -- Lower bound the RHS of `hflow` (free arcs of `That`)!
    have hrhs_lb : (∑ a : V, ∑ b : V, if tourFreeArc T0 a b then w a * w b else 0) +
        t0 * W + ((K : ℝ) - 1) / (2 * (K : ℝ)) * C ≤
        ∑ p : Vhat, ∑ q : Vhat, if tourFreeArc That p q then what p * what q else 0 := by
      have hfree_cross : ∀ (a b : V) (i j : Fin K), tourFreeArc T0 a b → tourFreeArc That (some a, i) (some b, j) := by
        intro a b i j hab
        have hne : a ≠ b := fun h => hT0.1 a (h ▸ hab.1)
        refine ⟨by simp [That, hne, hab.1], fun ⟨c, l⟩ hbc => ?_⟩
        cases c with
        | none => trivial
        | some d =>
          dsimp only [That] at hbc ⊢
          by_cases hbd : b = d
          · subst hbd; simp [hne, hab.1]
          · simp only [hbd, ↓reduceIte] at hbc
            have had : T0 a d := hab.2 d hbc
            have hne2 : a ≠ d := fun h => hT0.1 a (h ▸ had)
            simp [hne2, had]
      have hfree_in : ∀ (a : V) (i j : Fin K), i.val < j.val → tourFreeArc That (some a, i) (some a, j) := by
        intro a i j hij
        refine ⟨by simp [That]; exact hij, fun ⟨c, l⟩ h => ?_⟩
        cases c with
        | none => trivial
        | some d =>
          dsimp only [That] at h ⊢
          by_cases had : a = d
          · subst had; simp only [↓reduceIte] at h ⊢; omega
          · simpa [had] using h
      have hfree_sink : ∀ (a : V) (i j : Fin K), tourFreeArc That (some a, i) (none, j) := by
        intro a i j; refine ⟨trivial, fun ⟨c, l⟩ h => ?_⟩; cases c with
        | none => trivial
        | some d => exact False.elim h
      have hfree_nsink : ∀ (i j : Fin K), i.val < j.val → tourFreeArc That (none, i) (none, j) := by
        intro i j hij; refine ⟨hij, fun ⟨c, l⟩ h => ?_⟩; cases c with
        | none => dsimp [That] at h ⊢; omega
        | some d => exact False.elim h
      have htri_cnt : ∑ i : Fin K, ∑ j : Fin K, (if i.val < j.val then (1 : ℝ) else 0) =
          (K : ℝ) * ((K : ℝ) - 1) / 2 := by
        have hpt : ∀ i : Fin K, ∑ j : Fin K, (if i.val < j.val then (1 : ℝ) else 0) = (K : ℝ) - 1 - (i.val : ℝ) := fun i => by
          rw [Finset.sum_boole]
          have hc : (Finset.univ.filter (fun j : Fin K => i.val < j.val)).card = K - 1 - i.val := by
            have hbij : (Finset.univ.filter (fun j : Fin K => i.val < j.val)).card = (Finset.range (K - 1 - i.val)).card := by
              refine Finset.card_bij (fun l _ => l.val - i.val - 1) ?_ ?_ ?_
              · intro l hl; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hl).2; omega
              · intro l1 hl1 l2 hl2 h
                have h1' := (Finset.mem_filter.mp hl1).2; have h2' := (Finset.mem_filter.mp hl2).2
                exact Fin.ext (by omega)
              · intro x hx; rw [Finset.mem_range] at hx
                exact ⟨⟨i.val + 1 + x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
            rw [hbij, Finset.card_range]
          rw [hc, Nat.cast_sub (by omega : i.val ≤ K - 1), Nat.cast_sub hK]; push_cast; ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hgauss : 2 * ∑ i : Fin K, (i.val : ℝ) = (K : ℝ) * ((K : ℝ) - 1) := by
          have hnat : 2 * ∑ j ∈ Finset.range K, j = K * (K - 1) := by
            have := Finset.sum_range_id_mul_two K; linarith
          rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℝ)) K]
          have hcast : ((2 * ∑ j ∈ Finset.range K, j : ℕ) : ℝ) = ((K * (K - 1) : ℕ) : ℝ) := by rw [hnat]
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_sub hK] at hcast
          push_cast at hcast; exact hcast
        linarith
      -- Expand double sum over `Option V × Fin K` and bound each block below!
      have hexp : ∑ p : Vhat, ∑ q : Vhat, (if tourFreeArc That p q then what p * what q else 0) =
          (∑ i : Fin K, ∑ j : Fin K, if tourFreeArc That (none, i) (none, j) then what (none, i) * what (none, j) else 0) +
          (∑ i : Fin K, ∑ b : V, ∑ j : Fin K, if tourFreeArc That (none, i) (some b, j) then what (none, i) * what (some b, j) else 0) +
          (∑ a : V, ∑ i : Fin K, ∑ j : Fin K, if tourFreeArc That (some a, i) (none, j) then what (some a, i) * what (none, j) else 0) +
          (∑ a : V, ∑ b : V, ∑ i : Fin K, ∑ j : Fin K, if tourFreeArc That (some a, i) (some b, j) then what (some a, i) * what (some b, j) else 0) := by
        rw [Fintype.sum_prod_type, Fintype.sum_option]
        dsimp only [Vhat]
        simp only [Fintype.sum_prod_type, Fintype.sum_option, Finset.sum_add_distrib]
        have hswap : ∑ a : V, ∑ i : Fin K, ∑ b : V, ∑ j : Fin K,
              (if tourFreeArc That (some a, i) (some b, j) then what (some a, i) * what (some b, j) else 0) =
            ∑ a : V, ∑ b : V, ∑ i : Fin K, ∑ j : Fin K,
              (if tourFreeArc That (some a, i) (some b, j) then what (some a, i) * what (some b, j) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap]; ring
      rw [hexp]
      have hB1 : ((K : ℝ) - 1) / (2 * (K : ℝ)) * t0 ^ 2 ≤
          ∑ i : Fin K, ∑ j : Fin K, if tourFreeArc That (none, i) (none, j) then what (none, i) * what (none, j) else 0 := by
        have hle : ∑ i : Fin K, ∑ j : Fin K, (if i.val < j.val then (t0 / (K : ℝ)) * (t0 / (K : ℝ)) else 0) ≤
            ∑ i : Fin K, ∑ j : Fin K, if tourFreeArc That (none, i) (none, j) then what (none, i) * what (none, j) else 0 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            split_ifs with h1 h2
            · rfl
            · exact absurd (hfree_nsink i j h1) h2
            · exact mul_nonneg (hwhat_nn (none, i)) (hwhat_nn (none, j))
            · rfl
        have heq : ∑ i : Fin K, ∑ j : Fin K, (if i.val < j.val then (t0 / (K : ℝ)) * (t0 / (K : ℝ)) else 0) =
            ((K : ℝ) - 1) / (2 * (K : ℝ)) * t0 ^ 2 := by
          have h1 : ∀ i j : Fin K, (if i.val < j.val then (t0 / (K : ℝ)) * (t0 / (K : ℝ)) else 0) =
              (if i.val < j.val then (1 : ℝ) else 0) * ((t0 / (K : ℝ)) * (t0 / (K : ℝ))) := fun i j => by split_ifs <;> ring
          simp_rw [h1, ← Finset.sum_mul, htri_cnt]; field_simp [hK_pos.ne']
        linarith
      have hB2 : 0 ≤ ∑ i : Fin K, ∑ b : V, ∑ j : Fin K,
          if tourFreeArc That (none, i) (some b, j) then what (none, i) * what (some b, j) else 0 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => by
          split_ifs; exact mul_nonneg (hwhat_nn (none, i)) (hwhat_nn (some b, j)); rfl
      have hB3 : t0 * W ≤ ∑ a : V, ∑ i : Fin K, ∑ j : Fin K,
          if tourFreeArc That (some a, i) (none, j) then what (some a, i) * what (none, j) else 0 := by
        have heq : ∑ a : V, ∑ i : Fin K, ∑ j : Fin K,
            (if tourFreeArc That (some a, i) (none, j) then what (some a, i) * what (none, j) else 0) = t0 * W := by
          have hpt : ∀ a : V, ∑ i : Fin K, ∑ j : Fin K,
              (if tourFreeArc That (some a, i) (none, j) then what (some a, i) * what (none, j) else 0) = t0 * w a := fun a => by
            have h1 : ∀ i j : Fin K, (if tourFreeArc That (some a, i) (none, j) then what (some a, i) * what (none, j) else 0) =
                (w a / (K : ℝ)) * (t0 / (K : ℝ)) := fun i j => by simp [hfree_sink a i j, what]
            simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hK_pos.ne']
          simp_rw [hpt, ← Finset.mul_sum]; rfl
        linarith
      have hB4 : (∑ a : V, ∑ b : V, if tourFreeArc T0 a b then w a * w b else 0) +
          ((K : ℝ) - 1) / (2 * (K : ℝ)) * (∑ a : V, (w a) ^ 2) ≤
          ∑ a : V, ∑ b : V, ∑ i : Fin K, ∑ j : Fin K,
            if tourFreeArc That (some a, i) (some b, j) then what (some a, i) * what (some b, j) else 0 := by
        have hpt : ∀ a b : V,
            (if tourFreeArc T0 a b then w a * w b else 0) + (if a = b then ((K : ℝ) - 1) / (2 * (K : ℝ)) * (w a) ^ 2 else 0) ≤
            ∑ i : Fin K, ∑ j : Fin K,
              if tourFreeArc That (some a, i) (some b, j) then what (some a, i) * what (some b, j) else 0 := fun a b => by
          by_cases hab : a = b
          · subst hab
            have hnf : ¬ tourFreeArc T0 a a := fun h => hT0.1 a h.1
            simp only [hnf, ↓reduceIte, zero_add]
            have hle : ∑ i : Fin K, ∑ j : Fin K, (if i.val < j.val then (w a / (K : ℝ)) * (w a / (K : ℝ)) else 0) ≤
                ∑ i : Fin K, ∑ j : Fin K,
                  if tourFreeArc That (some a, i) (some a, j) then what (some a, i) * what (some a, j) else 0 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                split_ifs with h1 h2
                · rfl
                · exact absurd (hfree_in a i j h1) h2
                · exact mul_nonneg (hwhat_nn (some a, i)) (hwhat_nn (some a, j))
                · rfl
            have heq : ∑ i : Fin K, ∑ j : Fin K, (if i.val < j.val then (w a / (K : ℝ)) * (w a / (K : ℝ)) else 0) =
                ((K : ℝ) - 1) / (2 * (K : ℝ)) * (w a) ^ 2 := by
              have h1 : ∀ i j : Fin K, (if i.val < j.val then (w a / (K : ℝ)) * (w a / (K : ℝ)) else 0) =
                  (if i.val < j.val then (1 : ℝ) else 0) * ((w a / (K : ℝ)) * (w a / (K : ℝ))) := fun i j => by split_ifs <;> ring
              simp_rw [h1, ← Finset.sum_mul, htri_cnt]; field_simp [hK_pos.ne']
            linarith
          · simp only [hab, ↓reduceIte, add_zero]
            by_cases hf : tourFreeArc T0 a b
            · simp only [hf, ↓reduceIte]
              have heq : ∑ i : Fin K, ∑ j : Fin K,
                  (if tourFreeArc That (some a, i) (some b, j) then what (some a, i) * what (some b, j) else 0) = w a * w b := by
                have h1 : ∀ i j : Fin K, (if tourFreeArc That (some a, i) (some b, j) then what (some a, i) * what (some b, j) else 0) =
                    (w a / (K : ℝ)) * (w b / (K : ℝ)) := fun i j => by simp [hfree_cross a b i j hf, what]
                simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hK_pos.ne']
              linarith
            · simp only [hf, ↓reduceIte]
              exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
                split_ifs; exact mul_nonneg (hwhat_nn (some a, i)) (hwhat_nn (some b, j)); rfl
        have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
          Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hpt a b
        simp_rw [Finset.sum_add_distrib] at hsum
        have hdiag : ∑ a : V, ∑ b : V, (if a = b then ((K : ℝ) - 1) / (2 * (K : ℝ)) * (w a) ^ 2 else 0) =
            ((K : ℝ) - 1) / (2 * (K : ℝ)) * ∑ a : V, (w a) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by simp
        rw [hdiag] at hsum; exact hsum
      have hC_split : ((K : ℝ) - 1) / (2 * (K : ℝ)) * t0 ^ 2 +
          ((K : ℝ) - 1) / (2 * (K : ℝ)) * (∑ a : V, (w a) ^ 2) = ((K : ℝ) - 1) / (2 * (K : ℝ)) * C := by
        dsimp only [C]; ring
      linarith
    -- Cancel `(1/2) C` and apply `huber_sink_identity`!
    have hcomb : (∑ a : V, ∑ b : V, if tourFreeArc T0 a b then w a * w b else 0) + t0 * W +
        ((K : ℝ) - 1) / (2 * (K : ℝ)) * C ≤
        (∑ v : V, huber (w v) ((∑ y : V, tourSkew T0 v y * w y) + t0)) + huber t0 (-W) + C / 2 := by
      have h1 : (∑ v : V, (huber (w v) ((∑ y : V, tourSkew T0 v y * w y) + t0) + (w v) ^ 2 / 2)) +
          (huber t0 (-W) + t0 ^ 2 / 2) =
          (∑ v : V, huber (w v) ((∑ y : V, tourSkew T0 v y * w y) + t0)) + huber t0 (-W) + C / 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div]; dsimp only [C]; ring
      linarith [hrhs_lb, hflow, hlhs_ub, h1]
    have hdiff_C : C / 2 - ((K : ℝ) - 1) / (2 * (K : ℝ)) * C = C / (2 * (K : ℝ)) := by
      field_simp [hK_pos.ne']; ring
    have hsink := huber_sink_identity hW_nn ht0
    linarith
  -- Pass `K → ∞` in 3 elementary lines!
  by_contra hlt; push Not at hlt
  set ε : ℝ := (∑ a : V, ∑ b : V, if tourFreeArc T0 a b then w a * w b else 0) -
      ((∑ v : V, huber (w v) ((∑ y : V, tourSkew T0 v y * w y) + t0)) - huber W t0)
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (C / (2 * ε) + 1)
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) < (K : ℝ) := by linarith [div_nonneg hC_nn (by linarith : 0 ≤ 2 * ε)]
    exact_mod_cast this.le
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hbd := hstep K hK1
  have hsmall : C / (2 * (K : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))]
    have h1 : C / (2 * ε) < (K : ℝ) := by linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)] at h1
    linarith
  linarith


lemma huber_lipschitz {b : ℝ} (hb : 0 ≤ b) (x y : ℝ) :
    |huber b x - huber b y| ≤ b * |x - y| := by
  have hhalf : ∀ u v : ℝ, |u| ≤ b → b < |v| →
      0 ≤ huber b v - huber b u ∧ huber b v - huber b u ≤ b * |v - u| := fun u v hu hv => by
    have h1 : huber b u = u ^ 2 / 2 := by unfold huber; simp [hu]
    have h2 : huber b v = b * |v| - b ^ 2 / 2 := by unfold huber; simp [not_le.mpr hv]
    rw [h1, h2]
    have hu2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    rw [hu2]
    constructor
    · nlinarith [abs_nonneg u]
    · have htri : |v| - |u| ≤ |v - u| := abs_sub_abs_le_abs_sub v u
      nlinarith [sq_nonneg (b - |u|)]
  by_cases hx : |x| ≤ b
  · by_cases hy : |y| ≤ b
    · have h1 : huber b x = x ^ 2 / 2 := by unfold huber; simp [hx]
      have h2 : huber b y = y ^ 2 / 2 := by unfold huber; simp [hy]
      rw [h1, h2]
      have hfac : x ^ 2 / 2 - y ^ 2 / 2 = (x - y) * ((x + y) / 2) := by ring
      rw [hfac, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsum : |x + y| / 2 ≤ b := by
        have := abs_add_le x y; linarith
      nlinarith [abs_nonneg (x - y)]
    · push Not at hy
      obtain ⟨hnn, hle⟩ := hhalf x y hx hy
      rw [abs_sub_comm, abs_of_nonneg hnn]
      simpa [abs_sub_comm] using hle
  · push Not at hx
    by_cases hy : |y| ≤ b
    · obtain ⟨hnn, hle⟩ := hhalf y x hy hx
      rw [abs_of_nonneg hnn]
      exact hle
    · push Not at hy
      have h1 : huber b x = b * |x| - b ^ 2 / 2 := by unfold huber; simp [not_le.mpr hx]
      have h2 : huber b y = b * |y| - b ^ 2 / 2 := by unfold huber; simp [not_le.mpr hy]
      rw [h1, h2]
      have hsub : b * |x| - b ^ 2 / 2 - (b * |y| - b ^ 2 / 2) = b * (|x| - |y|) := by ring
      rw [hsub, abs_mul, abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) hb


/-! ### Part 29A Tail: Universal `mquadShift ≥ 0` on ALL Finite Tournaments & 2-Path-Preserving Oriented Completions -/

lemma tourFreeArc_iff_freeArc {V : Type*} (T : V → V → Prop) (hT : IsTour T) (u v : V) :
    tourFreeArc T u v ↔ LeanCH.DirectCapstone.freeArc T u v := by
  constructor
  · rintro ⟨huv, hsub⟩
    refine ⟨huv, ?_⟩
    rintro ⟨z, hvz, hzu⟩
    have huz : T u z := hsub z hvz
    rcases hT.2 u z (fun h => hT.1 u (h ▸ huz)) with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2 hzu
    · exact h2 huz
  · rintro ⟨huv, hnocyc⟩
    refine ⟨huv, fun z hvz => ?_⟩
    by_contra hnuz
    have huz_ne : u ≠ z := fun h => by
      subst h
      rcases hT.2 u v (fun h' => hT.1 u (h' ▸ huv)) with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2 hvz
      · exact h2 huv
    rcases hT.2 u z huz_ne with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hnuz h1
    · exact hnocyc ⟨z, hvz, h1⟩

private lemma score_eq_tourSkew_sum {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (v : V) :
    ((∑ y ∈ outN D v, w y) - ∑ x ∈ inN D v, w x) = ∑ y : V, tourSkew D v y * w y := by
  rw [sum_outN_eq D v w, sum_inN_eq D v w, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => by unfold tourSkew; split_ifs <;> ring

private lemma abs_score_le_sub_self {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D]
    (hirr : ∀ v, ¬ D v v) (hasym : ∀ u v, D u v → ¬ D v u)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (v : V) :
    |∑ y : V, tourSkew D v y * w y| ≤ (∑ y : V, w y) - w v := by
  have h1 : |∑ y : V, tourSkew D v y * w y| ≤ ∑ y : V, |tourSkew D v y * w y| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ y : V, |tourSkew D v y * w y| ≤ ∑ y : V, if y = v then 0 else w y := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hyv : y = v
    · subst hyv; simp [tourSkew, hirr y]
    · simp only [hyv, ↓reduceIte, abs_mul, abs_of_nonneg (hw y)]
      have hts : |tourSkew D v y| ≤ 1 := by
        unfold tourSkew
        by_cases h1 : D v y
        · simp [h1, hasym v y h1]
        · by_cases h2 : D y v <;> simp [h1, h2]
      nlinarith [hw y]
  have h3 : (∑ y : V, if y = v then 0 else w y) = (∑ y : V, w y) - w v := by
    have hsp := Finset.add_sum_erase Finset.univ w (Finset.mem_univ v)
    have hsp2 := Finset.add_sum_erase Finset.univ (fun y => if y = v then (0 : ℝ) else w y) (Finset.mem_univ v)
    have hrest : ∑ y ∈ Finset.univ.erase v, (if y = v then (0 : ℝ) else w y) =
        ∑ y ∈ Finset.univ.erase v, w y :=
      Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_erase.mp hy).1]
    simp only [↓reduceIte, zero_add, hrest] at hsp2
    linarith
  linarith

private lemma mquadShift_ge_two_huber {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D]
    (hirr : ∀ v, ¬ D v v) (hasym : ∀ u v, D u v → ¬ D v u)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ)
    (hhub : ∀ t : ℝ, 0 ≤ (∑ v : V, huber (w v) ((∑ y : V, tourSkew D v y * w y) + t)) -
      huber (∑ v : V, w v) t +
      ((∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v) - (∑ u : V, ∑ v ∈ outN D u, w u * w v))) :
    0 ≤ mquadShift D w c := by
  set n : ℕ := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos
  by_cases hn_eq1 : n = 1
  · obtain ⟨v0⟩ := ‹Nonempty V›
    have huniv : (Finset.univ : Finset V) = {v0} := by
      have hsub : ({v0} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; exact hn_eq1.le)).symm
    have hs0 : ∀ v : V, (∑ y ∈ outN D v, w y) - ∑ x ∈ inN D v, w x = 0 := fun v => by
      have hv : v = v0 := Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ v)
      have ho : outN D v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by
        have hyv : y = v := by
          have hy0 := Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ y)
          exact hy0.trans hv.symm
        have h1 := mem_outN.mp hy; rw [hyv] at h1; exact hirr v h1
      have hi : inN D v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
        have hxv : x = v := by
          have hx0 := Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ x)
          exact hx0.trans hv.symm
        have h1 := mem_inN.mp hx; rw [hxv] at h1; exact hirr v h1
      simp [ho, hi]
    have h2e : ∀ u : V, exactSecondN D u = ∅ := fun u =>
      Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
        have hu := Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ u)
        have hv' := Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ v)
        exact (mem_exactSecondN.mp hv).1 (hv'.trans hu.symm)
    have ho : ∀ u : V, outN D u = ∅ := fun u =>
      Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
        have hu := Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ u)
        have hv' := Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ v)
        have h1 := mem_outN.mp hv; rw [hv'.trans hu.symm] at h1; exact hirr u h1
    unfold mquadShift
    simp_rw [h2e, hs0, ho]
    rw [huniv]
    simp
  · have hn2 : 2 ≤ n := by omega
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    let s : V → ℝ := fun v => ∑ y : V, tourSkew D v y * w y
    set cstar : ℝ := (∑ v : V, s v) / ((n : ℝ) - 1)
    set W : ℝ := ∑ v : V, w v
    have hcstar_le : |cstar| ≤ W := by
      dsimp only [cstar]
      rw [abs_div, abs_of_pos hn1_pos, div_le_iff₀ hn1_pos]
      have h1 : |∑ v : V, s v| ≤ ∑ v : V, |s v| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ v : V, |s v| ≤ ∑ v : V, (W - w v) :=
        Finset.sum_le_sum fun v _ => abs_score_le_sub_self D hirr hasym w hw v
      have h3 : ∑ v : V, (W - w v) = W * ((n : ℝ) - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (n : ℝ) * W - W = W * ((n : ℝ) - 1)
        ring
      linarith
    have hquad_min : (∑ v : V, (s v - cstar) ^ 2) - cstar ^ 2 ≤ (∑ v : V, (s v - c) ^ 2) - c ^ 2 := by
      have hdiff : ((∑ v : V, (s v - c) ^ 2) - c ^ 2) - ((∑ v : V, (s v - cstar) ^ 2) - cstar ^ 2) =
          ((n : ℝ) - 1) * (c - cstar) ^ 2 := by
        have ht : ∀ v : V, (s v - c) ^ 2 - (s v - cstar) ^ 2 =
            -2 * (c - cstar) * s v + (c ^ 2 - cstar ^ 2) := fun v => by ring
        have hsum_diff : (∑ v : V, (s v - c) ^ 2) - (∑ v : V, (s v - cstar) ^ 2) =
            -2 * (c - cstar) * (∑ v : V, s v) + (n : ℝ) * (c ^ 2 - cstar ^ 2) := by
          rw [← Finset.sum_sub_distrib]
          simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rfl
        have hsum_s : ∑ v : V, s v = cstar * ((n : ℝ) - 1) := by
          dsimp only [cstar]; field_simp [hn1_pos.ne']
        rw [hsum_s] at hsum_diff; linarith
      have hnn : 0 ≤ ((n : ℝ) - 1) * (c - cstar) ^ 2 := mul_nonneg hn1_pos.le (sq_nonneg _)
      linarith
    have hhub_W : huber W (-cstar) = cstar ^ 2 / 2 := by
      unfold huber; rw [abs_neg]; simp only [hcstar_le, ↓reduceIte]; ring
    have hhub_v : ∑ v : V, huber (w v) (s v + (-cstar)) ≤ (∑ v : V, (s v - cstar) ^ 2) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun v _ => by
        simpa [sub_eq_add_neg] using huber_le_half_sq (w v) (s v + (-cstar))
    have hR := hhub (-cstar)
    rw [hhub_W] at hR
    have hm_eq : mquadShift D w c =
        2 * ((∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v) - (∑ u : V, ∑ v ∈ outN D u, w u * w v)) +
        ((∑ v : V, (s v - c) ^ 2) - c ^ 2) := by
      unfold mquadShift
      have hsc : ∀ v : V, ((∑ y ∈ outN D v, w y) - ∑ x ∈ inN D v, w x - c) ^ 2 = (s v - c) ^ 2 := fun v => by
        rw [score_eq_tourSkew_sum D w v]
      simp_rw [hsc]; ring
    rw [hm_eq]; linarith

/-- **MASTER THEOREM 29A (`0 ≤ mquadShift T w c` — 100% UNCONDITIONAL CLOSURE FOR ALL FINITE TOURNAMENTS!):**
    For EVERY nonempty finite tournament `T`, EVERY `w ≥ 0`, and EVERY shift `c : ℝ`:
    `0 ≤ mquadShift T w c` (closes Gate 4 / Target 3 / `Ψ ≥ 0` on ALL finite tournaments unconditionally!). -/
theorem mquadShift_all_tournaments {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : V → V → Prop) [DecidableRel T]
    (hirr : ∀ v, ¬ T v v) (hasym : ∀ u v, T u v → ¬ T v u)
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ) :
    0 ≤ mquadShift T w c := by
  have hT : IsTour T := ⟨hirr, fun u v hne => by
    rcases htot u v hne with h | h
    · exact Or.inl ⟨h, hasym u v h⟩
    · exact Or.inr ⟨h, hasym v u h⟩⟩
  refine mquadShift_ge_two_huber T hirr hasym w hw c fun t => ?_
  have hR := translatedHuber_nonneg T hT w hw t
  have hdiff : (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) - (∑ u : V, ∑ v ∈ outN T u, w u * w v) =
      -(∑ a : V, ∑ b : V, if tourFreeArc T a b then w a * w b else 0) := by
    have htm := tournament_mquadShift_eq T hirr hasym htot w 0
    unfold mquadShift at htm
    have hfeq : (∑ u : V, ∑ v : V,
        haveI := Classical.propDecidable (LeanCH.DirectCapstone.freeArc T u v)
        if LeanCH.DirectCapstone.freeArc T u v then w u * w v else 0) =
        ∑ a : V, ∑ b : V, if tourFreeArc T a b then w a * w b else 0 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : tourFreeArc T a b
      · have h2 := (tourFreeArc_iff_freeArc T hT a b).mp h
        simp only [h, h2, ↓reduceIte]
      · have h2 : ¬ LeanCH.DirectCapstone.freeArc T a b := fun h' => h ((tourFreeArc_iff_freeArc T hT a b).mpr h')
        simp only [h, h2, ↓reduceIte]
    linarith
  linarith

/-- **Corollary 29A (`mquadShift ≥ 0` on Every 2-Path-Preserving Oriented Subgraph of a Tournament):**
    If an oriented graph `D` extends to a tournament `T ⊇ D` such that every added arc `(u, v) ∈ A_T \ A_D`
    already lies in `exactSecondN D u` and every `exactSecondN T u ⊆ exactSecondN D u`, then
    BOTH `R(D, w, t) ≥ R(T, w, t) ≥ 0` (via `w_v`-Lipschitzness of Huber `ψ_{w_v}`) AND `0 ≤ mquadShift D w c`
    hold for EVERY `w ≥ 0` and EVERY `c : ℝ`! -/
theorem mquadShift_of_twoPathPreserving_tournament_completion
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D T : V → V → Prop) [DecidableRel D] [DecidableRel T]
    (hT_irr : ∀ v, ¬ T v v) (hT_asym : ∀ u v, T u v → ¬ T v u)
    (hT_tot : ∀ u v, u ≠ v → T u v ∨ T v u)
    (hsub : ∀ u v, D u v → T u v)
    (hkeep : ∀ u v, v ∈ exactSecondN T u → v ∈ exactSecondN D u)
    (hdel : ∀ u v, T u v → ¬ D u v → v ∈ exactSecondN D u)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (c : ℝ) :
    0 ≤ mquadShift D w c := by
  have hD_irr : ∀ v, ¬ D v v := fun v h => hT_irr v (hsub v v h)
  have hD_asym : ∀ u v, D u v → ¬ D v u := fun u v h1 h2 => hT_asym u v (hsub u v h1) (hsub v u h2)
  have hT : IsTour T := ⟨hT_irr, fun u v hne => by
    rcases hT_tot u v hne with h | h
    · exact Or.inl ⟨h, hT_asym u v h⟩
    · exact Or.inr ⟨h, hT_asym v u h⟩⟩
  refine mquadShift_ge_two_huber D hD_irr hD_asym w hw c fun t => ?_
  set Δ : ℝ := ∑ a : V, ∑ b : V, if T a b ∧ ¬ D a b then w a * w b else 0
  -- 1. Huber Lipschitz drop `≤ 2 * Δ`:
  have hhub_drop : (∑ v : V, huber (w v) ((∑ y : V, tourSkew T v y * w y) + t)) -
      (∑ v : V, huber (w v) ((∑ y : V, tourSkew D v y * w y) + t)) ≤ 2 * Δ := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ v : V, huber (w v) ((∑ y : V, tourSkew T v y * w y) + t) -
        huber (w v) ((∑ y : V, tourSkew D v y * w y) + t) ≤
        w v * ∑ y : V, ((if T v y ∧ ¬ D v y then w y else 0) + (if T y v ∧ ¬ D y v then w y else 0)) := fun v => by
      have h1 : huber (w v) ((∑ y : V, tourSkew T v y * w y) + t) -
          huber (w v) ((∑ y : V, tourSkew D v y * w y) + t) ≤
          |huber (w v) ((∑ y : V, tourSkew T v y * w y) + t) -
           huber (w v) ((∑ y : V, tourSkew D v y * w y) + t)| := le_abs_self _
      have h2 := huber_lipschitz (hw v) ((∑ y : V, tourSkew T v y * w y) + t)
        ((∑ y : V, tourSkew D v y * w y) + t)
      have h3 : |((∑ y : V, tourSkew T v y * w y) + t) - ((∑ y : V, tourSkew D v y * w y) + t)| ≤
          ∑ y : V, ((if T v y ∧ ¬ D v y then w y else 0) + (if T y v ∧ ¬ D y v then w y else 0)) := by
        have hsub_s : ((∑ y : V, tourSkew T v y * w y) + t) - ((∑ y : V, tourSkew D v y * w y) + t) =
            ∑ y : V, (tourSkew T v y - tourSkew D v y) * w y := by
          rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hsub_s]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (hw y)]
        have hts : |tourSkew T v y - tourSkew D v y| ≤
            (if T v y ∧ ¬ D v y then (1 : ℝ) else 0) + (if T y v ∧ ¬ D y v then (1 : ℝ) else 0) := by
          unfold tourSkew
          by_cases h1' : T v y
          · have h2' : ¬ T y v := hT_asym v y h1'
            have h3' : ¬ D y v := fun h => h2' (hsub y v h)
            by_cases hd : D v y <;> simp [h1', h2', h3', hd]
          · have hd1 : ¬ D v y := fun h => h1' (hsub v y h)
            by_cases h2' : T y v
            · by_cases hd2 : D y v <;> simp [h1', hd1, h2', hd2]
            · have hd2 : ¬ D y v := fun h => h2' (hsub y v h)
              simp [h1', hd1, h2', hd2]
        have hrw : ((if T v y ∧ ¬ D v y then (1 : ℝ) else 0) + (if T y v ∧ ¬ D y v then (1 : ℝ) else 0)) * w y =
            (if T v y ∧ ¬ D v y then w y else 0) + (if T y v ∧ ¬ D y v then w y else 0) := by
          split_ifs <;> ring
        nlinarith [hw y, hts, hrw]
      nlinarith [h1, h2, h3, hw v]
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
    have hrhs : ∑ v : V, w v * ∑ y : V, ((if T v y ∧ ¬ D v y then w y else 0) +
        (if T y v ∧ ¬ D y v then w y else 0)) = 2 * Δ := by
      simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      have hS1 : ∑ v : V, ∑ y : V, w v * (if T v y ∧ ¬ D v y then w y else 0) = Δ := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      have hS2 : ∑ v : V, ∑ y : V, w v * (if T y v ∧ ¬ D y v then w y else 0) = Δ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [hS1, hS2]; ring
    linarith
  -- 2. Arc term gains `+Δ`:
  have hA_gain : (∑ u : V, ∑ v ∈ outN T u, w u * w v) - (∑ u : V, ∑ v ∈ outN D u, w u * w v) = Δ := by
    have hT1 : ∀ u : V, (∑ v ∈ outN T u, w u * w v) = ∑ v : V, if T u v then w u * w v else 0 :=
      fun u => sum_outN_eq T u _
    have hD1 : ∀ u : V, (∑ v ∈ outN D u, w u * w v) = ∑ v : V, if D u v then w u * w v else 0 :=
      fun u => sum_outN_eq D u _
    simp_rw [hT1, hD1]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : T u v
    · by_cases h2 : D u v <;> simp [h1, h2]
    · have h2 : ¬ D u v := fun h => h1 (hsub u v h)
      simp [h1, h2]
  -- 3. Second-neighborhood term gains `≥ +Δ`:
  have hN2_gain : (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) + Δ ≤
      ∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v := by
    have hrow : ∀ u : V, (∑ v ∈ exactSecondN T u, w u * w v) +
        (∑ v : V, if T u v ∧ ¬ D u v then w u * w v else 0) ≤
        ∑ v ∈ exactSecondN D u, w u * w v := fun u => by
      have hfT : (∑ v ∈ exactSecondN T u, w u * w v) =
          ∑ v : V, if v ∈ exactSecondN T u then w u * w v else 0 := by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
      have hfD : (∑ v ∈ exactSecondN D u, w u * w v) =
          ∑ v : V, if v ∈ exactSecondN D u then w u * w v else 0 := by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
      rw [hfT, hfD, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h1 : v ∈ exactSecondN T u
      · have hnotT : ¬ T u v := (mem_exactSecondN.mp h1).2.1
        have hD2 : v ∈ exactSecondN D u := hkeep u v h1
        simp [h1, hnotT, hD2]
      · by_cases h2 : T u v ∧ ¬ D u v
        · have hD2 : v ∈ exactSecondN D u := hdel u v h2.1 h2.2
          simp [h1, h2, hD2]
        · by_cases h3 : v ∈ exactSecondN D u
          · simp [h1, h2, h3]; exact mul_nonneg (hw u) (hw v)
          · simp [h1, h2, h3]
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hrow u
    rw [Finset.sum_add_distrib] at hsum; exact hsum
  -- 4. Combine with `translatedHuber_nonneg T hT w hw t`:
  have hRT := translatedHuber_nonneg T hT w hw t
  have hdiffT : (∑ u : V, ∑ v ∈ exactSecondN T u, w u * w v) - (∑ u : V, ∑ v ∈ outN T u, w u * w v) =
      -(∑ a : V, ∑ b : V, if tourFreeArc T a b then w a * w b else 0) := by
    have htm := tournament_mquadShift_eq T hT_irr hT_asym hT_tot w 0
    unfold mquadShift at htm
    have hfeq : (∑ u : V, ∑ v : V,
        haveI := Classical.propDecidable (LeanCH.DirectCapstone.freeArc T u v)
        if LeanCH.DirectCapstone.freeArc T u v then w u * w v else 0) =
        ∑ a : V, ∑ b : V, if tourFreeArc T a b then w a * w b else 0 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : tourFreeArc T a b
      · have h2 := (tourFreeArc_iff_freeArc T hT a b).mp h
        simp only [h, h2, ↓reduceIte]
      · have h2 : ¬ LeanCH.DirectCapstone.freeArc T a b := fun h' => h ((tourFreeArc_iff_freeArc T hT a b).mpr h')
        simp only [h, h2, ↓reduceIte]
    linarith
  linarith


end TournamentClosure


end

end LeanCH.DirectCapstone
