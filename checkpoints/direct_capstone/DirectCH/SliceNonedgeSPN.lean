import checkpoints.direct_capstone.DirectCH.PhiVectorSPN

/-! # Slice Non-Edge-Only `SPN` (`M_{Φ_q} ∈ PSD + NE_{≥0}`) & Refutation of Simultaneous Unit-Capped `SPN`

Two clean structural results separating the `t = W` slice `M_{Φ_q}(D) = (J - q A)ᵀ(J - q A) - I`
from the minimized all-shift matrix `M̃_{Φ_q}(D)`:

1. **Refutation of Simultaneous Unit-Capped `SPN` even at `q = 2` (`n = 8`):**
   `UnitCap.BoxTests.cuts` shows that for each sign orthant, a single unit-capped cut
   `0 ≤ N ≤ J - I` controls all signed rank-one tests on `mSubMatForm`. We prove via an
   explicit strongly connected 8-vertex oriented graph (27 arcs, unique non-edge `{1, 2}`)
   and an exact integer rank-2 witness `(v₁, v₂)` that **no single** `UnitCap.Capped N`
   controls `mSubMatForm (adjMat D) 2` simultaneously on all vectors (not even on `{v₁, v₂}`),
   even though `mSubMatForm` is unconditionally copositive at `q = 2` and ordinary `SPN` passes
   (with `N₁₂ > 1`).

2. **Slice Non-Edge-Only `SPN` (`SliceNonedgeSPN`):**
   While `NonedgeSPN` refutes non-edge-only `SPN` on the all-shift matrix `M̃_{Φ₃}`, the `t = W`
   slice `M_{Φ_q}(D) ∈ PSD + NE_{≥0}` remains unobstructed and still implies full literal
   `CH.CaccettaHaggkvistConjecture`. We prove:
   - `sliceNonedgeSPN_q2`: holds unconditionally for EVERY oriented graph (`IsQFree D 2`).
   - `vectorNormUsq_transitiveTournament_all_q` and `_gap`: for EVERY `q ≥ 2` and EVERY `n`,
     `M_{Φ_q}(T_n)` is purely positive semidefinite (no non-edge correction needed at all),
     with explicit gap `(q - 2) / (q² - q + 2)` for `n ≥ 2`.
   - `vectorNormUsq_support_mono`: deleting any zero-weight vertex only decreases `vectorNormUsq`.
   - `literal_CH_of_sliceNonedgeSPN`: `SliceNonedgeSPN` on all `q`-free digraphs implies literal `CH`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-- **Slice Non-Edge-Only `SPN` Property (`M_{Φ_q}(D) ∈ PSD + NE_{≥0}`):**
    Dual vector form: `vectorNormUsq q D v ≥ 0` for every vector family `v : V → ι → ℝ` whose
    Gram matrix is nonnegative on **non-edges only** (`u ≠ z`, `¬ D u z`, `¬ D z u`). -/
def SliceNonedgeSPN {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : V → ι → ℝ),
    (∀ u z : V, u ≠ z → ¬ D u z → ¬ D z u → 0 ≤ ∑ k : ι, v u k * v z k) →
    0 ≤ vectorNormUsq q D v

/-- **Parametric Rank-1-Negative Identity for `vectorNormUsq` (All Oriented Graphs, All `q`, All `λ`):**
    For EVERY oriented graph `D` (`IsQFree D 2`), EVERY `q : ℕ`, EVERY `l : ℝ`, and EVERY vector
    family `v : V → ι → ℝ`:
    `vectorNormUsq q D v = ∑ u k, (V_k - l v_{uk} - q (Av)_{uk})² + l q ∑_{NE} ⟨v_u, v_z⟩
      + (l q - 1 - l²) ∑ u k, v_{uk}² - l (q - 2) ∑ k, V_k²`.
    At `q = 2, l = 1` this gives `sliceNonedgeSPN_q2` in one line; at `l = q / 2` it closes the
    entire mean-zero subspace `1⊥` for ALL oriented graphs and ALL `q ≥ 2` with gap `q²/4 - 1`. -/
theorem vectorNormUsq_parametric_identity {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (l : ℝ) (v : V → ι → ℝ) :
    vectorNormUsq q D v =
      (∑ u : V, ∑ k : ι, ((∑ x : V, v x k) - l * v u k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) +
      l * (q : ℝ) * (∑ u : V, ∑ z : V,
        if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then ∑ k : ι, v u k * v z k else 0) +
      (l * (q : ℝ) - 1 - l ^ 2) * (∑ u : V, ∑ k : ι, (v u k) ^ 2) -
      l * ((q : ℝ) - 2) * (∑ k : ι, (∑ x : V, v x k) ^ 2) := by
  have hirr : ∀ u : V, ¬ D u u := fun u h => hf 1 (by decide) (by decide) u ⟨u, h, rfl⟩
  have hasym : ∀ u z : V, D u z → ¬ D z u := fun u z h1 h2 =>
    hf 2 (by decide) (by decide) u ⟨z, h1, u, h2, rfl⟩
  -- For each coordinate `k`, relate `2 ∑_u v_{uk} ∑_{z ∈ outN u} v_{zk}` to `V_k² - ∑ v_{uk}² - ∑_{NE} v_{uk} v_{zk}`
  have hcoord : ∀ k : ι,
      (∑ u : V, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) - (∑ u : V, (v u k) ^ 2) =
      (∑ u : V, ((∑ x : V, v x k) - l * v u k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) +
      l * (q : ℝ) * (∑ u : V, ∑ z : V,
        if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then v u k * v z k else 0) +
      (l * (q : ℝ) - 1 - l ^ 2) * (∑ u : V, (v u k) ^ 2) -
      l * ((q : ℝ) - 2) * (∑ x : V, v x k) ^ 2 := by
    intro k
    have horient : 2 * (∑ u : V, v u k * ∑ z ∈ outN D u, v z k) =
        (∑ x : V, v x k) ^ 2 - (∑ u : V, (v u k) ^ 2) -
        (∑ u : V, ∑ z : V, if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then v u k * v z k else 0) := by
      have harc : (∑ u : V, v u k * ∑ z ∈ outN D u, v z k) =
          ∑ u : V, ∑ z : V, if D u z then v u k * v z k else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [sum_outN_eq D u (fun z => v z k), Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      have harc_sym : (∑ u : V, ∑ z : V, if D u z then v u k * v z k else 0) =
          ∑ u : V, ∑ z : V, if D z u then v u k * v z k else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => by
          split_ifs <;> ring
      have htot : (∑ x : V, v x k) ^ 2 = ∑ u : V, ∑ z : V, v u k * v z k := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
      have hdiag : (∑ u : V, (v u k) ^ 2) =
          ∑ u : V, ∑ z : V, if u = z then v u k * v z k else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single u]
        · simp [sq]
        · intro z _ hzu; simp [hzu.symm]
        · intro h; exact absurd (Finset.mem_univ u) h
      have hpart : ∀ u z : V,
          v u k * v z k =
            (if u = z then v u k * v z k else 0) +
            (if D u z then v u k * v z k else 0) +
            (if D z u then v u k * v z k else 0) +
            (if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then v u k * v z k else 0) := by
        intro u z
        by_cases huz : u = z
        · subst huz; simp [hirr u]
        · by_cases hduz : D u z
          · have hndzu := hasym u z hduz; simp [huz, hduz, hndzu]
          · by_cases hdzu : D z u
            · simp [huz, hduz, hdzu]
            · simp [huz, hduz, hdzu]
      have hsum_part : (∑ u : V, ∑ z : V, v u k * v z k) =
          (∑ u : V, ∑ z : V, if u = z then v u k * v z k else 0) +
          (∑ u : V, ∑ z : V, if D u z then v u k * v z k else 0) +
          (∑ u : V, ∑ z : V, if D z u then v u k * v z k else 0) +
          (∑ u : V, ∑ z : V, if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then v u k * v z k else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => hpart u z
      rw [harc, htot, hdiag]
      linarith [harc_sym, hsum_part]
    have hexpand : (∑ u : V, ((∑ x : V, v x k) - l * v u k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) =
        (∑ u : V, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) -
        2 * l * (∑ x : V, v x k) ^ 2 +
        2 * l * (q : ℝ) * (∑ u : V, v u k * ∑ z ∈ outN D u, v z k) +
        l ^ 2 * (∑ u : V, (v u k) ^ 2) := by
      have hpt : ∀ u : V,
          ((∑ x : V, v x k) - l * v u k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2 =
          ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2 -
          2 * l * (v u k * ∑ x : V, v x k) +
          2 * l * (q : ℝ) * (v u k * ∑ z ∈ outN D u, v z k) +
          l ^ 2 * (v u k) ^ 2 := fun u => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hV2 : (∑ u : V, v u k * ∑ x : V, v x k) = (∑ x : V, v x k) ^ 2 := by
        rw [← Finset.sum_mul, sq]
      rw [hV2]
    have hlq : 2 * l * (q : ℝ) * (∑ u : V, v u k * ∑ z ∈ outN D u, v z k) =
        l * (q : ℝ) * ((∑ x : V, v x k) ^ 2 - (∑ u : V, (v u k) ^ 2) -
          ∑ u : V, ∑ z : V, if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then v u k * v z k else 0) := by
      have h := congrArg (fun x => l * (q : ℝ) * x) horient
      linarith
    linarith [hlq, hexpand]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl fun k _ => hcoord k
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hne_swap : (∑ k : ι, ∑ u : V, ∑ z : V,
        if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then v u k * v z k else 0) =
      ∑ u : V, ∑ z : V, if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then ∑ k : ι, v u k * v z k else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  unfold vectorNormUsq
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun u k => ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun u k => (v u k) ^ 2)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun u k => ((∑ x : V, v x k) - l * v u k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2)]
  rw [← hne_swap]
  exact hsum

/-- **Unconditional `1⊥` (Mean-Zero) Non-Edge-Only `SPN` with Explicit Gap `q²/4 - 1` (ALL Oriented Graphs, ALL `q ≥ 2`):**
    Taking `l = q / 2` in `vectorNormUsq_parametric_identity`, for EVERY oriented graph `D`
    (no `q`-freeness needed!), EVERY `q ≥ 2`, and EVERY mean-zero vector family `v` (`∑_x v_x = 0`)
    with nonnegative Gram entries on non-edges only,
    `((q : ℝ) ^ 2 / 4 - 1) * ∑ u k, (v u k) ^ 2 ≤ vectorNormUsq q D v`. -/
theorem vectorNormUsq_meanZero_nonedge_gap {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (v : V → ι → ℝ) (hzero : ∀ k : ι, ∑ x : V, v x k = 0)
    (hne : ∀ u z : V, u ≠ z → ¬ D u z → ¬ D z u → 0 ≤ ∑ k : ι, v u k * v z k) :
    ((q : ℝ) ^ 2 / 4 - 1) * (∑ u : V, ∑ k : ι, (v u k) ^ 2) ≤ vectorNormUsq q D v := by
  have hid := vectorNormUsq_parametric_identity q D hf ((q : ℝ) / 2) v
  have hV0 : ∑ k : ι, (∑ x : V, v x k) ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hzero k]; norm_num
  have hsq_nn : 0 ≤ ∑ u : V, ∑ k : ι,
      ((∑ x : V, v x k) - (q : ℝ) / 2 * v u k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hne_nn : 0 ≤ (q : ℝ) / 2 * (q : ℝ) * ∑ u : V, ∑ z : V,
      if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then ∑ k : ι, v u k * v z k else 0 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun z _ => ?_)
    split_ifs with h
    · exact hne u z h.1 h.2.1 h.2.2
    · exact le_rfl
  have hcoeff : (q : ℝ) / 2 * (q : ℝ) - 1 - ((q : ℝ) / 2) ^ 2 = (q : ℝ) ^ 2 / 4 - 1 := by ring
  rw [hid, hV0, mul_zero, sub_zero, hcoeff]
  linarith

/-- **Unconditional `SliceNonedgeSPN` via Any Signed Reverse Equalizer `(l I + q Aᵀ) a = c 1`:**
    For EVERY oriented graph `D` on `n ≥ 1` vertices (NO regularity, NO `q`-freeness, NO sign
    constraint on `a`!), if `0 ≤ l`, `l ^ 2 + 1 ≤ l * q`, and some signed vector `a : V → ℝ`
    satisfies `∀ z, l * a z + q * ∑ u ∈ inN D z, a u = c` with
    `(l * (q - 2) * n - (l * q - 1 - l ^ 2)) * (∑ u, (a u) ^ 2) ≤ n * ((∑ u, a u) - c) ^ 2`,
    then `SliceNonedgeSPN q D` holds unconditionally with explicit non-edge matrix `N = l q E`. -/
theorem sliceNonedgeSPN_of_reverseEqualizer_gap {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (hn : 1 ≤ Fintype.card V)
    (l c : ℝ) (hl_nn : 0 ≤ l) (hl_disc : l ^ 2 + 1 ≤ l * (q : ℝ))
    (a : V → ℝ) (ha_pos : 0 < ∑ u : V, (a u) ^ 2)
    (ha_eq : ∀ z : V, l * a z + (q : ℝ) * ∑ u ∈ inN D z, a u = c)
    (hgap : (l * ((q : ℝ) - 2) * (Fintype.card V : ℝ) - (l * (q : ℝ) - 1 - l ^ 2)) *
        (∑ u : V, (a u) ^ 2) ≤
      (Fintype.card V : ℝ) * ((∑ u : V, a u) - c) ^ 2) :
    SliceNonedgeSPN q D := by
  intro ι _ v hne
  have hid := vectorNormUsq_parametric_identity q D hf l v
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hne_nn : 0 ≤ l * (q : ℝ) * ∑ u : V, ∑ z : V,
      if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then ∑ k : ι, v u k * v z k else 0 := by
    refine mul_nonneg (mul_nonneg hl_nn (Nat.cast_nonneg q))
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun z _ => ?_)
    split_ifs with h
    · exact hne u z h.1 h.2.1 h.2.2
    · exact le_rfl
  have hcs_gen : ∀ f g : V → ℝ,
      (∑ u : V, f u * g u) ^ 2 ≤ (∑ u : V, (f u) ^ 2) * (∑ u : V, (g u) ^ 2) := by
    intro f g
    have hnn : 0 ≤ ∑ u : V, ∑ z : V, (f u * g z - f z * g u) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ u : V, ∑ z : V, (f u * g z - f z * g u) ^ 2) =
        2 * ((∑ u : V, (f u) ^ 2) * (∑ u : V, (g u) ^ 2)) - 2 * (∑ u : V, f u * g u) ^ 2 := by
      have h1 : ∀ u z : V, (f u * g z - f z * g u) ^ 2 =
          (f u) ^ 2 * (g z) ^ 2 - 2 * ((f u * g u) * (f z * g z)) + (f z) ^ 2 * (g u) ^ 2 :=
        fun _ _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hB : (∑ u : V, ∑ z : V, (f z) ^ 2 * (g u) ^ 2) =
          (∑ u : V, (f u) ^ 2) * (∑ z : V, (g z) ^ 2) := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.sum_mul, hB, ← Finset.sum_mul, ← sq]; ring
    linarith
  have hcs_coord : ∀ k : ι,
      l * ((q : ℝ) - 2) * (∑ x : V, v x k) ^ 2 ≤
        (∑ u : V, ((∑ x : V, v x k) - l * v u k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) +
        (l * (q : ℝ) - 1 - l ^ 2) * (∑ u : V, (v u k) ^ 2) := by
    intro k
    let S : ℝ := ∑ x : V, v x k
    let r : V → ℝ := fun u => S - l * v u k - (q : ℝ) * ∑ z ∈ outN D u, v z k
    have hpair : (∑ u : V, a u * r u) = ((∑ u : V, a u) - c) * S := by
      have harc : (∑ u : V, a u * ∑ z ∈ outN D u, v z k) =
          ∑ z : V, (∑ u ∈ inN D z, a u) * v z k := by
        have h1 : (∑ u : V, a u * ∑ z ∈ outN D u, v z k) =
            ∑ u : V, ∑ z : V, if D u z then a u * v z k else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [sum_outN_eq D u (fun z => v z k), Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [sum_inN_eq D z a, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      have hlin : (∑ u : V, a u * r u) =
          (∑ u : V, a u) * S - ∑ z : V, (l * a z + (q : ℝ) * ∑ u ∈ inN D z, a u) * v z k := by
        have hpt : ∀ u : V, a u * r u =
            a u * S - l * (a u * v u k) - (q : ℝ) * (a u * ∑ z ∈ outN D u, v z k) :=
          fun u => by dsimp only [r]; ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [harc]
        have hcomb : (∑ z : V, (l * a z + (q : ℝ) * ∑ u ∈ inN D z, a u) * v z k) =
            l * (∑ u : V, a u * v u k) + (q : ℝ) * ∑ z : V, (∑ u ∈ inN D z, a u) * v z k := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hcomb]; ring
      rw [hlin]
      simp_rw [ha_eq, ← Finset.mul_sum]
      dsimp only [S]; ring
    have hcs1 : (((∑ u : V, a u) - c) * S) ^ 2 ≤ (∑ u : V, (a u) ^ 2) * (∑ u : V, (r u) ^ 2) := by
      rw [← hpair]; exact hcs_gen a r
    have hcs2 : S ^ 2 ≤ (Fintype.card V : ℝ) * ∑ u : V, (v u k) ^ 2 := by
      have h := hcs_gen (fun _ => (1 : ℝ)) (fun u => v u k)
      simpa [S] using h
    have hdisc_nn : 0 ≤ l * (q : ℝ) - 1 - l ^ 2 := by linarith
    have h1 : (Fintype.card V : ℝ) * (((∑ u : V, a u) - c) ^ 2 * S ^ 2) ≤
        (Fintype.card V : ℝ) * ((∑ u : V, (a u) ^ 2) * ∑ u : V, (r u) ^ 2) := by
      rw [← mul_pow]; exact mul_le_mul_of_nonneg_left hcs1 hn_pos.le
    have h2 : (l * (q : ℝ) - 1 - l ^ 2) * (∑ u : V, (a u) ^ 2) * S ^ 2 ≤
        (Fintype.card V : ℝ) * ((∑ u : V, (a u) ^ 2) * ((l * (q : ℝ) - 1 - l ^ 2) * ∑ u : V, (v u k) ^ 2)) := by
      have h := mul_le_mul_of_nonneg_left hcs2 (mul_nonneg hdisc_nn ha_pos.le)
      linarith
    have h3 := mul_le_mul_of_nonneg_right hgap (sq_nonneg S)
    have hcomb : (Fintype.card V : ℝ) * (∑ u : V, (a u) ^ 2) * (l * ((q : ℝ) - 2) * S ^ 2) ≤
        (Fintype.card V : ℝ) * (∑ u : V, (a u) ^ 2) *
          ((∑ u : V, (r u) ^ 2) + (l * (q : ℝ) - 1 - l ^ 2) * ∑ u : V, (v u k) ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hcomb (mul_pos hn_pos ha_pos)
  have hsum_cs := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset ι)) => hcs_coord k
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_cs
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k u => ((∑ x : V, v x k) - l * v u k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2)] at hsum_cs
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k u => (v u k) ^ 2)] at hsum_cs
  rw [hid]
  linarith

/-- **Unconditional `SliceNonedgeSPN` on Every `r`-In-Regular Oriented Graph Obeying the Parametric Gap:**
    Specialization of `sliceNonedgeSPN_of_reverseEqualizer_gap` to `a ≡ 1`, `c = l + q r`.
    At `q = 3, l = 1`: EVERY `r`-in-regular oriented graph with `(n - 3r - 1)² ≥ n - 1`
    satisfies `SliceNonedgeSPN 3 D` with explicit non-edge matrix `N = 3 E`. -/
theorem sliceNonedgeSPN_of_inRegular_gap {V : Type*} [Fintype V] [DecidableEq V]
    (q r : ℕ) (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (hn : 1 ≤ Fintype.card V)
    (hin : ∀ z : V, (inN D z).card = r)
    (l : ℝ) (hl_nn : 0 ≤ l) (hl_disc : l ^ 2 + 1 ≤ l * (q : ℝ))
    (hgap : l * ((q : ℝ) - 2) * (Fintype.card V : ℝ) ≤
      ((Fintype.card V : ℝ) - l - (q : ℝ) * (r : ℝ)) ^ 2 + (l * (q : ℝ) - 1 - l ^ 2)) :
    SliceNonedgeSPN q D := by
  refine sliceNonedgeSPN_of_reverseEqualizer_gap q D hf hn l (l + (q : ℝ) * (r : ℝ)) hl_nn hl_disc
    (fun _ => 1) (by simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; exact_mod_cast hn)
    (fun z => by simp [hin z]) ?_
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have h1 : (Fintype.card V : ℝ) - (l + (q : ℝ) * (r : ℝ)) =
      (Fintype.card V : ℝ) - l - (q : ℝ) * (r : ℝ) := by ring
  rw [h1]
  nlinarith

/-- **Unconditional Slice Non-Edge-Only `SPN` at `q = 2`:**
    Immediate 1-line specialization of `vectorNormUsq_parametric_identity` at `q = 2, l = 1`.
    Strengthens `vectorNormUsq_q2_nonneg` by requiring `⟨v_u, v_z⟩ ≥ 0` **only on non-edges**. -/
theorem sliceNonedgeSPN_q2 {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2) :
    SliceNonedgeSPN 2 D := by
  intro ι _ v hne
  have hid := vectorNormUsq_parametric_identity 2 D hf 1 v
  have hsq_nn : 0 ≤ ∑ u : V, ∑ k : ι,
      ((∑ x : V, v x k) - 1 * v u k - (2 : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hne_nn : 0 ≤ ∑ u : V, ∑ z : V,
      if u ≠ z ∧ ¬ D u z ∧ ¬ D z u then ∑ k : ι, v u k * v z k else 0 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun z _ => by
      split_ifs with h
      · exact hne u z h.1 h.2.1 h.2.2
      · exact le_rfl
  rw [hid]
  push_cast
  linarith

/-- **Direct Bridge from `SliceNonedgeSPN` to Full Literal `CH`:** -/
theorem literal_CH_of_sliceNonedgeSPN
    (hslice : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q → SliceNonedgeSPN q D) :
    CH.CaccettaHaggkvistConjecture := by
  refine literal_CH_of_vectorNormUsq fun q m hq hm D _ hf v hgram => ?_
  exact hslice q m hq hm D hf Unit v (fun u z _ _ _ => hgram u z)

/-- **Support Monotonicity for `vectorNormUsq` (All PSD Vector Families):**
    Deleting any zero-weight vertex `z` (`∀ k, v z k = 0`) only decreases `vectorNormUsq`. -/
theorem vectorNormUsq_support_mono {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (v : V → ι → ℝ) (z : V) (hz : ∀ k : ι, v z k = 0) :
    vectorNormUsq q (fun a b : {u : V // u ≠ z} => D a.1 b.1) (fun a => v a.1) ≤
      vectorNormUsq q D v := by
  let S := {u : V // u ≠ z}
  let D' : S → S → Prop := fun a b => D a.1 b.1
  let v' : S → ι → ℝ := fun a => v a.1
  have hsum_all : ∀ k : ι, (∑ x : S, v' x k) = ∑ x : V, v x k := by
    intro k
    have h1 : ∑ x : V, v x k = v z k + ∑ x ∈ Finset.univ.erase z, v x k :=
      (Finset.add_sum_erase Finset.univ (fun x => v x k) (Finset.mem_univ z)).symm
    rw [h1, hz k, zero_add]
    refine Finset.sum_bij (fun (a : S) _ => a.1) (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
      (fun a _ b _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hout_eq : ∀ (a : S) (k : ι), (∑ y ∈ outN D' a, v' y k) = ∑ y ∈ outN D a.1, v y k := by
    intro a k
    rw [sum_outN_eq D' a (fun y => v' y k), sum_outN_eq D a.1 (fun y => v y k)]
    have h1 : ∑ y : V, (if D a.1 y then v y k else 0) =
        (if D a.1 z then v z k else 0) + ∑ y ∈ Finset.univ.erase z, (if D a.1 y then v y k else 0) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)).symm
    rw [h1, hz k, ite_self, zero_add]
    refine Finset.sum_bij (fun (b : S) _ => b.1) (fun b _ => Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
      (fun b _ c _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hdiag : (∑ a : S, ∑ k : ι, (v' a k) ^ 2) = ∑ u : V, ∑ k : ι, (v u k) ^ 2 := by
    have h1 : ∑ u : V, (∑ k : ι, (v u k) ^ 2) =
        (∑ k : ι, (v z k) ^ 2) + ∑ u ∈ Finset.univ.erase z, ∑ k : ι, (v u k) ^ 2 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)).symm
    have hz0 : ∑ k : ι, (v z k) ^ 2 = 0 := Finset.sum_eq_zero fun k _ => by rw [hz k]; norm_num
    rw [h1, hz0, zero_add]
    refine Finset.sum_bij (fun (a : S) _ => a.1) (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
      (fun a _ b _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hmain : (∑ a : S, ∑ k : ι, ((∑ x : S, v' x k) - (q : ℝ) * ∑ y ∈ outN D' a, v' y k) ^ 2) ≤
      ∑ u : V, ∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ y ∈ outN D u, v y k) ^ 2 := by
    have h1 : ∑ u : V, (∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ y ∈ outN D u, v y k) ^ 2) =
        (∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ y ∈ outN D z, v y k) ^ 2) +
        ∑ u ∈ Finset.univ.erase z, ∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ y ∈ outN D u, v y k) ^ 2 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)).symm
    rw [h1]
    have hsub : (∑ a : S, ∑ k : ι, ((∑ x : S, v' x k) - (q : ℝ) * ∑ y ∈ outN D' a, v' y k) ^ 2) =
        ∑ u ∈ Finset.univ.erase z, ∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ y ∈ outN D u, v y k) ^ 2 := by
      refine Finset.sum_bij (fun (a : S) _ => a.1) (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
        (fun a _ b _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
        (fun a _ => Finset.sum_congr rfl fun k _ => by rw [hsum_all k, hout_eq a k])
    rw [hsub]
    have hz_nn : 0 ≤ ∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ y ∈ outN D z, v y k) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    linarith
  unfold vectorNormUsq
  linarith

/-- **Scalar Pure-PSD Bound on Every Transitive Tournament `T_n` (`n ≥ 2`, All `q ≥ 2`):**
    With `y_i = ∑_x v_x - q ∑_{j > i} v_j`, the telescoping identities `y_i - y_{i-1} = q v_i`
    (`i ≥ 1`) and `y_0 + (q - 1) y_{n-1} = q v_0` give
    `q² ∑ v_i² ≤ (q² - q + 2) ∑ y_i²` for ALL signed `v : Fin n → ℝ`. -/
theorem transitiveTournament_scalar_bound {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (v : Fin n → ℝ) :
    (q : ℝ) ^ 2 * (∑ i : Fin n, (v i) ^ 2) ≤
      ((q : ℝ) ^ 2 - (q : ℝ) + 2) *
        ∑ i : Fin n, ((∑ x : Fin n, v x) - (q : ℝ) * ∑ j ∈ outN (fun a b : Fin n => a < b) i, v j) ^ 2 := by
  let D : Fin n → Fin n → Prop := fun a b => a < b
  let y : Fin n → ℝ := fun i => (∑ x : Fin n, v x) - (q : ℝ) * ∑ j ∈ outN D i, v j
  have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  -- Adjacent difference identity: `y (i + 1) - y i = q * v (i + 1)`
  have hdiff : ∀ k : ℕ, (hk : k + 1 < n) →
      y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩ = (q : ℝ) * v ⟨k + 1, hk⟩ := by
    intro k hk
    dsimp only [y]
    have hout : (∑ j ∈ outN D ⟨k, by omega⟩, v j) =
        v ⟨k + 1, hk⟩ + ∑ j ∈ outN D ⟨k + 1, hk⟩, v j := by
      have hmem : (⟨k + 1, hk⟩ : Fin n) ∈ outN D ⟨k, by omega⟩ := by
        rw [mem_outN]; exact Nat.lt_succ_self k
      have herase : (outN D ⟨k, by omega⟩).erase ⟨k + 1, hk⟩ = outN D ⟨k + 1, hk⟩ := by
        ext j
        simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, mem_outN, D, Fin.lt_def]
        omega
      rw [← herase]
      exact (Finset.add_sum_erase _ _ hmem).symm
    rw [hout]
    ring
  -- Boundary identity: `y 0 + (q - 1) * y (n - 1) = q * v 0`
  have hlast : y ⟨n - 1, by omega⟩ = ∑ x : Fin n, v x := by
    dsimp only [y]
    have hemp : outN D ⟨n - 1, by omega⟩ = ∅ := by
      ext j; simp only [mem_outN, D, Fin.lt_def, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, mul_zero, sub_zero]
  have hfirst : y ⟨0, by omega⟩ + ((q : ℝ) - 1) * y ⟨n - 1, by omega⟩ =
      (q : ℝ) * v ⟨0, by omega⟩ := by
    rw [hlast]
    dsimp only [y]
    have hsplit : (∑ x : Fin n, v x) = v ⟨0, by omega⟩ + ∑ j ∈ outN D ⟨0, by omega⟩, v j := by
      have herase : (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ = outN D ⟨0, by omega⟩ := by
        ext j
        simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_univ, and_true, mem_outN, D, Fin.lt_def]
        omega
      rw [← herase]
      exact (Finset.add_sum_erase Finset.univ v (Finset.mem_univ _)).symm
    rw [hsplit]
    ring
  -- Helpers: split off index `0` or index `n - 1` from `∑ i : Fin n, f i`
  have hsum_range : ∀ f : Fin n → ℝ,
      (∑ i : Fin n, f i) = ∑ k ∈ Finset.range n, if hk : k < n then f ⟨k, hk⟩ else 0 := by
    intro f
    have h1 : (∑ i : Fin n, f i) = ∑ i : Fin n, if hk : i.val < n then f ⟨i.val, hk⟩ else 0 :=
      Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [h1, Fin.sum_univ_eq_sum_range (fun k => if hk : k < n then f ⟨k, hk⟩ else 0) n]
  have hsplit_first : ∀ f : Fin n → ℝ,
      (∑ i : Fin n, f i) = f ⟨0, by omega⟩ +
        ∑ k ∈ Finset.range (n - 1), if hk : k + 1 < n then f ⟨k + 1, hk⟩ else 0 := by
    intro f
    let F : ℕ → ℝ := fun k => if hk : k < n then f ⟨k, hk⟩ else 0
    have h1 : (∑ i : Fin n, f i) = ∑ k ∈ Finset.range n, F k := hsum_range f
    have h2 : ∑ k ∈ Finset.range n, F k = ∑ k ∈ Finset.range ((n - 1) + 1), F k :=
      congrArg (fun m => ∑ k ∈ Finset.range m, F k) (by omega)
    rw [h1, h2, Finset.sum_range_succ']
    dsimp only [F]
    simp only [show (0 : ℕ) < n by omega, ↓reduceDIte]
    ring
  have hsplit_last : ∀ f : Fin n → ℝ,
      (∑ i : Fin n, f i) = (∑ k ∈ Finset.range (n - 1), if hk : k < n then f ⟨k, hk⟩ else 0) +
        f ⟨n - 1, by omega⟩ := by
    intro f
    let F : ℕ → ℝ := fun k => if hk : k < n then f ⟨k, hk⟩ else 0
    have h1 : (∑ i : Fin n, f i) = ∑ k ∈ Finset.range n, F k := hsum_range f
    have h2 : ∑ k ∈ Finset.range n, F k = ∑ k ∈ Finset.range ((n - 1) + 1), F k :=
      congrArg (fun m => ∑ k ∈ Finset.range m, F k) (by omega)
    rw [h1, h2, Finset.sum_range_succ]
    dsimp only [F]
    simp only [show n - 1 < n by omega, ↓reduceDIte]
  -- Express `q² ∑ v_i²` as `(y 0 + (q - 1) y (n - 1))² + ∑_{k=0}^{n-2} (y (k+1) - y k)²`
  have hsum_v : (q : ℝ) ^ 2 * (∑ i : Fin n, (v i) ^ 2) =
      (y ⟨0, by omega⟩ + ((q : ℝ) - 1) * y ⟨n - 1, by omega⟩) ^ 2 +
      ∑ k ∈ Finset.range (n - 1),
        if hk : k + 1 < n then (y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩) ^ 2 else 0 := by
    rw [hsplit_first (fun i => (v i) ^ 2), mul_add, ← mul_pow, ← hfirst, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k + 1 < n := by rw [Finset.mem_range] at hk; omega
    simp only [hk', ↓reduceDIte]
    rw [hdiff k hk', mul_pow]
  -- Bound 1: `(y 0 + (q - 1) y (n-1))² ≤ q y 0² + q (q - 1) y (n-1)²`
  have hb1 : (y ⟨0, by omega⟩ + ((q : ℝ) - 1) * y ⟨n - 1, by omega⟩) ^ 2 ≤
      (q : ℝ) * (y ⟨0, by omega⟩) ^ 2 + (q : ℝ) * ((q : ℝ) - 1) * (y ⟨n - 1, by omega⟩) ^ 2 := by
    nlinarith [sq_nonneg (y ⟨0, by omega⟩ - y ⟨n - 1, by omega⟩)]
  -- Bound 2: `∑_{k=0}^{n-2} (y (k+1) - y k)² ≤ 2 y 0² + 2 y (n-1)² + 4 ∑_{1 ≤ k ≤ n-2} y k²`
  have hb2 : (∑ k ∈ Finset.range (n - 1),
        if hk : k + 1 < n then (y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩) ^ 2 else 0) ≤
      2 * (∑ k ∈ Finset.range (n - 1), if hk : k + 1 < n then (y ⟨k + 1, hk⟩) ^ 2 else 0) +
      2 * (∑ k ∈ Finset.range (n - 1), if hk : k < n then (y ⟨k, hk⟩) ^ 2 else 0) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : k + 1 < n := by rw [Finset.mem_range] at hk; omega
    have hk0 : k < n := by omega
    simp only [hk1, hk0, ↓reduceDIte]
    nlinarith [sq_nonneg (y ⟨k + 1, hk1⟩ + y ⟨k, hk0⟩)]
  -- Rewrite the two shifted sums in terms of `∑ i : Fin n, (y i)²`
  have hs_hi : (∑ k ∈ Finset.range (n - 1), if hk : k + 1 < n then (y ⟨k + 1, hk⟩) ^ 2 else 0) =
      (∑ i : Fin n, (y i) ^ 2) - (y ⟨0, by omega⟩) ^ 2 := by
    have h := hsplit_first (fun i => (y i) ^ 2); linarith
  have hs_lo : (∑ k ∈ Finset.range (n - 1), if hk : k < n then (y ⟨k, hk⟩) ^ 2 else 0) =
      (∑ i : Fin n, (y i) ^ 2) - (y ⟨n - 1, by omega⟩) ^ 2 := by
    have h := hsplit_last (fun i => (y i) ^ 2); linarith
  -- Express `∑ y_i²` as `y 0² + y (n-1)² + interior` to compare coefficients cleanly
  have hrest_nn : (y ⟨0, by omega⟩) ^ 2 + (y ⟨n - 1, by omega⟩) ^ 2 ≤ ∑ i : Fin n, (y i) ^ 2 := by
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hpair : (y ⟨0, by omega⟩) ^ 2 + (y ⟨n - 1, by omega⟩) ^ 2 =
        ∑ i ∈ ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)), (y i) ^ 2 := by
      rw [Finset.sum_pair hne]
    rw [hpair]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  -- Combine:
  -- RHS_2 = 4 ∑ y_i² - 2 y 0² - 2 y (n-1)²
  -- Total ≤ 4 ∑ y_i² + (q - 2) y 0² + (q² - q - 2) y (n-1)²
  --       ≤ 4 ∑ y_i² + (q² - q - 2) (y 0² + y (n-1)²)
  --       ≤ (q² - q + 2) ∑ y_i²!
  have hq_coeff : (q : ℝ) - 2 ≤ (q : ℝ) ^ 2 - (q : ℝ) - 2 := by nlinarith
  have hq_nn : 0 ≤ (q : ℝ) ^ 2 - (q : ℝ) - 2 := by nlinarith
  have hstep1 : (q : ℝ) * (y ⟨0, by omega⟩) ^ 2 + (q : ℝ) * ((q : ℝ) - 1) * (y ⟨n - 1, by omega⟩) ^ 2 +
      (2 * ((∑ i : Fin n, (y i) ^ 2) - (y ⟨0, by omega⟩) ^ 2) +
       2 * ((∑ i : Fin n, (y i) ^ 2) - (y ⟨n - 1, by omega⟩) ^ 2)) ≤
      ((q : ℝ) ^ 2 - (q : ℝ) + 2) * ∑ i : Fin n, (y i) ^ 2 := by
    have h1 : ((q : ℝ) - 2) * (y ⟨0, by omega⟩) ^ 2 ≤
        ((q : ℝ) ^ 2 - (q : ℝ) - 2) * (y ⟨0, by omega⟩) ^ 2 :=
      mul_le_mul_of_nonneg_right hq_coeff (sq_nonneg _)
    have h2 : ((q : ℝ) ^ 2 - (q : ℝ) - 2) * ((y ⟨0, by omega⟩) ^ 2 + (y ⟨n - 1, by omega⟩) ^ 2) ≤
        ((q : ℝ) ^ 2 - (q : ℝ) - 2) * ∑ i : Fin n, (y i) ^ 2 :=
      mul_le_mul_of_nonneg_left hrest_nn hq_nn
    linarith
  rw [hs_hi, hs_lo] at hb2
  dsimp only [y] at hsum_v hb1 hb2 hstep1
  linarith

/-- **Strict Spectral Gap for `vectorNormUsq` on Every Transitive Tournament `T_n` (`n ≥ 2`, `q ≥ 2`):**
    Purely positive semidefinite (ZERO Gram assumption on `v`!) with explicit gap `(q - 2) / (q² - q + 2)`. -/
theorem vectorNormUsq_transitiveTournament_gap {q n : ℕ} {ι : Type*} [Fintype ι]
    (hq : 2 ≤ q) (hn : 2 ≤ n) (v : Fin n → ι → ℝ) :
    ((q : ℝ) - 2) / ((q : ℝ) ^ 2 - (q : ℝ) + 2) * (∑ i : Fin n, ∑ k : ι, (v i k) ^ 2) ≤
      vectorNormUsq q (fun a b : Fin n => a < b) v := by
  have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden_pos : 0 < (q : ℝ) ^ 2 - (q : ℝ) + 2 := by nlinarith
  have hcoord : ∀ k : ι,
      ((q : ℝ) - 2) / ((q : ℝ) ^ 2 - (q : ℝ) + 2) * (∑ i : Fin n, (v i k) ^ 2) ≤
        (∑ i : Fin n, ((∑ x : Fin n, v x k) - (q : ℝ) *
          ∑ j ∈ outN (fun a b : Fin n => a < b) i, v j k) ^ 2) - ∑ i : Fin n, (v i k) ^ 2 := by
    intro k
    have hb := transitiveTournament_scalar_bound hq hn (fun i => v i k)
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    nlinarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset ι)) => hcoord k
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  unfold vectorNormUsq
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i k => (v i k) ^ 2)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i k => ((∑ x : Fin n, v x k) - (q : ℝ) *
      ∑ j ∈ outN (fun a b : Fin n => a < b) i, v j k) ^ 2)]
  exact hsum

/-- **Unconditional Pure-PSD `vectorNormUsq` on Every Transitive Tournament `T_n` (`n : ℕ`, `q ≥ 2`):** -/
theorem vectorNormUsq_transitiveTournament_all_q {q n : ℕ} {ι : Type*} [Fintype ι]
    (hq : 2 ≤ q) (v : Fin n → ι → ℝ) :
    0 ≤ vectorNormUsq q (fun a b : Fin n => a < b) v := by
  by_cases hn2 : 2 ≤ n
  · have hgap := vectorNormUsq_transitiveTournament_gap hq hn2 v
    have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hcoeff : 0 ≤ ((q : ℝ) - 2) / ((q : ℝ) ^ 2 - (q : ℝ) + 2) :=
      div_nonneg (by linarith) (by nlinarith)
    have hnn : 0 ≤ ∑ i : Fin n, ∑ k : ι, (v i k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact le_trans (mul_nonneg hcoeff hnn) hgap
  · interval_cases n
    · unfold vectorNormUsq; simp
    · unfold vectorNormUsq
      have h0 : ∀ (i : Fin 1), outN (fun a b : Fin 1 => a < b) i = ∅ := fun i => by
        ext j; simp only [mem_outN, Fin.lt_def, Finset.notMem_empty, iff_false]; omega
      simp [h0]

/-- **Unconditional `SliceNonedgeSPN` on Every Transitive Tournament `T_n` (`q ≥ 2`):** -/
theorem sliceNonedgeSPN_transitiveTournament {q n : ℕ} (hq : 2 ≤ q) :
    SliceNonedgeSPN q (fun a b : Fin n => a < b) :=
  fun _ _ v _ => vectorNormUsq_transitiveTournament_all_q hq v

/-! ### Exact Rank-2 Refutation of Simultaneous Unit-Capped `SPN` Even at `q = 2` (`n = 8`)

Strongly connected 8-vertex oriented graph with 27 arcs (tournament minus the unique non-edge `{1, 2}`):
row masks `![14, 56, 104, 240, 165, 193, 19, 71]`.
-/

namespace UnitCapRefutationQ2

private def mask : Fin 8 → ℕ := ![14, 56, 104, 240, 165, 193, 19, 71]

/-- Adjacency relation of the 8-vertex strongly connected oriented graph (27 arcs, unique non-edge `{1, 2}`). -/
def edge (i j : Fin 8) : Prop := (mask i).testBit j.val = true

instance : DecidableRel edge := fun i j => inferInstanceAs (Decidable ((mask i).testBit j.val = true))

theorem isQFree_two : IsQFree edge 2 := by
  have hloop : ∀ i, ¬ edge i i := by decide +kernel
  have htwo : ∀ i j, edge i j → ¬ edge j i := by decide +kernel
  intro k lo hi i h
  interval_cases k
  · obtain ⟨j, e, eq⟩ := h; exact hloop i (eq ▸ e)
  · obtain ⟨j, e, l, f, eq⟩ := h; exact htwo i j e (eq ▸ f)

theorem stronglyConnected : StronglyConnected edge := by
  -- Hamiltonian cycle `0 → 1 → 4 → 5 → 7 → 2 → 3 → 6 → 0`
  let next : Fin 8 → Fin 8 := ![1, 4, 3, 6, 5, 7, 0, 2]
  have hstep : ∀ i : Fin 8, edge i (next i) := by decide +kernel
  have hcover : ∀ i j : Fin 8, ∃ k : Fin 8, next^[k.val] i = j := by decide +kernel
  have hwalk : ∀ (k : ℕ) (i : Fin 8), hasWalk edge k i (next^[k] i) := by
    intro k
    induction k with
    | zero => intro i; rfl
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply]
      exact ⟨next i, hstep i, ih (next i)⟩
  intro i j
  obtain ⟨k, hk⟩ := hcover i j
  exact ⟨k.val, hk ▸ hwalk k.val i⟩

private def v1 : Fin 8 → ℝ := ![-31, -3, -3, -31, -12, -8, -13, -4]
private def v2 : Fin 8 → ℝ := ![0, 9, -4, 0, -4, 7, -1, 3]

private lemma mSub_sum_eq :
    mSubMatForm (adjMat edge) 2 v1 + mSubMatForm (adjMat edge) 2 v2 = -(460 : ℝ) / 7 := by
  unfold mSubMatForm matVec adjMat edge mask v1 v2
  rw [Fintype.card_fin]
  simp only [Fin.sum_univ_eight, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Nat.testBit]
  norm_num

private lemma charge_sum_ge (N : Fin 8 → Fin 8 → ℝ)
    (hdiag : ∀ i, N i i = 0) (hbox : ∀ i j, 0 ≤ N i j ∧ N i j ≤ 1) :
    -(62 : ℝ) ≤ (∑ i : Fin 8, ∑ j : Fin 8, N i j * (v1 i * v1 j)) +
      (∑ i : Fin 8, ∑ j : Fin 8, N i j * (v2 i * v2 j)) := by
  have hcomb : (∑ i : Fin 8, ∑ j : Fin 8, N i j * (v1 i * v1 j)) +
      (∑ i : Fin 8, ∑ j : Fin 8, N i j * (v2 i * v2 j)) =
      ∑ i : Fin 8, ∑ j : Fin 8, N i j * (v1 i * v1 j + v2 i * v2 j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hpoint : ∀ i j : Fin 8,
      (if i = j then (0 : ℝ) else min (v1 i * v1 j + v2 i * v2 j) 0) ≤
        N i j * (v1 i * v1 j + v2 i * v2 j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [hdiag i]; simp
    · simp only [hij, ↓reduceIte]
      have h0 : 0 ≤ N i j := (hbox i j).1
      have h1 : N i j ≤ 1 := (hbox i j).2
      rcases le_total 0 (v1 i * v1 j + v2 i * v2 j) with hpos | hneg
      · rw [min_eq_right hpos]; exact mul_nonneg h0 hpos
      · rw [min_eq_left hneg]; nlinarith
  have hsum_le : (∑ i : Fin 8, ∑ j : Fin 8,
        if i = j then (0 : ℝ) else min (v1 i * v1 j + v2 i * v2 j) 0) ≤
      (∑ i : Fin 8, ∑ j : Fin 8, N i j * (v1 i * v1 j)) +
      (∑ i : Fin 8, ∑ j : Fin 8, N i j * (v2 i * v2 j)) := by
    rw [hcomb]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
  have hval : (∑ i : Fin 8, ∑ j : Fin 8,
      if i = j then (0 : ℝ) else min (v1 i * v1 j + v2 i * v2 j) 0) = -(62 : ℝ) := by
    unfold v1 v2
    simp only [Fin.sum_univ_eight, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  linarith

/-- **No Simultaneous Unit-Capped `SPN` Correction Exists Even at `q = 2` (`n = 8`):**
    On `edge`, for EVERY `N` with zero diagonal and `0 ≤ N i j ≤ 1` (even without symmetry!),
    the sum of `(mSubMatForm - charge N)` on `(v1, v2)` is at most `-26 / 7 < 0`; hence no
    single unit-capped `N` controls all signed vectors simultaneously, refuting simultaneous
    unit-capped `SPN` (`UnitCap.Capped`) even for oriented graphs at `q = 2`. -/
theorem not_simultaneous_unitCap (N : Fin 8 → Fin 8 → ℝ)
    (hdiag : ∀ i, N i i = 0) (hbox : ∀ i j, 0 ≤ N i j ∧ N i j ≤ 1) :
    ¬ (∀ x : Fin 8 → ℝ,
      (∑ i : Fin 8, ∑ j : Fin 8, N i j * (x i * x j)) ≤ mSubMatForm (adjMat edge) 2 x) := by
  intro hall
  have h1 := hall v1
  have h2 := hall v2
  have hm := mSub_sum_eq
  have hc := charge_sum_ge N hdiag hbox
  linarith

end UnitCapRefutationQ2

/-- **Existential Refutation of Simultaneous Unit-Capped `SPN` at `q = 2` (`n = 8`):** -/
theorem exists_not_simultaneous_unitCap_q2_n8 :
    ∃ (D : Fin 8 → Fin 8 → Prop) (_ : DecidableRel D),
      IsQFree D 2 ∧ StronglyConnected D ∧
      ¬ ∃ N : Fin 8 → Fin 8 → ℝ,
        (∀ i, N i i = 0) ∧ (∀ i j, 0 ≤ N i j ∧ N i j ≤ 1) ∧
        ∀ x : Fin 8 → ℝ,
          (∑ i : Fin 8, ∑ j : Fin 8, N i j * (x i * x j)) ≤ mSubMatForm (adjMat D) 2 x :=
  ⟨UnitCapRefutationQ2.edge, inferInstance, UnitCapRefutationQ2.isQFree_two,
    UnitCapRefutationQ2.stronglyConnected, fun ⟨N, hdiag, hbox, hall⟩ =>
      UnitCapRefutationQ2.not_simultaneous_unitCap N hdiag hbox hall⟩

end

end LeanCH.DirectCapstone
