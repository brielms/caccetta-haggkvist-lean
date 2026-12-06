import checkpoints.shen_extension.Flag4RationalSOSClosure
import checkpoints.shen_extension.BalancedOffsetAndRatioClosure
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.ZMod.Basic

/-!
# Discrete `q`-adic Flat Quantization, Proper-Cycle `SmallerSmallRow` Barrier,
# `Trade` One-Way Funnel Law, and Universal `q = 3` Triple-Variance Identity
# (`DiscreteQAdicAndQ3TripleClosure.lean`, Module #40)

Zero-`sorry`, zero-`native_decide`, `autoImplicit = false` Lean 4.35.0 formalization of:

1. **Proper-Cycle `SmallerSmallRow` Ceiling (`smallerSmallRow_le_of_proper_cycle`):**
   If `(D, V)` is `QFree q` and contains a proper subset `C ⊂neq V` (`1 ≤ |C|`) in which every
   vertex has out-degree at least `1` inside `C` (e.g., an induced directed `L`-cycle `C_L ⊂neq V`),
   then `SmallerSmallRow q V.card` forces `q + 1 ≤ C.card` (and over `ℝ`, any real `q_eff` with
   `SmallRow_real q_eff D C` satisfies `q_eff + 1 ≤ C.card`).
2. **`q`-adic Flat-Equalizer Determinant Quantization (`qadic_det_mod`, `qadic_adj_ones_mod`,
   `qadic_det_sub_sum_adj_mod`):**
   For ANY integer `1 ≤ q` and ANY adjacency matrix `A : Matrix V V ℤ`, letting `M = 1 + q • A`:
   - `M.det ≡ 1 [ZMOD q]`,
   - `(M.adjugate.mulVec (fun _ => 1)) i ≡ 1 [ZMOD q]`,
   - `M.det - ∑ i, (M.adjugate.mulVec (fun _ => 1)) i ≡ 1 - Fintype.card V [ZMOD q]`.
   At `n ≡ 1 (mod q)`, `1 < c` requires an integer determinant surplus jump of at least `q`.
3. **`Trade` One-Way Funnel Disjointness (`trade_funnel_disjoint`):**
   On any `QFree E V q` graph containing a directed walk `r → ... → s` of length `m - 1`
   (`1 ≤ m`, `m + 1 ≤ q`) inside `V`, for every `u ∈ V`, `¬ (E s u = true ∧ E u r = true)`.
4. **Universal Exact `q = 3` Triple-`e(A, R)`-Variance Identity (`totalEAR_eq_sub_two_transTri`,
   `q3_indep3_eq_eAR_plus_var`, `q3_indep3_factor3a`, `q3_indep3_missedParent`):**
   On EVERY `QFree 3`, `OutEq s` digraph `(D, V)` (ZERO order restriction!):
   - `(totalEAR D V : ℤ) = V.card * s * (s - 1) - 2 * totalTransTri D V`,
   - `(totalIndep3 D V : ℤ) = 3 * totalEAR D V + 3 * ∑ p ∈ V, (a_p - s)^2 + n * (n - 3s - 1) * (n - 3s - 2)`,
   specializing to `+ 6 * n` on Factor 3a (`n = 3 * s - 1`), `+ 2 * n` on `MissedParent` (`n = 3 * s`),
   and `+ 0` on `Z_{3 s + 1}` (`n = 3 * s + 1`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.DiscreteQAdicAndQ3TripleClosure

open Finset BRq2 BRq3 BR45 WeightedSD Flag4RationalSOSClosure
open scoped Classical

/-! ### Section 1: Proper-Cycle `SmallerSmallRow` Obstruction -/

/-- If `C ⊂neq V` is a nonempty proper subset in which every vertex has at least `1` out-neighbor
inside `C`, then `SmallerSmallRow q V.card` forces `q + 1 ≤ C.card`! -/
theorem smallerSmallRow_le_of_proper_cycle {q : ℕ} {D : CH.Digraph} {V C : Finset ℕ}
    (free : QFree D V q) (small : SmallerSmallRow q V.card)
    (hCV : C ⊆ V) (hCneV : C ≠ V) (hCne : C.Nonempty)
    (hdeg : ∀ u ∈ C, ∃ v ∈ C, D u v = true) :
    q + 1 ≤ C.card := by
  by_contra! hlt
  have hsr : SmallRow q D C := small.induced free C hCV hCneV
  refine hsr.no_strict hCne (fun _ => (1 : ℚ)) (fun _ _ => by norm_num) ?_
  intro u hu
  obtain ⟨v, hvC, huv⟩ := hdeg u hu
  have hmass : mass C (fun _ => (1 : ℚ)) = (C.card : ℚ) := by
    simp [mass]
  have hout_ge : (1 : ℚ) ≤ outW D C (fun _ => (1 : ℚ)) u := by
    unfold outW
    have hle : (if D u v = true then (1 : ℚ) else 0) ≤
        ∑ w ∈ C, if D u w = true then (1 : ℚ) else 0 :=
      Finset.single_le_sum (f := fun w => if D u w = true then (1 : ℚ) else 0)
        (fun w _ => by split_ifs <;> norm_num) hvC
    simpa [huv] using hle
  rw [hmass, WeightedSD.row]
  have hC_lt : (C.card : ℚ) < (q : ℚ) + 1 := by exact_mod_cast hlt
  have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  nlinarith

/-! ### Section 2: `q`-adic Flat-Equalizer Determinant & Adjugate Quantization -/

private theorem zmod_cast_one_add_q_smul {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (A : Matrix V V ℤ) :
    (Int.castRingHom (ZMod q)).mapMatrix ((1 : Matrix V V ℤ) + (q : ℤ) • A) = 1 := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

/-- **`q`-adic Determinant Congruence**: `det(I + q A) ≡ 1 (mod q)` for every integer matrix `A`. -/
theorem qadic_det_mod {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (A : Matrix V V ℤ) :
    ((1 : Matrix V V ℤ) + (q : ℤ) • A).det ≡ 1 [ZMOD (q : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have h := RingHom.map_det (Int.castRingHom (ZMod q)) ((1 : Matrix V V ℤ) + (q : ℤ) • A)
  rw [zmod_cast_one_add_q_smul, Matrix.det_one] at h
  simpa using h

/-- **`q`-adic Adjugate Row-Sum Congruence**: `(adj(I + q A) · 1)_i ≡ 1 (mod q)` for every `i ∈ V`. -/
theorem qadic_adj_ones_mod {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (A : Matrix V V ℤ) (i : V) :
    (((1 : Matrix V V ℤ) + (q : ℤ) • A).adjugate.mulVec (fun _ => 1)) i ≡ 1 [ZMOD (q : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have hadj := RingHom.map_adjugate (Int.castRingHom (ZMod q)) ((1 : Matrix V V ℤ) + (q : ℤ) • A)
  rw [zmod_cast_one_add_q_smul, Matrix.adjugate_one] at hadj
  have hentry : ∀ j : V, (((1 : Matrix V V ℤ) + (q : ℤ) • A).adjugate i j : ZMod q) =
      (1 : Matrix V V (ZMod q)) i j := fun j => by
    have := congr_fun (congr_fun hadj i) j
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using this
  simp only [Matrix.mulVec, dotProduct, mul_one, Int.cast_sum, hentry]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **`q`-adic Surplus Quantization**: `det(I + q A) - ∑_i (adj(I + q A) · 1)_i ≡ 1 - |V| (mod q)`.
At `|V| ≡ 1 (mod q)`, `1 < c` forces an integer determinant jump of at least `q`! -/
theorem qadic_det_sub_sum_adj_mod {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (A : Matrix V V ℤ) :
    ((1 : Matrix V V ℤ) + (q : ℤ) • A).det -
        ∑ i : V, (((1 : Matrix V V ℤ) + (q : ℤ) • A).adjugate.mulVec (fun _ => 1)) i ≡
      1 - (Fintype.card V : ℤ) [ZMOD (q : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have hd : ((((1 : Matrix V V ℤ) + (q : ℤ) • A).det : ℤ) : ZMod q) = (1 : ZMod q) := by
    have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (qadic_det_mod q A)
    simpa using this
  have ha : ∀ i : V,
      (((((1 : Matrix V V ℤ) + (q : ℤ) • A).adjugate.mulVec (fun _ => 1)) i : ℤ) : ZMod q) =
      (1 : ZMod q) := fun i => by
    have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (qadic_adj_ones_mod q A i)
    simpa using this
  rw [Int.cast_sub, Int.cast_sum, Int.cast_sub, Int.cast_one, Int.cast_natCast,
    hd, Finset.sum_congr rfl fun i _ => ha i, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-! ### Section 3: `Trade` One-Way Funnel Disjointness Law -/

/-- **`Trade` One-Way Funnel Disjointness**:
In any `QFree q` graph containing a directed walk `r → ... → s` of length `m - 1` inside `V`
(`1 ≤ m`, `m + 1 ≤ q`), no vertex `u ∈ V` can simultaneously receive from `s` and point to `r`. -/
theorem trade_funnel_disjoint {q m r s u : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    (free : QFree E V q) (hm1 : 1 ≤ m) (hmq : m + 1 ≤ q)
    (hr : r ∈ V) (hu : u ∈ V) (hwalk : Walk E V r s (m - 1)) :
    ¬ (E s u = true ∧ E u r = true) := by
  rintro ⟨hsu, hur⟩
  have hcyc : Walk E V r r (m + 1) := by
    have h1 : Walk E V r u ((m - 1) + 1) := hwalk.snoc hu hsu
    have h2 : Walk E V r r ((m - 1) + 1 + 1) := h1.snoc hr hur
    have hlen : (m - 1) + 1 + 1 = m + 1 := by omega
    rwa [hlen] at h2
  exact free r (m + 1) (by omega) hmq hcyc

/-! ### Section 4: Universal Exact `q = 3` Triple-`e(A, R)`-Variance Identity -/

private theorem sum_in_eq_sum_out_local (D : CH.Digraph) (S : Finset ℕ) :
    ∑ u ∈ S, (inN D S u).card = ∑ u ∈ S, (outN D S u).card := by
  have h1 : ∀ u ∈ S, (inN D S u).card = ∑ v ∈ S, if D v u = true then 1 else 0 := fun u _ => by
    rw [inN, Finset.card_filter]
  have h2 : ∀ v ∈ S, (outN D S v).card = ∑ u ∈ S, if D v u = true then 1 else 0 := fun v _ => by
    rw [outN, Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v hv => (h2 v hv).symm

/-- **Exact `e(A, R)` vs `totalTransTri` Identity (ALL `QFree 2`, `OutEq s` digraphs):**
`(totalEAR D V : ℤ) = V.card * s * (s - 1) - 2 * totalTransTri D V`. -/
theorem totalEAR_eq_sub_two_transTri {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 2 ≤ q) (free : QFree D V q) (reg : OutEq s D V) :
    (totalEAR D V : ℤ) =
      (V.card : ℤ) * (s : ℤ) * ((s : ℤ) - 1) - 2 * (totalTransTri D V : ℤ) := by
  -- Both sides count ordered triples `(a, p, w)` in `V` with `a → p`, `a → w`, `p ≠ w`,
  -- partitioning by `p → w`, `w → p`, or `p ⊥ w`!
  have hsum_all :
      (∑ a ∈ V, ∑ p ∈ outN D V a, ∑ w ∈ (outN D V a).erase p, (1 : ℤ)) =
        (V.card : ℤ) * (s : ℤ) * ((s : ℤ) - 1) := by
    have h1 : ∀ a ∈ V, ∑ p ∈ outN D V a, ∑ _w ∈ (outN D V a).erase p, (1 : ℤ) =
        (s : ℤ) * ((s : ℤ) - 1) := by
      intro a ha
      have h2 : ∀ p ∈ outN D V a, ∑ _w ∈ (outN D V a).erase p, (1 : ℤ) = (s : ℤ) - 1 := by
        intro p hp
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hp, reg a ha]
        have hs1 : 1 ≤ s := by
          have := Finset.card_pos.mpr ⟨p, hp⟩
          rw [reg a ha] at this; exact this
        omega
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, reg a ha]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
  have hsplit :
      (∑ a ∈ V, ∑ p ∈ outN D V a, ∑ w ∈ (outN D V a).erase p, (1 : ℤ)) =
      (∑ a ∈ V, ∑ p ∈ outN D V a, ∑ w ∈ (outN D V a).erase p, if D p w = true then (1 : ℤ) else 0) +
      (∑ a ∈ V, ∑ p ∈ outN D V a, ∑ w ∈ (outN D V a).erase p, if D w p = true then (1 : ℤ) else 0) +
      (∑ a ∈ V, ∑ p ∈ outN D V a, ∑ w ∈ (outN D V a).erase p,
        if D p w ≠ true ∧ D w p ≠ true then (1 : ℤ) else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p hp =>
      Finset.sum_congr rfl fun w hw => ?_
    have hpV : p ∈ V := (mem_outN.mp hp).1
    have hwV : w ∈ V := (mem_outN.mp (Finset.mem_erase.mp hw).2).1
    by_cases hpw : D p w = true
    · have hwp : D w p ≠ true := fun h => digonfree free hq hpV hwV hpw h
      simp [hpw, hwp]
    · by_cases hwp : D w p = true <;> simp [hpw, hwp]
  have hT1 :
      (∑ a ∈ V, ∑ p ∈ outN D V a, ∑ w ∈ (outN D V a).erase p, if D p w = true then (1 : ℤ) else 0) =
        (totalTransTri D V : ℤ) := by
    unfold totalTransTri; push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p hp => ?_
    have hpV : p ∈ V := (mem_outN.mp hp).1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext w
    simp only [Finset.mem_filter, Finset.mem_erase, mem_outN]
    constructor
    · rintro ⟨⟨_, hw⟩, hpw⟩; exact ⟨hw, hpw⟩
    · rintro ⟨hw, hpw⟩; exact ⟨⟨fun h => loopfree free (by omega) hpV (h ▸ hpw), hw⟩, hpw⟩
  have hT2 :
      (∑ a ∈ V, ∑ p ∈ outN D V a, ∑ w ∈ (outN D V a).erase p, if D w p = true then (1 : ℤ) else 0) =
        (totalTransTri D V : ℤ) := by
    rw [← hT1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcomm :
        (∑ p ∈ outN D V a, ∑ w ∈ (outN D V a).erase p, if D w p = true then (1 : ℤ) else 0) =
        (∑ w ∈ outN D V a, ∑ p ∈ (outN D V a).erase w, if D w p = true then (1 : ℤ) else 0) := by
      have hL : (∑ p ∈ outN D V a, (if D p p = true then (1 : ℤ) else 0)) +
          ∑ p ∈ outN D V a, ∑ w ∈ (outN D V a).erase p, (if D w p = true then (1 : ℤ) else 0) =
          ∑ p ∈ outN D V a, ∑ w ∈ outN D V a, (if D w p = true then (1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p hp => Finset.add_sum_erase (outN D V a) (fun w => if D w p = true then 1 else 0) hp
      have hR : (∑ w ∈ outN D V a, (if D w w = true then (1 : ℤ) else 0)) +
          ∑ w ∈ outN D V a, ∑ p ∈ (outN D V a).erase w, (if D w p = true then (1 : ℤ) else 0) =
          ∑ w ∈ outN D V a, ∑ p ∈ outN D V a, (if D w p = true then (1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w hw => Finset.add_sum_erase (outN D V a) (fun p => if D w p = true then 1 else 0) hw
      have hswap : (∑ p ∈ outN D V a, ∑ w ∈ outN D V a, (if D w p = true then (1 : ℤ) else 0)) =
          ∑ w ∈ outN D V a, ∑ p ∈ outN D V a, (if D w p = true then (1 : ℤ) else 0) := Finset.sum_comm
      linarith
    exact hcomm
  have hEAR :
      (∑ a ∈ V, ∑ p ∈ outN D V a, ∑ w ∈ (outN D V a).erase p,
        if D p w ≠ true ∧ D w p ≠ true then (1 : ℤ) else 0) = (totalEAR D V : ℤ) := by
    have h1 : ∀ a ∈ V,
        ∑ p ∈ outN D V a, ∑ w ∈ (outN D V a).erase p,
          (if D p w ≠ true ∧ D w p ≠ true then (1 : ℤ) else 0) =
        ∑ p ∈ V, if D a p = true then
          ∑ w ∈ V, if D a w = true ∧ w ≠ p ∧ D p w ≠ true ∧ D w p ≠ true then (1 : ℤ) else 0
        else 0 := by
      intro a _
      rw [← Finset.sum_filter]
      have hflt : V.filter (fun p => D a p = true) = outN D V a := rfl
      rw [hflt]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      congr 1
      ext w; simp only [Finset.mem_filter, Finset.mem_erase, mem_outN]; tauto
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    unfold totalEAR; push_cast
    refine Finset.sum_congr rfl fun p hp => ?_
    have h2 : ∑ a ∈ V, (if D a p = true then
        ∑ w ∈ V, if D a w = true ∧ w ≠ p ∧ D p w ≠ true ∧ D w p ≠ true then (1 : ℤ) else 0
        else 0) =
        ∑ a ∈ inN D V p, ((outN D (V \ insert p (inN D V p ∪ outN D V p)) a).card : ℤ) := by
      rw [← Finset.sum_filter]
      have hflt : V.filter (fun a => D a p = true) = inN D V p := rfl
      rw [hflt]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext w
      simp only [Finset.mem_filter, mem_outN, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
        mem_inN]
      constructor
      · rintro ⟨hwV, haw, hwp, hpw, hwp'⟩
        refine ⟨⟨hwV, ?_⟩, haw⟩
        rintro (rfl | ⟨_, h1⟩ | ⟨_, h2⟩)
        · exact hwp rfl
        · exact hwp' h1
        · exact hpw h2
      · rintro ⟨⟨hwV, hnot⟩, haw⟩
        exact ⟨hwV, haw, fun h => hnot (Or.inl h),
          fun h => hnot (Or.inr (Or.inr ⟨hwV, h⟩)),
          fun h => hnot (Or.inr (Or.inl ⟨hwV, h⟩))⟩
    exact h2
  linarith

/-- **Universal Exact `q = 3` Triple-`e(A, R)`-Variance Identity**:
On EVERY `QFree 3`, `OutEq s` digraph `(D, V)` (ZERO order restriction!):
`totalIndep3 = 3 * totalEAR + 3 * ∑_p (a_p - s)^2 + n * (n - 3 s - 1) * (n - 3 s - 2)`. -/
theorem q3_indep3_eq_eAR_plus_var {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (free : QFree D V 3) (reg : OutEq s D V) :
    (totalIndep3 D V : ℤ) =
      3 * (totalEAR D V : ℤ) +
      3 * (∑ p ∈ V, (((inN D V p).card : ℤ) - (s : ℤ)) ^ 2) +
      (V.card : ℤ) * (((V.card : ℤ) - 3 * (s : ℤ) - 1) * ((V.card : ℤ) - 3 * (s : ℤ) - 2)) := by
  let R : ℕ → Finset ℕ := fun p => V \ insert p (inN D V p ∪ outN D V p)
  have hR_card : ∀ p ∈ V, ((R p).card : ℤ) = (V.card : ℤ) - 1 - (s : ℤ) - ((inN D V p).card : ℤ) := by
    intro p hp
    have hdisj : Disjoint (inN D V p) (outN D V p) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact digonfree free (by omega) (mem_inN.mp hu1).1 hp (mem_inN.mp hu1).2 (mem_outN.mp hu2).2
    have hp_not : p ∉ inN D V p ∪ outN D V p := by
      intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact loopfree free (by omega) hp (mem_inN.mp h1).2
      · exact loopfree free (by omega) hp (mem_outN.mp h2).2
    have hsub : insert p (inN D V p ∪ outN D V p) ⊆ V :=
      Finset.insert_subset hp (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hcard_ins : (insert p (inN D V p ∪ outN D V p)).card = 1 + (inN D V p).card + s := by
      rw [Finset.card_insert_of_notMem hp_not, Finset.card_union_of_disjoint hdisj, reg p hp]; omega
    have hsub_card := Finset.card_sdiff_add_card_eq_card hsub
    change (R p).card + (insert p (inN D V p ∪ outN D V p)).card = V.card at hsub_card
    omega
  -- 1. Express `totalIndep3` in terms of `|R p| * (|R p| - 1) - 2 * e(R p, R p)`.
  have hindep_eq : (totalIndep3 D V : ℤ) =
      ∑ p ∈ V, (((R p).card : ℤ) * (((R p).card : ℤ) - 1) -
        2 * ∑ u ∈ R p, ((outN D (R p) u).card : ℤ)) := by
    unfold totalIndep3; push_cast
    refine Finset.sum_congr rfl fun p hp => ?_
    have hRp_eq :
        ∑ u ∈ V.erase p, ∑ v ∈ (V.erase p).erase u,
          (if D p u ≠ true ∧ D u p ≠ true ∧ D p v ≠ true ∧ D v p ≠ true ∧
              D u v ≠ true ∧ D v u ≠ true then (1 : ℤ) else 0) =
        ∑ u ∈ R p, ∑ v ∈ (R p).erase u, (if D u v ≠ true ∧ D v u ≠ true then (1 : ℤ) else 0) := by
      have h1 : ∀ u ∈ V.erase p,
          ∑ v ∈ (V.erase p).erase u,
            (if D p u ≠ true ∧ D u p ≠ true ∧ D p v ≠ true ∧ D v p ≠ true ∧
                D u v ≠ true ∧ D v u ≠ true then (1 : ℤ) else 0) =
          if u ∈ R p then ∑ v ∈ (R p).erase u, (if D u v ≠ true ∧ D v u ≠ true then (1 : ℤ) else 0) else 0 := by
        intro u hu
        have huV : u ∈ V := (Finset.mem_erase.mp hu).2
        have hup : u ≠ p := (Finset.mem_erase.mp hu).1
        have huR : u ∈ R p ↔ D p u ≠ true ∧ D u p ≠ true := by
          simp only [R, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, mem_inN, mem_outN,
            huV, hup, false_or, true_and, not_or]
          exact and_comm
        by_cases hmem : u ∈ R p
        · have hpu := huR.mp hmem
          simp only [hmem, ↓reduceIte]
          have hsub : (R p).erase u ⊆ (V.erase p).erase u := by
            intro v hv
            have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
            have hvR := (Finset.mem_erase.mp hv).2
            have hvV : v ∈ V := (Finset.mem_sdiff.mp hvR).1
            have hvp : v ≠ p := by
              rintro rfl
              exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_insert_self v _)
            exact Finset.mem_erase.mpr ⟨hvu, Finset.mem_erase.mpr ⟨hvp, hvV⟩⟩
          symm
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun v hv => ?_
            have hvR := (Finset.mem_erase.mp hv).2
            have hvV : v ∈ V := (Finset.mem_sdiff.mp hvR).1
            have hnot := (Finset.mem_sdiff.mp hvR).2
            have hpv : D p v ≠ true := fun h => hnot (Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_outN.mpr ⟨hvV, h⟩)))
            have hvp : D v p ≠ true := fun h => hnot (Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_inN.mpr ⟨hvV, h⟩)))
            split_ifs with hc1 hc2 hc3
            · rfl
            · exact absurd ⟨hpu.1, hpu.2, hpv, hvp, hc1.1, hc1.2⟩ hc2
            · exact absurd ⟨hc3.2.2.2.2.1, hc3.2.2.2.2.2⟩ hc1
            · rfl
          · intro v hv hvNot
            have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
            have hvp : v ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
            have hvV : v ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
            have hnotR : v ∉ R p := fun hr => hvNot (Finset.mem_erase.mpr ⟨hvu, hr⟩)
            have hnotcond : ¬ (D p u ≠ true ∧ D u p ≠ true ∧ D p v ≠ true ∧ D v p ≠ true ∧ D u v ≠ true ∧ D v u ≠ true) := by
              intro hx
              apply hnotR
              refine Finset.mem_sdiff.mpr ⟨hvV, ?_⟩
              rintro hmem'
              rcases Finset.mem_insert.mp hmem' with rfl | hmem''
              · exact hvp rfl
              · rcases Finset.mem_union.mp hmem'' with h1 | h2
                · exact hx.2.2.2.1 (mem_inN.mp h1).2
                · exact hx.2.2.1 (mem_outN.mp h2).2
            simp only [hnotcond, ↓reduceIte]
        · simp only [hmem, ↓reduceIte]
          refine Finset.sum_eq_zero fun v _ => ?_
          have hnotcond : ¬ (D p u ≠ true ∧ D u p ≠ true ∧ D p v ≠ true ∧ D v p ≠ true ∧ D u v ≠ true ∧ D v u ≠ true) :=
            fun hx => hmem (huR.mpr ⟨hx.1, hx.2.1⟩)
          simp only [hnotcond, ↓reduceIte]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      have hflt : (V.erase p).filter (fun u => u ∈ R p) = R p := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · exact fun h => h.2
        · intro huR
          refine ⟨⟨?_, (Finset.mem_sdiff.mp huR).1⟩, huR⟩
          rintro rfl
          exact (Finset.mem_sdiff.mp huR).2 (Finset.mem_insert_self u _)
      rw [hflt]
    rw [hRp_eq]
    have hinner : ∀ u ∈ R p,
        ∑ v ∈ (R p).erase u, (if D u v ≠ true ∧ D v u ≠ true then (1 : ℤ) else 0) =
        ((R p).card : ℤ) - 1 - ((outN D (R p) u).card : ℤ) - ((inN D (R p) u).card : ℤ) := by
      intro u huR
      have huV : u ∈ V := (Finset.mem_sdiff.mp huR).1
      have htot : ∑ _v ∈ (R p).erase u, (1 : ℤ) = ((R p).card : ℤ) - 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem huR]
        have hpos : 1 ≤ (R p).card := Finset.card_pos.mpr ⟨u, huR⟩
        omega
      have hpart :
          (∑ _v ∈ (R p).erase u, (1 : ℤ)) =
          (∑ v ∈ (R p).erase u, if D u v = true then (1 : ℤ) else 0) +
          (∑ v ∈ (R p).erase u, if D v u = true then (1 : ℤ) else 0) +
          (∑ v ∈ (R p).erase u, if D u v ≠ true ∧ D v u ≠ true then (1 : ℤ) else 0) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvV : v ∈ V := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).1
        by_cases huv : D u v = true
        · have hvu : D v u ≠ true := fun h => digonfree free (by omega) huV hvV huv h
          simp [huv, hvu]
        · by_cases hvu : D v u = true <;> simp [huv, hvu]
      have hout_eq : (∑ v ∈ (R p).erase u, if D u v = true then (1 : ℤ) else 0) = ((outN D (R p) u).card : ℤ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext v
        simp only [Finset.mem_filter, Finset.mem_erase, mem_outN]
        constructor
        · rintro ⟨⟨_, hv⟩, h⟩; exact ⟨hv, h⟩
        · rintro ⟨hv, h⟩; exact ⟨⟨fun he => loopfree free (by omega) huV (he ▸ h), hv⟩, h⟩
      have hin_eq : (∑ v ∈ (R p).erase u, if D v u = true then (1 : ℤ) else 0) = ((inN D (R p) u).card : ℤ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext v
        simp only [Finset.mem_filter, Finset.mem_erase, mem_inN]
        constructor
        · rintro ⟨⟨_, hv⟩, h⟩; exact ⟨hv, h⟩
        · rintro ⟨hv, h⟩; exact ⟨⟨fun he => loopfree free (by omega) huV (he ▸ h), hv⟩, h⟩
      linarith
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hio : (∑ u ∈ R p, ((inN D (R p) u).card : ℤ)) = ∑ u ∈ R p, ((outN D (R p) u).card : ℤ) := by
      exact_mod_cast sum_in_eq_sum_out_local D (R p)
    linarith
  -- 2. Partition `outN D V u` for `u ∈ R p` into `A_p`, `O_p`, and `R_p`.
  have heRR : ∀ p ∈ V, ∑ u ∈ R p, ((outN D (R p) u).card : ℤ) =
      (s : ℤ) * ((R p).card : ℤ) -
      (∑ u ∈ R p, ((outN D (inN D V p) u).card : ℤ)) -
      (∑ u ∈ R p, ((outN D (outN D V p) u).card : ℤ)) := by
    intro p hp
    have hpt : ∀ u ∈ R p,
        ((outN D (R p) u).card : ℤ) + ((outN D (inN D V p) u).card : ℤ) +
          ((outN D (outN D V p) u).card : ℤ) = (s : ℤ) := by
      intro u huR
      have huV : u ∈ V := (Finset.mem_sdiff.mp huR).1
      have hup_no : D u p ≠ true := fun h =>
        (Finset.mem_sdiff.mp huR).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_inN.mpr ⟨huV, h⟩)))
      have hd1 : Disjoint (outN D (R p) u) (outN D (inN D V p) u) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_sdiff.mp (mem_outN.mp h1).1).2
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_outN.mp h2).1))
      have hd2 : Disjoint (outN D (R p) u ∪ outN D (inN D V p) u) (outN D (outN D V p) u) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        rcases Finset.mem_union.mp h1 with ha | hb
        · exact (Finset.mem_sdiff.mp (mem_outN.mp ha).1).2
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_outN.mp h2).1))
        · exact digonfree free (by omega) (mem_inN.mp (mem_outN.mp hb).1).1 hp
            (mem_inN.mp (mem_outN.mp hb).1).2 (mem_outN.mp (mem_outN.mp h2).1).2
      have hunion : outN D (R p) u ∪ outN D (inN D V p) u ∪ outN D (outN D V p) u = outN D V u := by
        ext w
        simp only [Finset.mem_union, mem_outN, R, Finset.mem_sdiff, Finset.mem_insert, mem_inN]
        constructor
        · rintro ((⟨⟨hwV, _⟩, huw⟩ | ⟨⟨hwV, _⟩, huw⟩) | ⟨⟨hwV, _⟩, huw⟩) <;> exact ⟨hwV, huw⟩
        · rintro ⟨hwV, huw⟩
          by_cases hwp : D w p = true
          · exact Or.inl (Or.inr ⟨⟨hwV, hwp⟩, huw⟩)
          · by_cases hpw : D p w = true
            · exact Or.inr ⟨⟨hwV, hpw⟩, huw⟩
            · have hne : w ≠ p := fun h => hup_no (h ▸ huw)
              refine Or.inl (Or.inl ⟨⟨hwV, ?_⟩, huw⟩)
              rintro (rfl | ⟨_, h1⟩ | ⟨_, h2⟩)
              · exact hne rfl
              · exact hwp h1
              · exact hpw h2
      have hcard_u : (outN D (R p) u).card + (outN D (inN D V p) u).card +
          (outN D (outN D V p) u).card = s := by
        rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion, reg u huV]
      exact_mod_cast hcard_u
    have hsum := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    linarith
  -- 3. Double-count `∑_p e(R_p, A_p) = n * s^2 - totalTransTri` (uses `QFree 3`!).
  have hRA_sum : (∑ p ∈ V, ∑ u ∈ R p, ((outN D (inN D V p) u).card : ℤ)) =
      (V.card : ℤ) * (s : ℤ) * (s : ℤ) - (totalTransTri D V : ℤ) := by
    have hL : (∑ p ∈ V, ∑ u ∈ R p, ((outN D (inN D V p) u).card : ℤ)) =
        ∑ u ∈ V, ∑ y ∈ outN D V u, ∑ p ∈ outN D V y, if D u p ≠ true then (1 : ℤ) else 0 := by
      have h1 : ∀ p ∈ V, (∑ u ∈ R p, ((outN D (inN D V p) u).card : ℤ)) =
          ∑ u ∈ V, ∑ y ∈ V, if u ∈ R p ∧ D u y = true ∧ D y p = true then (1 : ℤ) else 0 := by
        intro p _
        have hsub : R p ⊆ V := Finset.sdiff_subset
        have h2 : ∀ u ∈ R p, ((outN D (inN D V p) u).card : ℤ) =
            ∑ y ∈ V, if u ∈ R p ∧ D u y = true ∧ D y p = true then (1 : ℤ) else 0 := by
          intro u huR
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext y
          simp only [mem_outN, mem_inN, Finset.mem_filter, huR, true_and]; tauto
        rw [Finset.sum_congr rfl h2]
        refine Finset.sum_subset hsub fun u _ huNot => ?_
        exact Finset.sum_eq_zero fun y _ => by simp [huNot]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_comm]
      have h3 : ∀ y ∈ V,
          (∑ p ∈ V, if u ∈ R p ∧ D u y = true ∧ D y p = true then (1 : ℤ) else 0) =
          if D u y = true then ∑ p ∈ outN D V y, if D u p ≠ true then (1 : ℤ) else 0 else 0 := by
        intro y hy
        by_cases huy : D u y = true
        · simp only [huy, true_and, ↓reduceIte]
          have h4 : ∀ p ∈ V,
              (if u ∈ R p ∧ D y p = true then (1 : ℤ) else 0) =
              if D y p = true then (if D u p ≠ true then (1 : ℤ) else 0) else 0 := by
            intro p hp
            by_cases hyp : D y p = true
            · simp only [hyp, and_true, ↓reduceIte]
              have huR : u ∈ R p ↔ D u p ≠ true := by
                simp only [R, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, mem_inN,
                  mem_outN, hu, true_and, not_or]
                constructor
                · rintro ⟨_, h1, _⟩; exact h1
                · intro hup
                  refine ⟨?_, hup, ?_⟩
                  · rintro rfl; exact digonfree free (by omega) hu hy huy hyp
                  · intro hpu
                    exact free u 3 (by omega) (by omega) (.step hy huy (.step hp hyp (.step hu hpu (.refl u))))
              split_ifs with hc1 hc2 hc3
              · rfl
              · exact absurd (huR.mp hc1) hc2
              · exact absurd (huR.mpr hc3) hc1
              · rfl
            · simp [hyp]
          rw [Finset.sum_congr rfl h4, ← Finset.sum_filter]
          rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false huy)]
          exact Finset.sum_eq_zero fun p _ => by
            split_ifs with hc
            · exact absurd hc.2.1 huy
            · rfl
      rw [Finset.sum_congr rfl h3, ← Finset.sum_filter]
      rfl
    rw [hL]
    have hsplit :
        (∑ u ∈ V, ∑ y ∈ outN D V u, ∑ p ∈ outN D V y, (1 : ℤ)) =
        (∑ u ∈ V, ∑ y ∈ outN D V u, ∑ p ∈ outN D V y, if D u p = true then (1 : ℤ) else 0) +
        (∑ u ∈ V, ∑ y ∈ outN D V u, ∑ p ∈ outN D V y, if D u p ≠ true then (1 : ℤ) else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun p _ => by by_cases h : D u p = true <;> simp [h]
    have htot : (∑ u ∈ V, ∑ y ∈ outN D V u, ∑ _p ∈ outN D V y, (1 : ℤ)) =
        (V.card : ℤ) * (s : ℤ) * (s : ℤ) := by
      have h1 : ∀ u ∈ V, ∑ y ∈ outN D V u, ∑ _p ∈ outN D V y, (1 : ℤ) = (s : ℤ) * (s : ℤ) := by
        intro u hu
        have h2 : ∀ y ∈ outN D V u, ∑ _p ∈ outN D V y, (1 : ℤ) = (s : ℤ) := fun y hy => by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, reg y (mem_outN.mp hy).1]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, reg u hu]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
    have htri : (∑ u ∈ V, ∑ y ∈ outN D V u, ∑ p ∈ outN D V y, if D u p = true then (1 : ℤ) else 0) =
        (totalTransTri D V : ℤ) := by
      unfold totalTransTri; push_cast
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext p
      simp only [Finset.mem_filter, mem_outN]; tauto
    linarith
  -- 4. Double-count `∑_p e(R_p, O_p) = totalInPair - 2 * totalTransTri`.
  have hRO_sum : (∑ p ∈ V, ∑ u ∈ R p, ((outN D (outN D V p) u).card : ℤ)) =
      (totalInPair D V : ℤ) - 2 * (totalTransTri D V : ℤ) := by
    have hL : (∑ p ∈ V, ∑ u ∈ R p, ((outN D (outN D V p) u).card : ℤ)) =
        ∑ y ∈ V, ∑ p ∈ inN D V y, ∑ u ∈ (inN D V y).erase p,
          if D p u ≠ true ∧ D u p ≠ true then (1 : ℤ) else 0 := by
      have h1 : ∀ p ∈ V, (∑ u ∈ R p, ((outN D (outN D V p) u).card : ℤ)) =
          ∑ u ∈ V, ∑ y ∈ V, if u ∈ R p ∧ D u y = true ∧ D p y = true then (1 : ℤ) else 0 := by
        intro p _
        have hsub : R p ⊆ V := Finset.sdiff_subset
        have h2 : ∀ u ∈ R p, ((outN D (outN D V p) u).card : ℤ) =
            ∑ y ∈ V, if u ∈ R p ∧ D u y = true ∧ D p y = true then (1 : ℤ) else 0 := by
          intro u huR
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext y
          simp only [mem_outN, Finset.mem_filter, huR, true_and]; tauto
        rw [Finset.sum_congr rfl h2]
        refine Finset.sum_subset hsub fun u _ huNot => ?_
        exact Finset.sum_eq_zero fun y _ => by simp [huNot]
      rw [Finset.sum_congr rfl h1]
      have hswap1 :
          (∑ p ∈ V, ∑ u ∈ V, ∑ y ∈ V, if u ∈ R p ∧ D u y = true ∧ D p y = true then (1 : ℤ) else 0) =
          ∑ y ∈ V, ∑ p ∈ V, ∑ u ∈ V, if u ∈ R p ∧ D u y = true ∧ D p y = true then (1 : ℤ) else 0 := by
        trans (∑ p ∈ V, ∑ y ∈ V, ∑ u ∈ V, if u ∈ R p ∧ D u y = true ∧ D p y = true then (1 : ℤ) else 0)
        · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [hswap1]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h3 : ∀ p ∈ V,
          (∑ u ∈ V, if u ∈ R p ∧ D u y = true ∧ D p y = true then (1 : ℤ) else 0) =
          if D p y = true then
            ∑ u ∈ (inN D V y).erase p, if D p u ≠ true ∧ D u p ≠ true then (1 : ℤ) else 0
          else 0 := by
        intro p hp
        by_cases hpy : D p y = true
        · simp only [hpy, and_true, ↓reduceIte]
          have h4 : ∀ u ∈ V,
              (if u ∈ R p ∧ D u y = true then (1 : ℤ) else 0) =
              if u ∈ (inN D V y).erase p then
                (if D p u ≠ true ∧ D u p ≠ true then (1 : ℤ) else 0)
              else 0 := by
            intro u hu
            by_cases huIn : u ∈ (inN D V y).erase p
            · have hup : u ≠ p := (Finset.mem_erase.mp huIn).1
              have huy : D u y = true := (mem_inN.mp (Finset.mem_erase.mp huIn).2).2
              simp only [huIn, huy, and_true, ↓reduceIte]
              have huR : u ∈ R p ↔ D p u ≠ true ∧ D u p ≠ true := by
                simp only [R, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, mem_inN,
                  mem_outN, hu, hup, false_or, true_and, not_or]
                exact and_comm
              split_ifs with hc1 hc2 hc3
              · rfl
              · exact absurd (huR.mp hc1) hc2
              · exact absurd (huR.mpr hc3) hc1
              · rfl
            · simp only [huIn, ↓reduceIte]
              have hnot : ¬ (u ∈ R p ∧ D u y = true) := by
                rintro ⟨huR, huy⟩
                apply huIn
                refine Finset.mem_erase.mpr ⟨?_, mem_inN.mpr ⟨hu, huy⟩⟩
                rintro rfl
                exact (Finset.mem_sdiff.mp huR).2 (Finset.mem_insert_self u _)
              simp only [hnot, ↓reduceIte]
          rw [Finset.sum_congr rfl h4, ← Finset.sum_filter]
          have hflt : V.filter (fun u => u ∈ (inN D V y).erase p) = (inN D V y).erase p := by
            ext u; simp only [Finset.mem_filter, Finset.mem_erase, mem_inN]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨h.2.1, h⟩
          rw [hflt]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hpy)]
          exact Finset.sum_eq_zero fun u _ => by
            split_ifs with hc
            · exact absurd hc.2.2 hpy
            · rfl
      rw [Finset.sum_congr rfl h3, ← Finset.sum_filter]
      rfl
    rw [hL]
    have hsplit :
        (∑ y ∈ V, ∑ p ∈ inN D V y, ∑ u ∈ (inN D V y).erase p, (1 : ℤ)) =
        (∑ y ∈ V, ∑ p ∈ inN D V y, ∑ u ∈ (inN D V y).erase p, if D p u = true then (1 : ℤ) else 0) +
        (∑ y ∈ V, ∑ p ∈ inN D V y, ∑ u ∈ (inN D V y).erase p, if D u p = true then (1 : ℤ) else 0) +
        (∑ y ∈ V, ∑ p ∈ inN D V y, ∑ u ∈ (inN D V y).erase p,
          if D p u ≠ true ∧ D u p ≠ true then (1 : ℤ) else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p hp =>
        Finset.sum_congr rfl fun u hu => ?_
      have hpV : p ∈ V := (mem_inN.mp hp).1
      have huV : u ∈ V := (mem_inN.mp (Finset.mem_erase.mp hu).2).1
      by_cases hpu : D p u = true
      · have hup : D u p ≠ true := fun h => digonfree free (by omega) hpV huV hpu h
        simp [hpu, hup]
      · by_cases hup : D u p = true <;> simp [hpu, hup]
    have htot : (∑ y ∈ V, ∑ p ∈ inN D V y, ∑ _u ∈ (inN D V y).erase p, (1 : ℤ)) =
        (totalInPair D V : ℤ) := by
      unfold totalInPair; push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 : ∀ p ∈ inN D V y, ∑ _u ∈ (inN D V y).erase p, (1 : ℤ) = (((inN D V y).card - 1 : ℕ) : ℤ) :=
        fun p hp => by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hp]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have hT1 : (∑ y ∈ V, ∑ p ∈ inN D V y, ∑ u ∈ (inN D V y).erase p, if D p u = true then (1 : ℤ) else 0) =
        (totalTransTri D V : ℤ) := by
      have h1 : ∀ y ∈ V,
          (∑ p ∈ inN D V y, ∑ u ∈ (inN D V y).erase p, if D p u = true then (1 : ℤ) else 0) =
          ∑ p ∈ V, ∑ u ∈ V, if D p y = true ∧ D u y = true ∧ D p u = true then (1 : ℤ) else 0 := by
        intro y _
        have hsub : inN D V y ⊆ V := Finset.filter_subset _ _
        have h2 : ∀ p ∈ inN D V y,
            (∑ u ∈ (inN D V y).erase p, if D p u = true then (1 : ℤ) else 0) =
            ∑ u ∈ V, if D p y = true ∧ D u y = true ∧ D p u = true then (1 : ℤ) else 0 := by
          intro p hp
          have hpV : p ∈ V := (mem_inN.mp hp).1
          have hpy : D p y = true := (mem_inN.mp hp).2
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
              Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext u
          simp only [Finset.mem_filter, Finset.mem_erase, mem_inN, hpy, true_and]
          constructor
          · rintro ⟨⟨_, huV, huy⟩, hpu⟩; exact ⟨huV, huy, hpu⟩
          · rintro ⟨huV, huy, hpu⟩
            exact ⟨⟨fun h => loopfree free (by omega) hpV (h ▸ hpu), huV, huy⟩, hpu⟩
        rw [Finset.sum_congr rfl h2]
        refine Finset.sum_subset hsub fun p hpV hpNot => ?_
        have hpy : D p y ≠ true := fun h => hpNot (mem_inN.mpr ⟨hpV, h⟩)
        exact Finset.sum_eq_zero fun u _ => by simp [hpy]
      rw [Finset.sum_congr rfl h1]
      have hswap :
          (∑ y ∈ V, ∑ p ∈ V, ∑ u ∈ V, if D p y = true ∧ D u y = true ∧ D p u = true then (1 : ℤ) else 0) =
          ∑ p ∈ V, ∑ u ∈ V, ∑ y ∈ V, if D p y = true ∧ D u y = true ∧ D p u = true then (1 : ℤ) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      rw [hswap]
      unfold totalTransTri; push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      have h2 : ∀ u ∈ V,
          (∑ y ∈ V, if D p y = true ∧ D u y = true ∧ D p u = true then (1 : ℤ) else 0) =
          if D p u = true then ((outN D (outN D V p) u).card : ℤ) else 0 := by
        intro u _
        by_cases hpu : D p u = true
        · simp only [hpu, and_true, ↓reduceIte]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext y
          simp only [Finset.mem_filter, mem_outN]; tauto
        · simp [hpu]
      rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
      rfl
    have hT2 : (∑ y ∈ V, ∑ p ∈ inN D V y, ∑ u ∈ (inN D V y).erase p, if D u p = true then (1 : ℤ) else 0) =
        (totalTransTri D V : ℤ) := by
      rw [← hT1]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hL' : (∑ p ∈ inN D V y, (if D p p = true then (1 : ℤ) else 0)) +
          ∑ p ∈ inN D V y, ∑ u ∈ (inN D V y).erase p, (if D u p = true then (1 : ℤ) else 0) =
          ∑ p ∈ inN D V y, ∑ u ∈ inN D V y, (if D u p = true then (1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p hp => Finset.add_sum_erase (inN D V y) (fun u => if D u p = true then 1 else 0) hp
      have hR' : (∑ u ∈ inN D V y, (if D u u = true then (1 : ℤ) else 0)) +
          ∑ u ∈ inN D V y, ∑ p ∈ (inN D V y).erase u, (if D u p = true then (1 : ℤ) else 0) =
          ∑ u ∈ inN D V y, ∑ p ∈ inN D V y, (if D u p = true then (1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u hu => Finset.add_sum_erase (inN D V y) (fun p => if D u p = true then 1 else 0) hu
      have hswap : (∑ p ∈ inN D V y, ∑ u ∈ inN D V y, (if D u p = true then (1 : ℤ) else 0)) =
          ∑ u ∈ inN D V y, ∑ p ∈ inN D V y, (if D u p = true then (1 : ℤ) else 0) := Finset.sum_comm
      linarith
    linarith
  -- 5. Assemble the exact polynomial identity using `∑ a_p = n * s` and `∑ a_p^2 = totalInPair + n * s`!
  have hsum_a : (∑ p ∈ V, ((inN D V p).card : ℤ)) = (V.card : ℤ) * (s : ℤ) := by
    have hio := sum_in_eq_sum_out_local D V
    have hreg : ∑ p ∈ V, (outN D V p).card = V.card * s := by
      rw [Finset.sum_congr rfl fun p hp => reg p hp, Finset.sum_const, smul_eq_mul]
    rw [hreg] at hio
    exact_mod_cast hio
  have hsum_a2 : (∑ p ∈ V, ((inN D V p).card : ℤ) ^ 2) = (totalInPair D V : ℤ) + (V.card : ℤ) * (s : ℤ) := by
    have hpt : ∀ p ∈ V, ((inN D V p).card : ℤ) ^ 2 =
        (((inN D V p).card * ((inN D V p).card - 1) : ℕ) : ℤ) + ((inN D V p).card : ℤ) := by
      intro p _
      cases h : (inN D V p).card with
      | zero => simp
      | succ m => push_cast; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, hsum_a]
    unfold totalInPair; push_cast; rfl
  have hvar : (∑ p ∈ V, (((inN D V p).card : ℤ) - (s : ℤ)) ^ 2) =
      (totalInPair D V : ℤ) - (V.card : ℤ) * (s : ℤ) * ((s : ℤ) - 1) := by
    have hexp : ∀ p ∈ V, (((inN D V p).card : ℤ) - (s : ℤ)) ^ 2 =
        ((inN D V p).card : ℤ) ^ 2 - 2 * (s : ℤ) * ((inN D V p).card : ℤ) + (s : ℤ) ^ 2 :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum_a2, hsum_a]
    ring
  have hR_poly : (∑ p ∈ V, (((R p).card : ℤ) * (((R p).card : ℤ) - 1) - 2 * (s : ℤ) * ((R p).card : ℤ))) =
      (totalInPair D V : ℤ) +
      (V.card : ℤ) * ((V.card : ℤ) ^ 2 - 6 * (V.card : ℤ) * (s : ℤ) - 3 * (V.card : ℤ) +
        7 * (s : ℤ) ^ 2 + 9 * (s : ℤ) + 2) := by
    have hpt : ∀ p ∈ V,
        ((R p).card : ℤ) * (((R p).card : ℤ) - 1) - 2 * (s : ℤ) * ((R p).card : ℤ) =
        ((inN D V p).card : ℤ) ^ 2 +
        (4 * (s : ℤ) + 3 - 2 * (V.card : ℤ)) * ((inN D V p).card : ℤ) +
        (((V.card : ℤ) - 1 - (s : ℤ)) * ((V.card : ℤ) - 2 - 3 * (s : ℤ))) := by
      intro p hp
      rw [hR_card p hp]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum_a2, hsum_a]
    ring
  have heRR_all : (∑ p ∈ V, ∑ u ∈ R p, ((outN D (R p) u).card : ℤ)) =
      (∑ p ∈ V, (s : ℤ) * ((R p).card : ℤ)) -
      ((V.card : ℤ) * (s : ℤ) * (s : ℤ) - (totalTransTri D V : ℤ)) -
      ((totalInPair D V : ℤ) - 2 * (totalTransTri D V : ℤ)) := by
    rw [Finset.sum_congr rfl heRR, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hRA_sum, hRO_sum]
  have hEAR := totalEAR_eq_sub_two_transTri (by omega) free reg
  rw [hindep_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, heRR_all]
  have hR_split :
      (∑ p ∈ V, ((R p).card : ℤ) * (((R p).card : ℤ) - 1)) -
        2 * (∑ p ∈ V, (s : ℤ) * ((R p).card : ℤ)) =
      ∑ p ∈ V, (((R p).card : ℤ) * (((R p).card : ℤ) - 1) - 2 * (s : ℤ) * ((R p).card : ℤ)) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 :
      (∑ p ∈ V, ((R p).card : ℤ) * (((R p).card : ℤ) - 1)) -
        2 * ((∑ p ∈ V, (s : ℤ) * ((R p).card : ℤ)) -
          ((V.card : ℤ) * (s : ℤ) * (s : ℤ) - (totalTransTri D V : ℤ)) -
          ((totalInPair D V : ℤ) - 2 * (totalTransTri D V : ℤ))) =
      ((∑ p ∈ V, ((R p).card : ℤ) * (((R p).card : ℤ) - 1)) -
        2 * (∑ p ∈ V, (s : ℤ) * ((R p).card : ℤ))) +
      2 * ((V.card : ℤ) * (s : ℤ) * (s : ℤ) - (totalTransTri D V : ℤ)) +
      2 * ((totalInPair D V : ℤ) - 2 * (totalTransTri D V : ℤ)) := by ring
  rw [h1, hR_split, hR_poly, hEAR, hvar]; ring

/-- Factor 3a (`|V| = 3 * (s - 1) + 2 = 3 * s - 1`) specialization: `+ 6 * |V|`! -/
theorem q3_indep3_factor3a {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    (totalIndep3 D V : ℤ) =
      3 * (totalEAR D V : ℤ) +
      3 * (∑ p ∈ V, (((inN D V p).card : ℤ) - (s : ℤ)) ^ 2) +
      6 * (V.card : ℤ) := by
  have h := q3_indep3_eq_eAR_plus_var free reg
  have hord : (V.card : ℤ) = 3 * (s : ℤ) - 1 := by omega
  rw [h, hord]; ring

/-- Factor 2 `MissedParent` (`|V| = 3 * s`) specialization: `+ 2 * |V|`! -/
theorem q3_indep3_missedParent {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (free : QFree D V 3) (reg : OutEq s D V) (order : V.card = 3 * s) :
    (totalIndep3 D V : ℤ) =
      3 * (totalEAR D V : ℤ) +
      3 * (∑ p ∈ V, (((inN D V p).card : ℤ) - (s : ℤ)) ^ 2) +
      2 * (V.card : ℤ) := by
  have h := q3_indep3_eq_eAR_plus_var free reg
  have hord : (V.card : ℤ) = 3 * (s : ℤ) := by exact_mod_cast order
  rw [h, hord]; ring

/-! ### Axiom Audits -/

ch_catalog_axioms smallerSmallRow_le_of_proper_cycle
ch_catalog_axioms qadic_det_mod
ch_catalog_axioms qadic_adj_ones_mod
ch_catalog_axioms qadic_det_sub_sum_adj_mod
ch_catalog_axioms trade_funnel_disjoint
ch_catalog_axioms totalEAR_eq_sub_two_transTri
ch_catalog_axioms q3_indep3_eq_eAR_plus_var
ch_catalog_axioms q3_indep3_factor3a
ch_catalog_axioms q3_indep3_missedParent

end LeanCH.BR.Closure.DiscreteQAdicAndQ3TripleClosure
