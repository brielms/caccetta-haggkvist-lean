import checkpoints.shen_extension.Factor3aCorePack
import checkpoints.shen_extension.CatalogRuleRegistration

/-!
# Exact Finite-`n` Rational 4-Vertex Flag Algebra SOS Bounds (`Flag4RationalSOSClosure.lean`, Module #39)

Zero-`sorry`, zero-`native_decide`, `autoImplicit = false` Lean 4.35.0 formalization of all 6
certified rational 4-vertex Flag Algebra SOS inequalities on tight-regular Factor 3a hosts
(`V.card = q * (s - 1) + 2`, `OutEq s D V`, `QFree D V q`, valid for ALL `2 ≤ s`):

1. **`flag4_q3_t2_bound` (`q = 3`):**
   `(39 / 100 - (363489 / 40000) / (n - 3)) * n * (n - 1) * (n - 2) ≤ 9 * totalTransTri D V`.
2. **`flag4_q3_eAR_bound` (`q = 3`, Direct All-`s` Kill Threshold):**
   `9 * totalEAR D V ≤ (107 / 500 + (211673 / 12500) / (n - 3)) * n * (n - 1) * (n - 2)`.
3. **`flag4_q3_inPair_bound` (`q = 3` In-Degree Second Moment / Variance):**
   `9 * totalInPair D V ≤ (63 / 50 + (1136107 / 30000) / (n - 3)) * n * (n - 1) * (n - 2)`.
4. **`flag4_q4_t2_bound` (`q = 4`):**
   `(59 / 200 - (1365961 / 40000) / (n - 3)) * n * (n - 1) * (n - 2) ≤ 16 * totalTransTri D V`.
5. **`flag4_q4_inPair_bound` (`q = 4` In-Degree Second Moment / Variance):**
   `16 * totalInPair D V ≤ (79 / 50 + (27923801 / 250000) / (n - 3)) * n * (n - 1) * (n - 2)`.
6. **`flag4_q4_e3_hompe_bound` & `flag4_q4_exists_indep3_of_ge_seven` (`q = 4` Quantitative Hompe `α ≥ 3`):**
   `(3 / 50 - (1331781 / 1000000) / (n - 3)) * n * (n - 1) * (n - 2) ≤ totalIndep3 D V`,
   unconditionally forcing an independent triple (`α(G) ≥ 3`) for EVERY `7 ≤ s` with ZERO `NoHost`!

## Verification Architecture
- Works in pure `ℤ` (`sum4Z`) via small-integer Cholesky factors `Q_b = sm * U_b U_b^T` (zero
  rational GCDs, zero multi-precision `LDL^T` denominators).
- `S_4`-invariance of `sum4Z` (3 adjacent transpositions) + 27-row canonical witness tables reduce
  every certificate verification to pure-`ℤ` `decide` over just `32` (`q = 3`) or `31` (`q = 4`)
  canonical 4-vertex oriented graphs!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.Flag4RationalSOSClosure

open Finset BRq2 BRq3 BR45 BypassRepair Factor3aCorePack
open scoped Classical

/-! ### Section 1: Graph Observables (`totalTransTri`, `totalEAR`, `totalInPair`, `totalIndep3`) -/

/-- Total transitive triangles `∑ p ∈ V, e(O_p, O_p)`. -/
noncomputable def totalTransTri (D : CH.Digraph) (V : Finset ℕ) : ℕ :=
  ∑ p ∈ V, ∑ x ∈ outN D V p, (outN D (outN D V p) x).card

/-- Total arcs from `A_p = inN D V p` to `R_p = V \ ({p} ∪ A_p ∪ O_p)`, summed over `p ∈ V`. -/
noncomputable def totalEAR (D : CH.Digraph) (V : Finset ℕ) : ℕ :=
  ∑ p ∈ V, ∑ a ∈ inN D V p, (outN D (V \ insert p (inN D V p ∪ outN D V p)) a).card

/-- Total ordered pairs of distinct in-neighbors `∑ p ∈ V, a_p * (a_p - 1)`. -/
noncomputable def totalInPair (D : CH.Digraph) (V : Finset ℕ) : ℕ :=
  ∑ p ∈ V, (inN D V p).card * ((inN D V p).card - 1)

/-- Total ordered independent triples `(u, v, w)` of distinct vertices in `V`. -/
noncomputable def totalIndep3 (D : CH.Digraph) (V : Finset ℕ) : ℕ :=
  ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
    if D u v ≠ true ∧ D v u ≠ true ∧ D u w ≠ true ∧ D w u ≠ true ∧
       D v w ≠ true ∧ D w v ≠ true then 1 else 0

/-! ### Section 2: Ordered 4-Tuple Sum (`sum4Z`) and `S_4` Invariance -/

/-- Sum over all ordered 4-tuples `(u, v, w, z)` of pairwise distinct vertices in `V`. -/
noncomputable def sum4Z (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) : ℤ :=
  ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
    ∑ z ∈ ((V.erase u).erase v).erase w, F u v w z

private theorem sum_erase_comm {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α → ℤ) :
    ∑ a ∈ S, ∑ b ∈ S.erase a, f a b = ∑ b ∈ S, ∑ a ∈ S.erase b, f a b := by
  have hL : (∑ a ∈ S, f a a) + ∑ a ∈ S, ∑ b ∈ S.erase a, f a b = ∑ a ∈ S, ∑ b ∈ S, f a b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha => Finset.add_sum_erase S (f a) ha
  have hR : (∑ b ∈ S, f b b) + ∑ b ∈ S, ∑ a ∈ S.erase b, f a b = ∑ b ∈ S, ∑ a ∈ S, f a b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b hb => Finset.add_sum_erase S (fun a => f a b) hb
  have hcomm : ∑ a ∈ S, ∑ b ∈ S, f a b = ∑ b ∈ S, ∑ a ∈ S, f a b := Finset.sum_comm
  linarith

private theorem sum4Z_swap23 (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) :
    sum4Z V (fun u v w z => F u v z w) = sum4Z V F := by
  unfold sum4Z
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  exact (sum_erase_comm ((V.erase u).erase v) (fun w z => F u v w z)).symm

private theorem sum4Z_swap12 (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) :
    sum4Z V (fun u v w z => F u w v z) = sum4Z V F := by
  unfold sum4Z
  refine Finset.sum_congr rfl fun u _ => ?_
  have hstep :
      ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v, ∑ z ∈ ((V.erase u).erase v).erase w, F u w v z =
      ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v, ∑ z ∈ ((V.erase u).erase w).erase v, F u w v z := by
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.erase_right_comm]
  rw [hstep]
  exact (sum_erase_comm (V.erase u) (fun w v => ∑ z ∈ ((V.erase u).erase w).erase v, F u w v z)).symm

private theorem sum4Z_swap01 (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) :
    sum4Z V (fun u v w z => F v u w z) = sum4Z V F := by
  unfold sum4Z
  have hstep :
      ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v, ∑ z ∈ ((V.erase u).erase v).erase w, F v u w z =
      ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase v).erase u, ∑ z ∈ ((V.erase v).erase u).erase w, F v u w z := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.erase_right_comm]
  rw [hstep]
  exact (sum_erase_comm V (fun v u => ∑ w ∈ (V.erase v).erase u, ∑ z ∈ ((V.erase v).erase u).erase w, F v u w z)).symm

private theorem sum4Z_add (V : Finset ℕ) (F G : ℕ → ℕ → ℕ → ℕ → ℤ) :
    sum4Z V (fun u v w z => F u v w z + G u v w z) = sum4Z V F + sum4Z V G := by
  simp only [sum4Z, Finset.sum_add_distrib]

private theorem sum4Z_sub (V : Finset ℕ) (F G : ℕ → ℕ → ℕ → ℕ → ℤ) :
    sum4Z V (fun u v w z => F u v w z - G u v w z) = sum4Z V F - sum4Z V G := by
  simp only [sum4Z, Finset.sum_sub_distrib]

private theorem sum4Z_const (V : Finset ℕ) (hn : 4 ≤ V.card) (c : ℤ) :
    sum4Z V (fun _ _ _ _ => c) =
      (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) * c := by
  unfold sum4Z
  have h3 : ∀ u ∈ V, ∀ v ∈ V.erase u, ∀ w ∈ (V.erase u).erase v,
      ∑ _z ∈ ((V.erase u).erase v).erase w, c = ((V.card : ℤ) - 3) * c := by
    intro u hu v hv w hw
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (((V.erase u).erase v).erase w).card = V.card - 3 := by
      rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]
      omega
    rw [hcard]
    have : ((V.card - 3 : ℕ) : ℤ) = (V.card : ℤ) - 3 := by omega
    rw [this]
  have h2 : ∀ u ∈ V, ∀ v ∈ V.erase u,
      ∑ w ∈ (V.erase u).erase v, ∑ _z ∈ ((V.erase u).erase v).erase w, c =
        ((V.card : ℤ) - 2) * (((V.card : ℤ) - 3) * c) := by
    intro u hu v hv
    rw [Finset.sum_congr rfl (h3 u hu v hv), Finset.sum_const, nsmul_eq_mul]
    have hcard : ((V.erase u).erase v).card = V.card - 2 := by
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
    rw [hcard]
    have : ((V.card - 2 : ℕ) : ℤ) = (V.card : ℤ) - 2 := by omega
    rw [this]
  have h1 : ∀ u ∈ V,
      ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v, ∑ _z ∈ ((V.erase u).erase v).erase w, c =
        ((V.card : ℤ) - 1) * (((V.card : ℤ) - 2) * (((V.card : ℤ) - 3) * c)) := by
    intro u hu
    rw [Finset.sum_congr rfl (h2 u hu), Finset.sum_const, nsmul_eq_mul]
    have hcard : (V.erase u).card = V.card - 1 := Finset.card_erase_of_mem hu
    rw [hcard]
    have : ((V.card - 1 : ℕ) : ℤ) = (V.card : ℤ) - 1 := by omega
    rw [this]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem sum4Z_nonneg (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hF : ∀ u ∈ V, ∀ v ∈ V.erase u, ∀ w ∈ (V.erase u).erase v,
      ∀ z ∈ ((V.erase u).erase v).erase w, 0 ≤ F u v w z) :
    0 ≤ sum4Z V F := by
  unfold sum4Z
  exact Finset.sum_nonneg fun u hu => Finset.sum_nonneg fun v hv =>
    Finset.sum_nonneg fun w hw => Finset.sum_nonneg fun z hz => hF u hu v hv w hw z hz

private theorem sum4Z_mul_const (V : Finset ℕ) (c : ℤ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) :
    sum4Z V (fun u v w z => c * F u v w z) = c * sum4Z V F := by
  simp only [sum4Z, ← Finset.mul_sum]

private theorem sum4Z_congr (V : Finset ℕ) {F G : ℕ → ℕ → ℕ → ℕ → ℤ}
    (h : ∀ u ∈ V, ∀ v ∈ V.erase u, ∀ w ∈ (V.erase u).erase v,
      ∀ z ∈ ((V.erase u).erase v).erase w, F u v w z = G u v w z) :
    sum4Z V F = sum4Z V G := by
  unfold sum4Z
  exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
    Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun z hz => h u hu v hv w hw z hz

/-! ### Section 3: Explicit `S_4` Group Table (`Fin 24`), 6-Trit Encoding (`Fin 729`), and Canon Witnesses -/

private def pTab (p : Fin 24) (i : Fin 4) : Fin 4 :=
  match p.val with
  | 0 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 1 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  | 2 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 3 => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
  | 4 => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  | 5 => match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 1
  | 6 => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3
  | 7 => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
  | 8 => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3
  | 9 => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0
  | 10 => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2
  | 11 => match i.val with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0
  | 12 => match i.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3
  | 13 => match i.val with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1
  | 14 => match i.val with | 0 => 2 | 1 => 1 | 2 => 0 | _ => 3
  | 15 => match i.val with | 0 => 2 | 1 => 1 | 2 => 3 | _ => 0
  | 16 => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1
  | 17 => match i.val with | 0 => 2 | 1 => 3 | 2 => 1 | _ => 0
  | 18 => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2
  | 19 => match i.val with | 0 => 3 | 1 => 0 | 2 => 2 | _ => 1
  | 20 => match i.val with | 0 => 3 | 1 => 1 | 2 => 0 | _ => 2
  | 21 => match i.val with | 0 => 3 | 1 => 1 | 2 => 2 | _ => 0
  | 22 => match i.val with | 0 => 3 | 1 => 2 | 2 => 0 | _ => 1
  | 23 => match i.val with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
  | _ => i

private def mulP (p q : Fin 24) : Fin 24 :=
  match p.val with
  | 0 => match q.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 15 | 16 => 16 | 17 => 17 | 18 => 18 | 19 => 19 | 20 => 20 | 21 => 21 | 22 => 22 | 23 => 23 | _ => 0
  | 1 => match q.val with | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 7 | 7 => 6 | 8 => 10 | 9 => 11 | 10 => 8 | 11 => 9 | 12 => 18 | 13 => 19 | 14 => 20 | 15 => 21 | 16 => 22 | 17 => 23 | 18 => 12 | 19 => 13 | 20 => 14 | 21 => 15 | 22 => 16 | 23 => 17 | _ => 0
  | 2 => match q.val with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 5 | 5 => 4 | 6 => 12 | 7 => 13 | 8 => 14 | 9 => 15 | 10 => 16 | 11 => 17 | 12 => 6 | 13 => 7 | 14 => 8 | 15 => 9 | 16 => 10 | 17 => 11 | 18 => 19 | 19 => 18 | 20 => 22 | 21 => 23 | 22 => 20 | 23 => 21 | _ => 0
  | 3 => match q.val with | 0 => 3 | 1 => 2 | 2 => 5 | 3 => 4 | 4 => 0 | 5 => 1 | 6 => 13 | 7 => 12 | 8 => 16 | 9 => 17 | 10 => 14 | 11 => 15 | 12 => 19 | 13 => 18 | 14 => 22 | 15 => 23 | 16 => 20 | 17 => 21 | 18 => 6 | 19 => 7 | 20 => 8 | 21 => 9 | 22 => 10 | 23 => 11 | _ => 0
  | 4 => match q.val with | 0 => 4 | 1 => 5 | 2 => 1 | 3 => 0 | 4 => 3 | 5 => 2 | 6 => 18 | 7 => 19 | 8 => 20 | 9 => 21 | 10 => 22 | 11 => 23 | 12 => 7 | 13 => 6 | 14 => 10 | 15 => 11 | 16 => 8 | 17 => 9 | 18 => 13 | 19 => 12 | 20 => 16 | 21 => 17 | 22 => 14 | 23 => 15 | _ => 0
  | 5 => match q.val with | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 0 | 6 => 19 | 7 => 18 | 8 => 22 | 9 => 23 | 10 => 20 | 11 => 21 | 12 => 13 | 13 => 12 | 14 => 16 | 15 => 17 | 16 => 14 | 17 => 15 | 18 => 7 | 19 => 6 | 20 => 10 | 21 => 11 | 22 => 8 | 23 => 9 | _ => 0
  | 6 => match q.val with | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 9 | 4 => 10 | 5 => 11 | 6 => 0 | 7 => 1 | 8 => 2 | 9 => 3 | 10 => 4 | 11 => 5 | 12 => 14 | 13 => 15 | 14 => 12 | 15 => 13 | 16 => 17 | 17 => 16 | 18 => 20 | 19 => 21 | 20 => 18 | 21 => 19 | 22 => 23 | 23 => 22 | _ => 0
  | 7 => match q.val with | 0 => 7 | 1 => 6 | 2 => 10 | 3 => 11 | 4 => 8 | 5 => 9 | 6 => 1 | 7 => 0 | 8 => 4 | 9 => 5 | 10 => 2 | 11 => 3 | 12 => 20 | 13 => 21 | 14 => 18 | 15 => 19 | 16 => 23 | 17 => 22 | 18 => 14 | 19 => 15 | 20 => 12 | 21 => 13 | 22 => 17 | 23 => 16 | _ => 0
  | 8 => match q.val with | 0 => 8 | 1 => 9 | 2 => 6 | 3 => 7 | 4 => 11 | 5 => 10 | 6 => 14 | 7 => 15 | 8 => 12 | 9 => 13 | 10 => 17 | 11 => 16 | 12 => 0 | 13 => 1 | 14 => 2 | 15 => 3 | 16 => 4 | 17 => 5 | 18 => 21 | 19 => 20 | 20 => 23 | 21 => 22 | 22 => 18 | 23 => 19 | _ => 0
  | 9 => match q.val with | 0 => 9 | 1 => 8 | 2 => 11 | 3 => 10 | 4 => 6 | 5 => 7 | 6 => 15 | 7 => 14 | 8 => 17 | 9 => 16 | 10 => 12 | 11 => 13 | 12 => 21 | 13 => 20 | 14 => 23 | 15 => 22 | 16 => 18 | 17 => 19 | 18 => 0 | 19 => 1 | 20 => 2 | 21 => 3 | 22 => 4 | 23 => 5 | _ => 0
  | 10 => match q.val with | 0 => 10 | 1 => 11 | 2 => 7 | 3 => 6 | 4 => 9 | 5 => 8 | 6 => 20 | 7 => 21 | 8 => 18 | 9 => 19 | 10 => 23 | 11 => 22 | 12 => 1 | 13 => 0 | 14 => 4 | 15 => 5 | 16 => 2 | 17 => 3 | 18 => 15 | 19 => 14 | 20 => 17 | 21 => 16 | 22 => 12 | 23 => 13 | _ => 0
  | 11 => match q.val with | 0 => 11 | 1 => 10 | 2 => 9 | 3 => 8 | 4 => 7 | 5 => 6 | 6 => 21 | 7 => 20 | 8 => 23 | 9 => 22 | 10 => 18 | 11 => 19 | 12 => 15 | 13 => 14 | 14 => 17 | 15 => 16 | 16 => 12 | 17 => 13 | 18 => 1 | 19 => 0 | 20 => 4 | 21 => 5 | 22 => 2 | 23 => 3 | _ => 0
  | 12 => match q.val with | 0 => 12 | 1 => 13 | 2 => 14 | 3 => 15 | 4 => 16 | 5 => 17 | 6 => 2 | 7 => 3 | 8 => 0 | 9 => 1 | 10 => 5 | 11 => 4 | 12 => 8 | 13 => 9 | 14 => 6 | 15 => 7 | 16 => 11 | 17 => 10 | 18 => 22 | 19 => 23 | 20 => 19 | 21 => 18 | 22 => 21 | 23 => 20 | _ => 0
  | 13 => match q.val with | 0 => 13 | 1 => 12 | 2 => 16 | 3 => 17 | 4 => 14 | 5 => 15 | 6 => 3 | 7 => 2 | 8 => 5 | 9 => 4 | 10 => 0 | 11 => 1 | 12 => 22 | 13 => 23 | 14 => 19 | 15 => 18 | 16 => 21 | 17 => 20 | 18 => 8 | 19 => 9 | 20 => 6 | 21 => 7 | 22 => 11 | 23 => 10 | _ => 0
  | 14 => match q.val with | 0 => 14 | 1 => 15 | 2 => 12 | 3 => 13 | 4 => 17 | 5 => 16 | 6 => 8 | 7 => 9 | 8 => 6 | 9 => 7 | 10 => 11 | 11 => 10 | 12 => 2 | 13 => 3 | 14 => 0 | 15 => 1 | 16 => 5 | 17 => 4 | 18 => 23 | 19 => 22 | 20 => 21 | 21 => 20 | 22 => 19 | 23 => 18 | _ => 0
  | 15 => match q.val with | 0 => 15 | 1 => 14 | 2 => 17 | 3 => 16 | 4 => 12 | 5 => 13 | 6 => 9 | 7 => 8 | 8 => 11 | 9 => 10 | 10 => 6 | 11 => 7 | 12 => 23 | 13 => 22 | 14 => 21 | 15 => 20 | 16 => 19 | 17 => 18 | 18 => 2 | 19 => 3 | 20 => 0 | 21 => 1 | 22 => 5 | 23 => 4 | _ => 0
  | 16 => match q.val with | 0 => 16 | 1 => 17 | 2 => 13 | 3 => 12 | 4 => 15 | 5 => 14 | 6 => 22 | 7 => 23 | 8 => 19 | 9 => 18 | 10 => 21 | 11 => 20 | 12 => 3 | 13 => 2 | 14 => 5 | 15 => 4 | 16 => 0 | 17 => 1 | 18 => 9 | 19 => 8 | 20 => 11 | 21 => 10 | 22 => 6 | 23 => 7 | _ => 0
  | 17 => match q.val with | 0 => 17 | 1 => 16 | 2 => 15 | 3 => 14 | 4 => 13 | 5 => 12 | 6 => 23 | 7 => 22 | 8 => 21 | 9 => 20 | 10 => 19 | 11 => 18 | 12 => 9 | 13 => 8 | 14 => 11 | 15 => 10 | 16 => 6 | 17 => 7 | 18 => 3 | 19 => 2 | 20 => 5 | 21 => 4 | 22 => 0 | 23 => 1 | _ => 0
  | 18 => match q.val with | 0 => 18 | 1 => 19 | 2 => 20 | 3 => 21 | 4 => 22 | 5 => 23 | 6 => 4 | 7 => 5 | 8 => 1 | 9 => 0 | 10 => 3 | 11 => 2 | 12 => 10 | 13 => 11 | 14 => 7 | 15 => 6 | 16 => 9 | 17 => 8 | 18 => 16 | 19 => 17 | 20 => 13 | 21 => 12 | 22 => 15 | 23 => 14 | _ => 0
  | 19 => match q.val with | 0 => 19 | 1 => 18 | 2 => 22 | 3 => 23 | 4 => 20 | 5 => 21 | 6 => 5 | 7 => 4 | 8 => 3 | 9 => 2 | 10 => 1 | 11 => 0 | 12 => 16 | 13 => 17 | 14 => 13 | 15 => 12 | 16 => 15 | 17 => 14 | 18 => 10 | 19 => 11 | 20 => 7 | 21 => 6 | 22 => 9 | 23 => 8 | _ => 0
  | 20 => match q.val with | 0 => 20 | 1 => 21 | 2 => 18 | 3 => 19 | 4 => 23 | 5 => 22 | 6 => 10 | 7 => 11 | 8 => 7 | 9 => 6 | 10 => 9 | 11 => 8 | 12 => 4 | 13 => 5 | 14 => 1 | 15 => 0 | 16 => 3 | 17 => 2 | 18 => 17 | 19 => 16 | 20 => 15 | 21 => 14 | 22 => 13 | 23 => 12 | _ => 0
  | 21 => match q.val with | 0 => 21 | 1 => 20 | 2 => 23 | 3 => 22 | 4 => 18 | 5 => 19 | 6 => 11 | 7 => 10 | 8 => 9 | 9 => 8 | 10 => 7 | 11 => 6 | 12 => 17 | 13 => 16 | 14 => 15 | 15 => 14 | 16 => 13 | 17 => 12 | 18 => 4 | 19 => 5 | 20 => 1 | 21 => 0 | 22 => 3 | 23 => 2 | _ => 0
  | 22 => match q.val with | 0 => 22 | 1 => 23 | 2 => 19 | 3 => 18 | 4 => 21 | 5 => 20 | 6 => 16 | 7 => 17 | 8 => 13 | 9 => 12 | 10 => 15 | 11 => 14 | 12 => 5 | 13 => 4 | 14 => 3 | 15 => 2 | 16 => 1 | 17 => 0 | 18 => 11 | 19 => 10 | 20 => 9 | 21 => 8 | 22 => 7 | 23 => 6 | _ => 0
  | 23 => match q.val with | 0 => 23 | 1 => 22 | 2 => 21 | 3 => 20 | 4 => 19 | 5 => 18 | 6 => 17 | 7 => 16 | 8 => 15 | 9 => 14 | 10 => 13 | 11 => 12 | 12 => 11 | 13 => 10 | 14 => 9 | 15 => 8 | 16 => 7 | 17 => 6 | 18 => 5 | 19 => 4 | 20 => 3 | 21 => 2 | 22 => 1 | 23 => 0 | _ => 0
  | _ => 0

private def invP (p : Fin 24) : Fin 24 :=
  match p.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 12 | 9 => 18 | 10 => 13 | 11 => 19 | 12 => 8 | 13 => 10 | 14 => 14 | 15 => 20 | 16 => 16 | 17 => 22 | 18 => 9 | 19 => 11 | 20 => 15 | 21 => 21 | 22 => 17 | 23 => 23 | _ => 0

private theorem pTab_mulP : ∀ p q : Fin 24, ∀ i : Fin 4,
    pTab (mulP p q) i = pTab p (pTab q i) := by decide

private theorem mulP_invL : ∀ p q : Fin 24, mulP (invP p) (mulP p q) = q := by decide

private theorem mulP_invR : ∀ p q : Fin 24, mulP p (mulP (invP p) q) = q := by decide

private theorem pTab_inj : ∀ p : Fin 24, ∀ i j : Fin 4, pTab p i = pTab p j → i = j := by decide

private def vec4 (u v w z : ℕ) (i : Fin 4) : ℕ :=
  match i.val with
  | 0 => u
  | 1 => v
  | 2 => w
  | _ => z

private def applyP (p : Fin 24) (u v w z : ℕ) (i : Fin 4) : ℕ :=
  vec4 u v w z (pTab p i)

private theorem applyP_comp (p q : Fin 24) (u v w z : ℕ) (i : Fin 4) :
    applyP q (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3) i =
      applyP (mulP p q) u v w z i := by
  simp only [applyP, pTab_mulP]
  have hq : ∀ k : Fin 4,
      vec4 (vec4 u v w z (pTab p 0)) (vec4 u v w z (pTab p 1))
        (vec4 u v w z (pTab p 2)) (vec4 u v w z (pTab p 3)) k = vec4 u v w z (pTab p k) := by
    intro k; fin_cases k <;> rfl
  exact hq (pTab q i)

private theorem sum4Z_applyP (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) (p : Fin 24) :
    sum4Z V (fun u v w z =>
      F (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3)) =
      sum4Z V F := by
  fin_cases p
  · rfl
  · exact (sum4Z_swap23 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap12 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap12 V (fun u v w z => F u v z w)) |>.trans (sum4Z_swap23 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap23 V (fun u v w z => F u w v z)) |>.trans (sum4Z_swap12 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap12 V (fun u v w z => F u z v w)) |>.trans (sum4Z_swap23 V (fun u v w z => F u w v z)) |>.trans (sum4Z_swap12 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap01 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap01 V (fun u v w z => F u v z w)) |>.trans (sum4Z_swap23 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap01 V (fun u v w z => F u w v z)) |>.trans (sum4Z_swap12 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap01 V (fun u v w z => F u w z v)) |>.trans (sum4Z_swap12 V (fun u v w z => F u v z w)) |>.trans (sum4Z_swap23 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap01 V (fun u v w z => F u z v w)) |>.trans (sum4Z_swap23 V (fun u v w z => F u w v z)) |>.trans (sum4Z_swap12 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap01 V (fun u v w z => F u z w v)) |>.trans (sum4Z_swap12 V (fun u v w z => F u z v w)) |>.trans (sum4Z_swap23 V (fun u v w z => F u w v z)) |>.trans (sum4Z_swap12 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap12 V (fun u v w z => F v u w z)) |>.trans (sum4Z_swap01 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap12 V (fun u v w z => F v u z w)) |>.trans (sum4Z_swap23 V (fun u v w z => F v u w z)) |>.trans (sum4Z_swap01 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap01 V (fun u v w z => F w u v z)) |>.trans (sum4Z_swap12 V (fun u v w z => F v u w z)) |>.trans (sum4Z_swap01 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap01 V (fun u v w z => F w u z v)) |>.trans (sum4Z_swap12 V (fun u v w z => F v u z w)) |>.trans (sum4Z_swap23 V (fun u v w z => F v u w z)) |>.trans (sum4Z_swap01 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap12 V (fun u v w z => F v z u w)) |>.trans (sum4Z_swap23 V (fun u v w z => F v w u z)) |>.trans (sum4Z_swap01 V (fun u v w z => F u w v z)) |>.trans (sum4Z_swap12 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap01 V (fun u v w z => F w z u v)) |>.trans (sum4Z_swap12 V (fun u v w z => F v z u w)) |>.trans (sum4Z_swap23 V (fun u v w z => F v w u z)) |>.trans (sum4Z_swap01 V (fun u v w z => F u w v z)) |>.trans (sum4Z_swap12 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap23 V (fun u v w z => F w u v z)) |>.trans (sum4Z_swap12 V (fun u v w z => F v u w z)) |>.trans (sum4Z_swap01 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap12 V (fun u v w z => F z u v w)) |>.trans (sum4Z_swap23 V (fun u v w z => F w u v z)) |>.trans (sum4Z_swap12 V (fun u v w z => F v u w z)) |>.trans (sum4Z_swap01 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap01 V (fun u v w z => F z u v w)) |>.trans (sum4Z_swap23 V (fun u v w z => F w u v z)) |>.trans (sum4Z_swap12 V (fun u v w z => F v u w z)) |>.trans (sum4Z_swap01 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap01 V (fun u v w z => F z u w v)) |>.trans (sum4Z_swap12 V (fun u v w z => F z u v w)) |>.trans (sum4Z_swap23 V (fun u v w z => F w u v z)) |>.trans (sum4Z_swap12 V (fun u v w z => F v u w z)) |>.trans (sum4Z_swap01 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap12 V (fun u v w z => F z v u w)) |>.trans (sum4Z_swap23 V (fun u v w z => F w v u z)) |>.trans (sum4Z_swap01 V (fun u v w z => F w u v z)) |>.trans (sum4Z_swap12 V (fun u v w z => F v u w z)) |>.trans (sum4Z_swap01 V (fun u v w z => F u v w z))
  · exact (sum4Z_swap01 V (fun u v w z => F z w u v)) |>.trans (sum4Z_swap12 V (fun u v w z => F z v u w)) |>.trans (sum4Z_swap23 V (fun u v w z => F w v u z)) |>.trans (sum4Z_swap01 V (fun u v w z => F w u v z)) |>.trans (sum4Z_swap12 V (fun u v w z => F v u w z)) |>.trans (sum4Z_swap01 V (fun u v w z => F u v w z))

private def sum24 (f : Fin 24 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
  f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 +
  f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23

private theorem sum24_eq_sum (f : Fin 24 → ℤ) : sum24 f = ∑ p : Fin 24, f p := by
  have h : (∑ p : Fin 24, f p) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
      (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 +
      (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + f 23)))))))))))))))))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  rw [h, sum24]
  ring

private noncomputable def symm24 (F : ℕ → ℕ → ℕ → ℕ → ℤ) (u v w z : ℕ) : ℤ :=
  ∑ p : Fin 24,
    F (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3)

private theorem sum4Z_symm24 (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) :
    sum4Z V (symm24 F) = 24 * sum4Z V F := by
  have h1 : ∀ u v w,
      ∑ z ∈ ((V.erase u).erase v).erase w, symm24 F u v w z =
        ∑ p : Fin 24, ∑ z ∈ ((V.erase u).erase v).erase w,
          F (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3) :=
    fun u v w => Finset.sum_comm
  have h2 : ∀ u v,
      ∑ w ∈ (V.erase u).erase v, ∑ z ∈ ((V.erase u).erase v).erase w, symm24 F u v w z =
        ∑ p : Fin 24, ∑ w ∈ (V.erase u).erase v, ∑ z ∈ ((V.erase u).erase v).erase w,
          F (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3) := by
    intro u v
    rw [Finset.sum_congr rfl fun w _ => h1 u v w, Finset.sum_comm]
  have h3 : ∀ u,
      ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v, ∑ z ∈ ((V.erase u).erase v).erase w, symm24 F u v w z =
        ∑ p : Fin 24, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v, ∑ z ∈ ((V.erase u).erase v).erase w,
          F (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3) := by
    intro u
    rw [Finset.sum_congr rfl fun v _ => h2 u v, Finset.sum_comm]
  conv_lhs => unfold sum4Z
  rw [Finset.sum_congr rfl fun u _ => h3 u, Finset.sum_comm]
  have hconst : ∀ p : Fin 24,
      (∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v, ∑ z ∈ ((V.erase u).erase v).erase w,
        F (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3)) =
        sum4Z V F := fun p => sum4Z_applyP V F p
  rw [Finset.sum_congr rfl fun p _ => hconst p, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp

private theorem symm24_applyP (F : ℕ → ℕ → ℕ → ℕ → ℤ) (p : Fin 24) (u v w z : ℕ) :
    symm24 F (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3) =
      symm24 F u v w z := by
  unfold symm24
  have heq : ∀ q : Fin 24,
      F (applyP q (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3) 0)
        (applyP q (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3) 1)
        (applyP q (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3) 2)
        (applyP q (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3) 3) =
      F (applyP (mulP p q) u v w z 0) (applyP (mulP p q) u v w z 1)
        (applyP (mulP p q) u v w z 2) (applyP (mulP p q) u v w z 3) := by
    intro q
    simp only [applyP_comp]
  rw [Finset.sum_congr rfl fun q _ => heq q]
  refine Finset.sum_equiv (Equiv.mk (mulP p) (mulP (invP p)) (mulP_invL p) (mulP_invR p))
    (fun _ => by simp) (fun _ _ => rfl)

/-! ### Section 4: Trits, 6-Trit Code (`Fin 729`), `permCode`, and Canon Witnesses -/

private def flipTrit (t : Fin 3) : Fin 3 :=
  match t.val with
  | 0 => 0
  | 1 => 2
  | _ => 1

private noncomputable def trit (D : CH.Digraph) (u v : ℕ) : Fin 3 :=
  if D u v = true then 1 else if D v u = true then 2 else 0

private theorem trit_self {D : CH.Digraph} {V : Finset ℕ} {q u : ℕ}
    (hq : 1 ≤ q) (free : QFree D V q) (hu : u ∈ V) :
    trit D u u = 0 := by
  have hno : D u u ≠ true := loopfree free hq hu
  unfold trit
  simp [hno]

private theorem trit_swap {D : CH.Digraph} {V : Finset ℕ} {q u v : ℕ}
    (hq : 2 ≤ q) (free : QFree D V q) (hu : u ∈ V) (hv : v ∈ V) :
    trit D v u = flipTrit (trit D u v) := by
  unfold trit
  by_cases huv : D u v = true
  · have hvu : D v u ≠ true := fun h => digonfree free hq hu hv huv h
    simp [huv, hvu, flipTrit]
  · by_cases hvu : D v u = true
    · simp [huv, hvu, flipTrit]
    · simp [huv, hvu, flipTrit]

private theorem trit_eq_one_iff {D : CH.Digraph} {u v : ℕ} :
    trit D u v = 1 ↔ D u v = true := by
  unfold trit
  by_cases huv : D u v = true
  · simp [huv]
  · by_cases hvu : D v u = true <;> simp [huv, hvu]

private theorem trit_eq_two_iff {D : CH.Digraph} {V : Finset ℕ} {q u v : ℕ}
    (hq : 2 ≤ q) (free : QFree D V q) (hu : u ∈ V) (hv : v ∈ V) :
    trit D u v = 2 ↔ D v u = true := by
  unfold trit
  by_cases hvu : D v u = true
  · have huv : D u v ≠ true := fun h => digonfree free hq hu hv h hvu
    simp [huv, hvu]
  · by_cases huv : D u v = true <;> simp [huv, hvu]

private theorem trit_eq_zero_iff {D : CH.Digraph} {u v : ℕ} :
    trit D u v = 0 ↔ D u v ≠ true ∧ D v u ≠ true := by
  unfold trit
  by_cases huv : D u v = true
  · simp [huv]
  · by_cases hvu : D v u = true <;> simp [huv, hvu]

private def pack6 (t01 t02 t03 t12 t13 t23 : Fin 3) : Fin 729 :=
  ⟨t01.val + 3 * (t02.val + 3 * (t03.val + 3 * (t12.val + 3 * (t13.val + 3 * t23.val)))),
    by omega⟩

private def getT01 (c : Fin 729) : Fin 3 := ⟨c.val % 3, by omega⟩
private def getT02 (c : Fin 729) : Fin 3 := ⟨(c.val / 3) % 3, by omega⟩
private def getT03 (c : Fin 729) : Fin 3 := ⟨(c.val / 9) % 3, by omega⟩
private def getT12 (c : Fin 729) : Fin 3 := ⟨(c.val / 27) % 3, by omega⟩
private def getT13 (c : Fin 729) : Fin 3 := ⟨(c.val / 81) % 3, by omega⟩
private def getT23 (c : Fin 729) : Fin 3 := ⟨(c.val / 243) % 3, by omega⟩

private theorem get_pack6 : ∀ a b c d e f : Fin 3,
    getT01 (pack6 a b c d e f) = a ∧
    getT02 (pack6 a b c d e f) = b ∧
    getT03 (pack6 a b c d e f) = c ∧
    getT12 (pack6 a b c d e f) = d ∧
    getT13 (pack6 a b c d e f) = e ∧
    getT23 (pack6 a b c d e f) = f := by decide

private def tritMat (c : Fin 729) (i j : Fin 4) : Fin 3 :=
  match i.val, j.val with
  | 0, 1 => getT01 c
  | 0, 2 => getT02 c
  | 0, 3 => getT03 c
  | 1, 2 => getT12 c
  | 1, 3 => getT13 c
  | 2, 3 => getT23 c
  | 1, 0 => flipTrit (getT01 c)
  | 2, 0 => flipTrit (getT02 c)
  | 3, 0 => flipTrit (getT03 c)
  | 2, 1 => flipTrit (getT12 c)
  | 3, 1 => flipTrit (getT13 c)
  | 3, 2 => flipTrit (getT23 c)
  | _, _ => 0

private def permCode (p : Fin 24) (c : Fin 729) : Fin 729 :=
  pack6
    (tritMat c (pTab p 0) (pTab p 1))
    (tritMat c (pTab p 0) (pTab p 2))
    (tritMat c (pTab p 0) (pTab p 3))
    (tritMat c (pTab p 1) (pTab p 2))
    (tritMat c (pTab p 1) (pTab p 3))
    (tritMat c (pTab p 2) (pTab p 3))

private noncomputable def code4 (D : CH.Digraph) (u v w z : ℕ) : Fin 729 :=
  pack6 (trit D u v) (trit D u w) (trit D u z) (trit D v w) (trit D v z) (trit D w z)

private theorem tritMat_code4 {D : CH.Digraph} {V : Finset ℕ} {q u v w z : ℕ}
    (hq : 2 ≤ q) (free : QFree D V q) (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V) (hz : z ∈ V)
    (i j : Fin 4) :
    tritMat (code4 D u v w z) i j = trit D (vec4 u v w z i) (vec4 u v w z j) := by
  have hg := get_pack6 (trit D u v) (trit D u w) (trit D u z) (trit D v w) (trit D v z) (trit D w z)
  fin_cases i <;> fin_cases j <;>
    simp only [tritMat, code4, vec4, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]
  all_goals first
    | exact (trit_self (by omega) free hu).symm
    | exact (trit_self (by omega) free hv).symm
    | exact (trit_self (by omega) free hw).symm
    | exact (trit_self (by omega) free hz).symm
    | exact (trit_swap hq free hu hv).symm
    | exact (trit_swap hq free hu hw).symm
    | exact (trit_swap hq free hu hz).symm
    | exact (trit_swap hq free hv hw).symm
    | exact (trit_swap hq free hv hz).symm
    | exact (trit_swap hq free hw hz).symm

private theorem code4_applyP {D : CH.Digraph} {V : Finset ℕ} {q u v w z : ℕ}
    (hq : 2 ≤ q) (free : QFree D V q) (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V) (hz : z ∈ V)
    (p : Fin 24) :
    code4 D (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3) =
      permCode p (code4 D u v w z) := by
  conv_lhs => unfold code4
  unfold permCode applyP
  simp only [← tritMat_code4 hq free hu hv hw hz]

private def hasTriTrit (t01 t02 t12 : Fin 3) : Bool :=
  (t01.val == 1 && t12.val == 1 && t02.val == 2) ||
  (t01.val == 2 && t12.val == 2 && t02.val == 1)

private def isQFreeCode3 (c : Fin 729) : Bool :=
  !hasTriTrit (getT01 c) (getT02 c) (getT12 c) &&
  !hasTriTrit (getT01 c) (getT03 c) (getT13 c) &&
  !hasTriTrit (getT02 c) (getT03 c) (getT23 c) &&
  !hasTriTrit (getT12 c) (getT13 c) (getT23 c)

private def hasArcMat (c : Fin 729) (i j : Fin 4) : Bool :=
  (tritMat c i j).val == 1

private def isQFreeCode4 (c : Fin 729) : Bool :=
  isQFreeCode3 c &&
  !(hasArcMat c 0 1 && hasArcMat c 1 2 && hasArcMat c 2 3 && hasArcMat c 3 0) &&
  !(hasArcMat c 0 1 && hasArcMat c 1 3 && hasArcMat c 3 2 && hasArcMat c 2 0) &&
  !(hasArcMat c 0 2 && hasArcMat c 2 1 && hasArcMat c 1 3 && hasArcMat c 3 0) &&
  !(hasArcMat c 0 2 && hasArcMat c 2 3 && hasArcMat c 3 1 && hasArcMat c 1 0) &&
  !(hasArcMat c 0 3 && hasArcMat c 3 1 && hasArcMat c 1 2 && hasArcMat c 2 0) &&
  !(hasArcMat c 0 3 && hasArcMat c 3 2 && hasArcMat c 2 1 && hasArcMat c 1 0)

private theorem not_hasTriTrit_of_qfree {D : CH.Digraph} {V : Finset ℕ} {q a b c : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) :
    hasTriTrit (trit D a b) (trit D a c) (trit D b c) = false := by
  unfold hasTriTrit
  by_contra h
  have ht : ((trit D a b).val == 1 && (trit D b c).val == 1 && (trit D a c).val == 2) = true ∨
      ((trit D a b).val == 2 && (trit D b c).val == 2 && (trit D a c).val == 1) = true := by
    cases h1 : ((trit D a b).val == 1 && (trit D b c).val == 1 && (trit D a c).val == 2) <;>
    cases h2 : ((trit D a b).val == 2 && (trit D b c).val == 2 && (trit D a c).val == 1) <;>
    simp_all
  rcases ht with h1 | h2
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have hab : D a b = true := trit_eq_one_iff.mp (Fin.ext h1.1.1)
    have hbc : D b c = true := trit_eq_one_iff.mp (Fin.ext h1.1.2)
    have hca : D c a = true := (trit_eq_two_iff (by omega) free ha hc).mp (Fin.ext h1.2)
    exact free a 3 (by omega) hq (.step hb hab (.step hc hbc (.step ha hca (.refl a))))
  · simp only [Bool.and_eq_true, beq_iff_eq] at h2
    have hba : D b a = true := (trit_eq_two_iff (by omega) free ha hb).mp (Fin.ext h2.1.1)
    have hcb : D c b = true := (trit_eq_two_iff (by omega) free hb hc).mp (Fin.ext h2.1.2)
    have hac : D a c = true := trit_eq_one_iff.mp (Fin.ext h2.2)
    exact free a 3 (by omega) hq (.step hc hac (.step hb hcb (.step ha hba (.refl a))))

private theorem isQFreeCode3_code4 {D : CH.Digraph} {V : Finset ℕ} {q u v w z : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V) (hz : z ∈ V) :
    isQFreeCode3 (code4 D u v w z) = true := by
  have hg := get_pack6 (trit D u v) (trit D u w) (trit D u z) (trit D v w) (trit D v z) (trit D w z)
  unfold isQFreeCode3 code4
  rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]
  rw [not_hasTriTrit_of_qfree hq free hu hv hw,
      not_hasTriTrit_of_qfree hq free hu hv hz,
      not_hasTriTrit_of_qfree hq free hu hw hz,
      not_hasTriTrit_of_qfree hq free hv hw hz]
  rfl

private theorem not_fourCycle_of_qfree {D : CH.Digraph} {V : Finset ℕ} {q u v w z : ℕ}
    (hq : 4 ≤ q) (free : QFree D V q) (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V) (hz : z ∈ V)
    (i j k l : Fin 4) :
    (hasArcMat (code4 D u v w z) i j && hasArcMat (code4 D u v w z) j k &&
     hasArcMat (code4 D u v w z) k l && hasArcMat (code4 D u v w z) l i) = false := by
  by_contra h
  have ht : (hasArcMat (code4 D u v w z) i j && hasArcMat (code4 D u v w z) j k &&
     hasArcMat (code4 D u v w z) k l && hasArcMat (code4 D u v w z) l i) = true := by
    cases h0 : (hasArcMat (code4 D u v w z) i j && hasArcMat (code4 D u v w z) j k &&
      hasArcMat (code4 D u v w z) k l && hasArcMat (code4 D u v w z) l i) <;> simp_all
  simp only [Bool.and_eq_true, hasArcMat, beq_iff_eq] at ht
  have hmem : ∀ a : Fin 4, vec4 u v w z a ∈ V := fun a => by fin_cases a <;> assumption
  have hij : D (vec4 u v w z i) (vec4 u v w z j) = true := by
    rw [← trit_eq_one_iff, ← tritMat_code4 (by omega) free hu hv hw hz]; exact Fin.ext ht.1.1.1
  have hjk : D (vec4 u v w z j) (vec4 u v w z k) = true := by
    rw [← trit_eq_one_iff, ← tritMat_code4 (by omega) free hu hv hw hz]; exact Fin.ext ht.1.1.2
  have hkl : D (vec4 u v w z k) (vec4 u v w z l) = true := by
    rw [← trit_eq_one_iff, ← tritMat_code4 (by omega) free hu hv hw hz]; exact Fin.ext ht.1.2
  have hli : D (vec4 u v w z l) (vec4 u v w z i) = true := by
    rw [← trit_eq_one_iff, ← tritMat_code4 (by omega) free hu hv hw hz]; exact Fin.ext ht.2
  exact free (vec4 u v w z i) 4 (by omega) hq
    (.step (hmem j) hij (.step (hmem k) hjk (.step (hmem l) hkl (.step (hmem i) hli (.refl _)))))

private theorem isQFreeCode4_code4 {D : CH.Digraph} {V : Finset ℕ} {q u v w z : ℕ}
    (hq : 4 ≤ q) (free : QFree D V q) (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V) (hz : z ∈ V) :
    isQFreeCode4 (code4 D u v w z) = true := by
  unfold isQFreeCode4
  rw [isQFreeCode3_code4 (by omega) free hu hv hw hz,
      not_fourCycle_of_qfree hq free hu hv hw hz 0 1 2 3,
      not_fourCycle_of_qfree hq free hu hv hw hz 0 1 3 2,
      not_fourCycle_of_qfree hq free hu hv hw hz 0 2 1 3,
      not_fourCycle_of_qfree hq free hu hv hw hz 0 2 3 1,
      not_fourCycle_of_qfree hq free hu hv hw hz 0 3 1 2,
      not_fourCycle_of_qfree hq free hu hv hw hz 0 3 2 1]
  rfl

private def canonCodes3 (i : Fin 32) : Fin 729 :=
  match i.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨4, by omega⟩ | 3 => ⟨5, by omega⟩ | 4 => ⟨8, by omega⟩ | 5 => ⟨13, by omega⟩ | 6 => ⟨14, by omega⟩ | 7 => ⟨17, by omega⟩ | 8 => ⟨26, by omega⟩ | 9 => ⟨31, by omega⟩ | 10 => ⟨36, by omega⟩ | 11 => ⟨37, by omega⟩ | 12 => ⟨39, by omega⟩ | 13 => ⟨40, by omega⟩ | 14 => ⟨41, by omega⟩ | 15 => ⟨42, by omega⟩ | 16 => ⟨44, by omega⟩ | 17 => ⟨48, by omega⟩ | 18 => ⟨49, by omega⟩ | 19 => ⟨50, by omega⟩ | 20 => ⟨53, by omega⟩ | 21 => ⟨120, by omega⟩ | 22 => ⟨121, by omega⟩ | 23 => ⟨123, by omega⟩ | 24 => ⟨125, by omega⟩ | 25 => ⟨132, by omega⟩ | 26 => ⟨134, by omega⟩ | 27 => ⟨151, by omega⟩ | 28 => ⟨156, by omega⟩ | 29 => ⟨161, by omega⟩ | 30 => ⟨241, by omega⟩ | 31 => ⟨364, by omega⟩ | _ => 0

private def canonCodes4 (i : Fin 31) : Fin 729 :=
  match i.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨4, by omega⟩ | 3 => ⟨5, by omega⟩ | 4 => ⟨8, by omega⟩ | 5 => ⟨13, by omega⟩ | 6 => ⟨14, by omega⟩ | 7 => ⟨17, by omega⟩ | 8 => ⟨26, by omega⟩ | 9 => ⟨31, by omega⟩ | 10 => ⟨36, by omega⟩ | 11 => ⟨37, by omega⟩ | 12 => ⟨39, by omega⟩ | 13 => ⟨40, by omega⟩ | 14 => ⟨41, by omega⟩ | 15 => ⟨42, by omega⟩ | 16 => ⟨44, by omega⟩ | 17 => ⟨48, by omega⟩ | 18 => ⟨49, by omega⟩ | 19 => ⟨50, by omega⟩ | 20 => ⟨53, by omega⟩ | 21 => ⟨120, by omega⟩ | 22 => ⟨121, by omega⟩ | 23 => ⟨123, by omega⟩ | 24 => ⟨125, by omega⟩ | 25 => ⟨132, by omega⟩ | 26 => ⟨134, by omega⟩ | 27 => ⟨151, by omega⟩ | 28 => ⟨161, by omega⟩ | 29 => ⟨241, by omega⟩ | 30 => ⟨364, by omega⟩ | _ => 0

private def canonRow3 (hi : ℕ) : List (ℕ × ℕ) :=
  match hi with
  | 0 => [(0, 0), (0, 1), (6, 1), (2, 1), (0, 2), (0, 3), (12, 1), (2, 3), (0, 4), (4, 1), (1, 2), (1, 3), (3, 2), (0, 5), (0, 6), (3, 3), (2, 6), (0, 7), (18, 1), (4, 3), (1, 4), (5, 3), (4, 6), (1, 7), (3, 4), (3, 7), (0, 8)]
  | 1 => [(8, 1), (6, 3), (6, 2), (12, 4), (0, 9), (6, 9), (14, 3), (0, 0), (8, 9), (0, 10), (0, 11), (7, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 0), (0, 16), (10, 10), (10, 15), (10, 12), (0, 17), (0, 18), (0, 19), (16, 17), (0, 0), (0, 20)]
  | 2 => [(14, 1), (6, 4), (8, 3), (12, 3), (2, 9), (0, 0), (12, 2), (12, 9), (14, 9), (2, 10), (2, 12), (2, 15), (2, 11), (2, 13), (0, 0), (13, 11), (2, 14), (2, 16), (16, 10), (2, 17), (10, 17), (16, 15), (2, 18), (0, 0), (16, 12), (2, 19), (2, 20)]
  | 3 => [(10, 1), (7, 3), (7, 2), (1, 10), (1, 11), (6, 11), (8, 10), (8, 15), (8, 12), (18, 4), (1, 9), (7, 9), (1, 12), (1, 13), (1, 14), (1, 17), (1, 18), (1, 19), (20, 3), (0, 0), (10, 9), (1, 15), (0, 0), (1, 16), (22, 17), (0, 0), (1, 20)]
  | 4 => [(9, 2), (6, 6), (6, 5), (6, 12), (6, 14), (6, 13), (8, 11), (0, 0), (8, 13), (7, 12), (7, 14), (7, 13), (0, 21), (0, 22), (6, 22), (0, 23), (0, 0), (0, 24), (10, 11), (0, 0), (10, 13), (1, 23), (0, 0), (1, 24), (0, 25), (0, 0), (0, 26)]
  | 5 => [(9, 3), (6, 7), (8, 6), (6, 15), (6, 16), (0, 0), (15, 11), (8, 16), (8, 14), (7, 17), (7, 19), (7, 18), (6, 23), (6, 24), (0, 0), (22, 25), (0, 27), (6, 27), (23, 15), (0, 0), (10, 18), (0, 28), (0, 0), (0, 0), (23, 23), (0, 0), (0, 29)]
  | 6 => [(20, 1), (7, 4), (10, 3), (4, 10), (4, 12), (4, 15), (17, 10), (4, 17), (8, 17), (18, 3), (4, 9), (0, 0), (4, 11), (4, 13), (0, 0), (22, 15), (4, 18), (0, 0), (18, 2), (18, 9), (20, 9), (19, 11), (4, 14), (4, 16), (22, 12), (4, 19), (4, 20)]
  | 7 => [(11, 3), (7, 7), (10, 6), (6, 17), (6, 19), (6, 18), (17, 15), (0, 0), (8, 18), (7, 15), (7, 16), (0, 0), (7, 23), (7, 24), (0, 0), (1, 28), (0, 0), (0, 0), (21, 11), (10, 16), (10, 14), (16, 25), (1, 27), (7, 27), (17, 23), (0, 0), (1, 29)]
  | 8 => [(9, 4), (6, 8), (9, 7), (17, 17), (6, 20), (0, 0), (17, 12), (8, 20), (8, 19), (23, 17), (7, 20), (0, 0), (6, 25), (6, 26), (0, 0), (22, 23), (6, 29), (0, 0), (23, 12), (10, 20), (10, 19), (16, 23), (7, 29), (0, 0), (16, 21), (0, 30), (6, 30)]
  | 9 => [(16, 1), (3, 10), (9, 10), (13, 3), (3, 11), (14, 15), (13, 2), (12, 11), (14, 12), (19, 4), (3, 12), (3, 17), (3, 9), (3, 13), (3, 18), (13, 9), (3, 14), (3, 19), (22, 3), (3, 15), (20, 17), (0, 0), (0, 0), (0, 0), (16, 9), (3, 16), (3, 20)]
  | 10 => [(15, 3), (12, 15), (9, 11), (12, 7), (12, 16), (14, 16), (14, 6), (0, 0), (14, 14), (13, 17), (12, 23), (20, 25), (13, 19), (12, 24), (2, 27), (13, 18), (0, 0), (12, 27), (21, 15), (2, 28), (21, 23), (0, 0), (0, 0), (0, 0), (16, 18), (0, 0), (2, 29)]
  | 11 => [(15, 2), (12, 12), (14, 11), (12, 6), (12, 14), (0, 0), (12, 5), (12, 13), (14, 13), (13, 12), (2, 21), (2, 23), (13, 14), (2, 22), (0, 0), (13, 13), (12, 22), (2, 24), (16, 11), (3, 23), (2, 25), (0, 0), (0, 0), (0, 0), (16, 13), (3, 24), (2, 26)]
  | 12 => [(21, 4), (9, 17), (9, 12), (15, 17), (18, 25), (14, 23), (15, 12), (8, 23), (8, 21), (18, 8), (18, 20), (20, 20), (19, 20), (18, 26), (18, 29), (22, 20), (19, 29), (4, 30), (21, 7), (0, 0), (20, 19), (0, 0), (0, 0), (0, 0), (22, 19), (0, 0), (18, 30)]
  | 13 => [(9, 9), (9, 18), (9, 13), (15, 19), (8, 27), (14, 24), (15, 14), (0, 0), (8, 22), (21, 20), (20, 29), (20, 26), (16, 30), (0, 31), (6, 31), (23, 29), (0, 0), (8, 31), (21, 16), (0, 0), (21, 24), (0, 0), (0, 0), (0, 0), (17, 27), (0, 0), (9, 31)]
  | 14 => [(15, 9), (9, 19), (9, 14), (15, 18), (14, 27), (0, 0), (15, 13), (8, 24), (14, 22), (23, 20), (10, 30), (21, 29), (22, 29), (2, 31), (0, 0), (22, 26), (12, 31), (14, 31), (23, 16), (0, 0), (11, 27), (0, 0), (0, 0), (0, 0), (23, 24), (0, 0), (15, 31)]
  | 15 => [(23, 3), (18, 17), (9, 15), (19, 15), (19, 23), (5, 28), (17, 11), (8, 25), (9, 23), (19, 7), (18, 19), (0, 0), (19, 16), (19, 24), (0, 0), (22, 16), (5, 27), (0, 0), (22, 6), (18, 18), (20, 18), (0, 0), (0, 0), (0, 0), (22, 14), (19, 27), (5, 29)]
  | 16 => [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  | 17 => [(17, 9), (9, 20), (9, 16), (17, 18), (8, 29), (0, 0), (17, 13), (8, 26), (9, 24), (23, 19), (20, 30), (0, 0), (16, 27), (3, 31), (0, 0), (22, 24), (13, 31), (0, 0), (23, 14), (11, 29), (21, 27), (0, 0), (0, 0), (0, 0), (16, 22), (16, 31), (17, 31)]
  | 18 => [(22, 1), (5, 10), (11, 10), (13, 4), (5, 12), (5, 17), (16, 3), (5, 15), (14, 17), (19, 3), (5, 11), (20, 15), (5, 9), (5, 13), (5, 18), (0, 0), (0, 0), (0, 0), (19, 2), (18, 11), (20, 12), (19, 9), (5, 14), (5, 19), (22, 9), (5, 16), (5, 20)]
  | 19 => [(15, 4), (11, 17), (11, 12), (12, 8), (12, 20), (14, 20), (15, 7), (0, 0), (14, 19), (21, 17), (12, 25), (20, 23), (13, 20), (12, 26), (12, 29), (0, 0), (0, 0), (0, 0), (21, 12), (10, 23), (10, 21), (16, 20), (13, 29), (2, 30), (16, 19), (0, 0), (12, 30)]
  | 20 => [(17, 3), (12, 17), (11, 15), (13, 7), (12, 19), (0, 0), (16, 6), (12, 18), (14, 18), (13, 15), (13, 23), (3, 28), (13, 16), (13, 24), (0, 0), (0, 0), (0, 0), (0, 0), (23, 11), (10, 25), (11, 23), (16, 16), (3, 27), (0, 0), (16, 14), (13, 27), (3, 29)]
  | 21 => [(21, 3), (18, 15), (11, 11), (19, 17), (18, 23), (14, 25), (15, 15), (4, 28), (15, 23), (18, 7), (18, 16), (20, 16), (19, 19), (18, 24), (4, 27), (0, 0), (0, 0), (0, 0), (20, 6), (0, 0), (20, 14), (19, 18), (0, 0), (18, 27), (22, 18), (0, 0), (4, 29)]
  | 22 => [(11, 9), (11, 18), (11, 13), (15, 20), (14, 29), (14, 26), (15, 16), (0, 0), (15, 24), (21, 19), (10, 27), (20, 24), (22, 30), (1, 31), (7, 31), (0, 0), (0, 0), (0, 0), (21, 14), (0, 0), (10, 22), (17, 29), (0, 0), (10, 31), (23, 27), (0, 0), (11, 31)]
  | 23 => [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  | 24 => [(21, 2), (18, 12), (20, 11), (19, 12), (4, 21), (4, 23), (22, 11), (5, 23), (4, 25), (18, 6), (18, 14), (0, 0), (19, 14), (4, 22), (0, 0), (0, 0), (0, 0), (0, 0), (18, 5), (18, 13), (20, 13), (19, 13), (18, 22), (4, 24), (22, 13), (5, 24), (4, 26)]
  | 25 => [(21, 9), (11, 19), (11, 14), (17, 20), (8, 30), (15, 29), (17, 16), (0, 0), (9, 27), (21, 18), (20, 27), (0, 0), (16, 29), (4, 31), (0, 0), (0, 0), (0, 0), (0, 0), (21, 13), (10, 24), (20, 22), (16, 26), (18, 31), (20, 31), (17, 24), (0, 0), (21, 31)]
  | 26 => [(23, 9), (11, 20), (11, 16), (17, 19), (14, 30), (0, 0), (17, 14), (9, 29), (15, 27), (23, 18), (10, 29), (0, 0), (22, 27), (5, 31), (0, 0), (0, 0), (0, 0), (0, 0), (23, 13), (10, 26), (11, 24), (16, 24), (19, 31), (0, 0), (22, 22), (22, 31), (23, 31)]
  | _ => []

private def canonPerm3 (c : Fin 729) : Fin 24 :=
  ⟨((canonRow3 (c.val / 27)).getD (c.val % 27) (0, 0)).1 % 24, by omega⟩

private def canonIdx3 (c : Fin 729) : Fin 32 :=
  ⟨((canonRow3 (c.val / 27)).getD (c.val % 27) (0, 0)).2 % 32, by omega⟩

private theorem canon3_spec_grid : ∀ hi lo : Fin 27,
    let c : Fin 729 := ⟨27 * hi.val + lo.val, by omega⟩
    isQFreeCode3 c = true → permCode (canonPerm3 c) c = canonCodes3 (canonIdx3 c) := by
  decide

private theorem canon3_spec (c : Fin 729) (h : isQFreeCode3 c = true) :
    permCode (canonPerm3 c) c = canonCodes3 (canonIdx3 c) := by
  have hlt := c.isLt
  have heq : (⟨27 * (c.val / 27) + c.val % 27, by omega⟩ : Fin 729) = c := by
    apply Fin.ext; dsimp only; omega
  have hg := canon3_spec_grid ⟨c.val / 27, by omega⟩ ⟨c.val % 27, by omega⟩
  dsimp only at hg
  rw [heq] at hg
  exact hg h

private def canonRow4 (hi : ℕ) : List (ℕ × ℕ) :=
  match hi with
  | 0 => [(0, 0), (0, 1), (6, 1), (2, 1), (0, 2), (0, 3), (12, 1), (2, 3), (0, 4), (4, 1), (1, 2), (1, 3), (3, 2), (0, 5), (0, 6), (3, 3), (2, 6), (0, 7), (18, 1), (4, 3), (1, 4), (5, 3), (4, 6), (1, 7), (3, 4), (3, 7), (0, 8)]
  | 1 => [(8, 1), (6, 3), (6, 2), (12, 4), (0, 9), (6, 9), (14, 3), (0, 0), (8, 9), (0, 10), (0, 11), (7, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 0), (0, 16), (10, 10), (10, 15), (10, 12), (0, 17), (0, 18), (0, 19), (16, 17), (0, 0), (0, 20)]
  | 2 => [(14, 1), (6, 4), (8, 3), (12, 3), (2, 9), (0, 0), (12, 2), (12, 9), (14, 9), (2, 10), (2, 12), (2, 15), (2, 11), (2, 13), (0, 0), (13, 11), (2, 14), (2, 16), (16, 10), (2, 17), (10, 17), (16, 15), (2, 18), (0, 0), (16, 12), (2, 19), (2, 20)]
  | 3 => [(10, 1), (7, 3), (7, 2), (1, 10), (1, 11), (6, 11), (8, 10), (8, 15), (8, 12), (18, 4), (1, 9), (7, 9), (1, 12), (1, 13), (1, 14), (1, 17), (1, 18), (1, 19), (20, 3), (0, 0), (10, 9), (1, 15), (0, 0), (1, 16), (22, 17), (0, 0), (1, 20)]
  | 4 => [(9, 2), (6, 6), (6, 5), (6, 12), (6, 14), (6, 13), (8, 11), (0, 0), (8, 13), (7, 12), (7, 14), (7, 13), (0, 21), (0, 22), (6, 22), (0, 23), (0, 0), (0, 24), (10, 11), (0, 0), (10, 13), (1, 23), (0, 0), (1, 24), (0, 25), (0, 0), (0, 26)]
  | 5 => [(9, 3), (6, 7), (8, 6), (6, 15), (6, 16), (0, 0), (15, 11), (8, 16), (8, 14), (7, 17), (7, 19), (7, 18), (6, 23), (6, 24), (0, 0), (22, 25), (0, 27), (6, 27), (23, 15), (0, 0), (10, 18), (0, 0), (0, 0), (0, 0), (23, 23), (0, 0), (0, 28)]
  | 6 => [(20, 1), (7, 4), (10, 3), (4, 10), (4, 12), (4, 15), (17, 10), (4, 17), (8, 17), (18, 3), (4, 9), (0, 0), (4, 11), (4, 13), (0, 0), (22, 15), (4, 18), (0, 0), (18, 2), (18, 9), (20, 9), (19, 11), (4, 14), (4, 16), (22, 12), (4, 19), (4, 20)]
  | 7 => [(11, 3), (7, 7), (10, 6), (6, 17), (6, 19), (6, 18), (17, 15), (0, 0), (8, 18), (7, 15), (7, 16), (0, 0), (7, 23), (7, 24), (0, 0), (0, 0), (0, 0), (0, 0), (21, 11), (10, 16), (10, 14), (16, 25), (1, 27), (7, 27), (17, 23), (0, 0), (1, 28)]
  | 8 => [(9, 4), (6, 8), (9, 7), (17, 17), (6, 20), (0, 0), (17, 12), (8, 20), (8, 19), (23, 17), (7, 20), (0, 0), (6, 25), (6, 26), (0, 0), (22, 23), (6, 28), (0, 0), (23, 12), (10, 20), (10, 19), (16, 23), (7, 28), (0, 0), (16, 21), (0, 29), (6, 29)]
  | 9 => [(16, 1), (3, 10), (9, 10), (13, 3), (3, 11), (14, 15), (13, 2), (12, 11), (14, 12), (19, 4), (3, 12), (3, 17), (3, 9), (3, 13), (3, 18), (13, 9), (3, 14), (3, 19), (22, 3), (3, 15), (20, 17), (0, 0), (0, 0), (0, 0), (16, 9), (3, 16), (3, 20)]
  | 10 => [(15, 3), (12, 15), (9, 11), (12, 7), (12, 16), (14, 16), (14, 6), (0, 0), (14, 14), (13, 17), (12, 23), (20, 25), (13, 19), (12, 24), (2, 27), (13, 18), (0, 0), (12, 27), (21, 15), (0, 0), (21, 23), (0, 0), (0, 0), (0, 0), (16, 18), (0, 0), (2, 28)]
  | 11 => [(15, 2), (12, 12), (14, 11), (12, 6), (12, 14), (0, 0), (12, 5), (12, 13), (14, 13), (13, 12), (2, 21), (2, 23), (13, 14), (2, 22), (0, 0), (13, 13), (12, 22), (2, 24), (16, 11), (3, 23), (2, 25), (0, 0), (0, 0), (0, 0), (16, 13), (3, 24), (2, 26)]
  | 12 => [(21, 4), (9, 17), (9, 12), (15, 17), (18, 25), (14, 23), (15, 12), (8, 23), (8, 21), (18, 8), (18, 20), (20, 20), (19, 20), (18, 26), (18, 28), (22, 20), (19, 28), (4, 29), (21, 7), (0, 0), (20, 19), (0, 0), (0, 0), (0, 0), (22, 19), (0, 0), (18, 29)]
  | 13 => [(9, 9), (9, 18), (9, 13), (15, 19), (8, 27), (14, 24), (15, 14), (0, 0), (8, 22), (21, 20), (20, 28), (20, 26), (16, 29), (0, 30), (6, 30), (23, 28), (0, 0), (8, 30), (21, 16), (0, 0), (21, 24), (0, 0), (0, 0), (0, 0), (17, 27), (0, 0), (9, 30)]
  | 14 => [(15, 9), (9, 19), (9, 14), (15, 18), (14, 27), (0, 0), (15, 13), (8, 24), (14, 22), (23, 20), (10, 29), (21, 28), (22, 28), (2, 30), (0, 0), (22, 26), (12, 30), (14, 30), (23, 16), (0, 0), (11, 27), (0, 0), (0, 0), (0, 0), (23, 24), (0, 0), (15, 30)]
  | 15 => [(23, 3), (18, 17), (9, 15), (19, 15), (19, 23), (0, 0), (17, 11), (8, 25), (9, 23), (19, 7), (18, 19), (0, 0), (19, 16), (19, 24), (0, 0), (22, 16), (5, 27), (0, 0), (22, 6), (18, 18), (20, 18), (0, 0), (0, 0), (0, 0), (22, 14), (19, 27), (5, 28)]
  | 16 => [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  | 17 => [(17, 9), (9, 20), (9, 16), (17, 18), (8, 28), (0, 0), (17, 13), (8, 26), (9, 24), (23, 19), (20, 29), (0, 0), (16, 27), (3, 30), (0, 0), (22, 24), (13, 30), (0, 0), (23, 14), (11, 28), (21, 27), (0, 0), (0, 0), (0, 0), (16, 22), (16, 30), (17, 30)]
  | 18 => [(22, 1), (5, 10), (11, 10), (13, 4), (5, 12), (5, 17), (16, 3), (5, 15), (14, 17), (19, 3), (5, 11), (20, 15), (5, 9), (5, 13), (5, 18), (0, 0), (0, 0), (0, 0), (19, 2), (18, 11), (20, 12), (19, 9), (5, 14), (5, 19), (22, 9), (5, 16), (5, 20)]
  | 19 => [(15, 4), (11, 17), (11, 12), (12, 8), (12, 20), (14, 20), (15, 7), (0, 0), (14, 19), (21, 17), (12, 25), (20, 23), (13, 20), (12, 26), (12, 28), (0, 0), (0, 0), (0, 0), (21, 12), (10, 23), (10, 21), (16, 20), (13, 28), (2, 29), (16, 19), (0, 0), (12, 29)]
  | 20 => [(17, 3), (12, 17), (11, 15), (13, 7), (12, 19), (0, 0), (16, 6), (12, 18), (14, 18), (13, 15), (13, 23), (0, 0), (13, 16), (13, 24), (0, 0), (0, 0), (0, 0), (0, 0), (23, 11), (10, 25), (11, 23), (16, 16), (3, 27), (0, 0), (16, 14), (13, 27), (3, 28)]
  | 21 => [(21, 3), (18, 15), (11, 11), (19, 17), (18, 23), (14, 25), (15, 15), (0, 0), (15, 23), (18, 7), (18, 16), (20, 16), (19, 19), (18, 24), (4, 27), (0, 0), (0, 0), (0, 0), (20, 6), (0, 0), (20, 14), (19, 18), (0, 0), (18, 27), (22, 18), (0, 0), (4, 28)]
  | 22 => [(11, 9), (11, 18), (11, 13), (15, 20), (14, 28), (14, 26), (15, 16), (0, 0), (15, 24), (21, 19), (10, 27), (20, 24), (22, 29), (1, 30), (7, 30), (0, 0), (0, 0), (0, 0), (21, 14), (0, 0), (10, 22), (17, 28), (0, 0), (10, 30), (23, 27), (0, 0), (11, 30)]
  | 23 => [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  | 24 => [(21, 2), (18, 12), (20, 11), (19, 12), (4, 21), (4, 23), (22, 11), (5, 23), (4, 25), (18, 6), (18, 14), (0, 0), (19, 14), (4, 22), (0, 0), (0, 0), (0, 0), (0, 0), (18, 5), (18, 13), (20, 13), (19, 13), (18, 22), (4, 24), (22, 13), (5, 24), (4, 26)]
  | 25 => [(21, 9), (11, 19), (11, 14), (17, 20), (8, 29), (15, 28), (17, 16), (0, 0), (9, 27), (21, 18), (20, 27), (0, 0), (16, 28), (4, 30), (0, 0), (0, 0), (0, 0), (0, 0), (21, 13), (10, 24), (20, 22), (16, 26), (18, 30), (20, 30), (17, 24), (0, 0), (21, 30)]
  | 26 => [(23, 9), (11, 20), (11, 16), (17, 19), (14, 29), (0, 0), (17, 14), (9, 28), (15, 27), (23, 18), (10, 28), (0, 0), (22, 27), (5, 30), (0, 0), (0, 0), (0, 0), (0, 0), (23, 13), (10, 26), (11, 24), (16, 24), (19, 30), (0, 0), (22, 22), (22, 30), (23, 30)]
  | _ => []

private def canonPerm4 (c : Fin 729) : Fin 24 :=
  ⟨((canonRow4 (c.val / 27)).getD (c.val % 27) (0, 0)).1 % 24, by omega⟩

private def canonIdx4 (c : Fin 729) : Fin 31 :=
  ⟨((canonRow4 (c.val / 27)).getD (c.val % 27) (0, 0)).2 % 31, by omega⟩

private theorem canon4_spec_grid : ∀ hi lo : Fin 27,
    let c : Fin 729 := ⟨27 * hi.val + lo.val, by omega⟩
    isQFreeCode4 c = true → permCode (canonPerm4 c) c = canonCodes4 (canonIdx4 c) := by
  decide

private theorem canon4_spec (c : Fin 729) (h : isQFreeCode4 c = true) :
    permCode (canonPerm4 c) c = canonCodes4 (canonIdx4 c) := by
  have hlt := c.isLt
  have heq : (⟨27 * (c.val / 27) + c.val % 27, by omega⟩ : Fin 729) = c := by
    apply Fin.ext; dsimp only; omega
  have hg := canon4_spec_grid ⟨c.val / 27, by omega⟩ ⟨c.val % 27, by omega⟩
  dsimp only at hg
  rw [heq] at hg
  exact hg h

/-! ### Section 5: Universal Pure-`ℤ` 4-Vertex Flag Algebra SOS Engine -/

private inductive ObjKind where
  | t2
  | eAR
  | var
  | e3

private def idx9 (a b : Fin 3) : Fin 9 := ⟨3 * a.val + b.val, by omega⟩
private def idx27 (a b c : Fin 3) : Fin 27 := ⟨9 * a.val + 3 * b.val + c.val, by omega⟩

private def dot9 (a b : Fin 9 → ℤ) : ℤ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 +
  a 5 * b 5 + a 6 * b 6 + a 7 * b 7 + a 8 * b 8

private def dot3 (a b : Fin 3 → ℤ) : ℤ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

private theorem dot9_eq_sum (a b : Fin 9 → ℤ) : dot9 a b = ∑ k : Fin 9, a k * b k := by
  have h : (∑ k : Fin 9, a k * b k) =
      a 0 * b 0 + (a 1 * b 1 + (a 2 * b 2 + (a 3 * b 3 + (a 4 * b 4 +
      (a 5 * b 5 + (a 6 * b 6 + (a 7 * b 7 + a 8 * b 8))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  rw [h, dot9]; ring

private theorem dot3_eq_sum (a b : Fin 3 → ℤ) : dot3 a b = ∑ k : Fin 3, a k * b k := by
  simp only [dot3, Fin.sum_univ_three]

private structure Flag4Cert where
  q : ℕ
  kind : ObjKind
  S : ℤ
  sm : ℤ
  alphaS : ℤ
  beta_q : ℤ
  y_q : Fin 27 → ℤ
  U0 : Fin 9 → Fin 9 → ℤ
  U1 : Fin 9 → Fin 9 → ℤ
  U2 : Fin 3 → Fin 3 → ℤ
  Q0 : Fin 9 → Fin 9 → ℤ
  Q1 : Fin 9 → Fin 9 → ℤ
  Q2 : Fin 3 → Fin 3 → ℤ
  M0S : ℤ
  M1S : ℤ
  M2S : ℤ
  linPenS : ℤ
  edgePenS : ℤ

private def objCode (kind : ObjKind) (q : ℕ) (S : ℤ) (c : Fin 729) : ℤ :=
  let t01 := getT01 c
  let t02 := getT02 c
  let t12 := getT12 c
  match kind with
  | .t2 => if t01 == 1 && t02 == 1 && t12 == 1 then (q : ℤ) * q * S else 0
  | .eAR => if t01 == 2 && t12 == 1 && t02 == 0 then -((q : ℤ) * q * S) else 0
  | .var => if t01 == 2 && t02 == 2 then S - (q : ℤ) * q * S else S
  | .e3 => if t01 == 0 && t02 == 0 && t12 == 0 then S else 0

private def rhsCode (cert : Flag4Cert) (c : Fin 729) : ℤ :=
  let t01 := getT01 c
  let t02 := getT02 c
  let t03 := getT03 c
  let t12 := getT12 c
  let t13 := getT13 c
  cert.alphaS
  + cert.beta_q * ((if t01 == 1 then (cert.q : ℤ) else 0) - 1)
  + cert.y_q (idx27 t01 t02 t12) * ((if t03 == 1 then (cert.q : ℤ) else 0) - 1)
  + (if t01 == 0 then cert.Q0 (idx9 t02 t12) (idx9 t03 t13) else 0)
  + (if t01 == 1 then cert.Q1 (idx9 t02 t12) (idx9 t03 t13) else 0)
  + cert.Q2 t01 t02

private def rawSlackCode (cert : Flag4Cert) (c : Fin 729) : ℤ :=
  objCode cert.kind cert.q cert.S c - rhsCode cert c

private def symmSlackCode (cert : Flag4Cert) (c : Fin 729) : ℤ :=
  sum24 (fun p => rawSlackCode cert (permCode p c))

private theorem sum_offdiag_gram_lower {ι : Type*} [Fintype ι] (U : Finset ℕ)
    (idx : ℕ → ι) (M : ι → ι → ℤ) (sm : ℤ) (hsm : 0 ≤ sm) (B : ℤ)
    (hdiag : ∀ i : ι, sm * (∑ k : ι, M i k * M i k) ≤ B) :
    -(U.card : ℤ) * B ≤
      ∑ w ∈ U, ∑ z ∈ U.erase w, sm * (∑ k : ι, M (idx w) k * M (idx z) k) := by
  have hsplit :
      (∑ w ∈ U, sm * (∑ k : ι, M (idx w) k * M (idx w) k)) +
      (∑ w ∈ U, ∑ z ∈ U.erase w, sm * (∑ k : ι, M (idx w) k * M (idx z) k)) =
      ∑ w ∈ U, ∑ z ∈ U, sm * (∑ k : ι, M (idx w) k * M (idx z) k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w hw =>
      Finset.add_sum_erase U (fun z => sm * (∑ k : ι, M (idx w) k * M (idx z) k)) hw
  have hgram_nonneg : 0 ≤ ∑ w ∈ U, ∑ z ∈ U, sm * (∑ k : ι, M (idx w) k * M (idx z) k) := by
    have hrw :
        (∑ w ∈ U, ∑ z ∈ U, sm * (∑ k : ι, M (idx w) k * M (idx z) k)) =
        sm * ∑ k : ι, (∑ w ∈ U, M (idx w) k) * (∑ z ∈ U, M (idx z) k) := by
      have hpull : (∑ w ∈ U, ∑ z ∈ U, sm * (∑ k : ι, M (idx w) k * M (idx z) k)) =
          sm * (∑ w ∈ U, ∑ z ∈ U, ∑ k : ι, M (idx w) k * M (idx z) k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum U _ sm).symm
      rw [hpull]
      congr 1
      calc (∑ w ∈ U, ∑ z ∈ U, ∑ k : ι, M (idx w) k * M (idx z) k)
          = ∑ w ∈ U, ∑ k : ι, ∑ z ∈ U, M (idx w) k * M (idx z) k :=
            Finset.sum_congr rfl fun w _ => Finset.sum_comm
        _ = ∑ k : ι, ∑ w ∈ U, ∑ z ∈ U, M (idx w) k * M (idx z) k := Finset.sum_comm
        _ = ∑ k : ι, (∑ w ∈ U, M (idx w) k) * (∑ z ∈ U, M (idx z) k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum U _ (M (idx w) k)).symm
    rw [hrw]
    exact mul_nonneg hsm (Finset.sum_nonneg fun k _ => mul_self_nonneg _)
  have hdiag_le : (∑ w ∈ U, sm * (∑ k : ι, M (idx w) k * M (idx w) k)) ≤ (U.card : ℤ) * B := by
    calc ∑ w ∈ U, sm * (∑ k : ι, M (idx w) k * M (idx w) k)
        ≤ ∑ _w ∈ U, B := Finset.sum_le_sum fun w _ => hdiag (idx w)
      _ = (U.card : ℤ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

private theorem sum4Z_edge_lower {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (beta_q edgePenS : ℤ)
    (hpen : -(edgePenS) ≤ beta_q * ((q : ℤ) - 1)) (hpen0 : 0 ≤ edgePenS) :
    -((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * edgePenS) ≤
      sum4Z V (fun u v _ _ => beta_q * ((if trit D u v == 1 then (q : ℤ) else 0) - 1)) := by
  have hn4 : 4 ≤ V.card := by
    have : 3 * 1 ≤ q * (s - 1) := Nat.mul_le_mul hq (by omega)
    omega
  have hinner : ∀ u ∈ V, ∀ v ∈ V.erase u,
      ∑ w ∈ (V.erase u).erase v, ∑ _z ∈ ((V.erase u).erase v).erase w,
        beta_q * ((if trit D u v == 1 then (q : ℤ) else 0) - 1) =
        ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) *
          (beta_q * ((if D u v = true then (q : ℤ) else 0) - 1)) := by
    intro u hu v hv
    have htr : (if trit D u v == 1 then (q : ℤ) else 0) = (if D u v = true then (q : ℤ) else 0) := by
      by_cases huv : D u v = true
      · have h1 : trit D u v = 1 := trit_eq_one_iff.mpr huv
        simp [huv, h1]
      · have hne : trit D u v ≠ 1 := fun h => huv (trit_eq_one_iff.mp h)
        have hbeq : (trit D u v == 1) = false := beq_false_of_ne hne
        simp [huv, hbeq]
    rw [htr]
    have h3 : ∀ w ∈ (V.erase u).erase v,
        ∑ _z ∈ ((V.erase u).erase v).erase w,
          beta_q * ((if D u v = true then (q : ℤ) else 0) - 1) =
        ((V.card : ℤ) - 3) * (beta_q * ((if D u v = true then (q : ℤ) else 0) - 1)) := by
      intro w hw
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (((V.erase u).erase v).erase w).card = V.card - 3 := by
        rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
      rw [hcard]; have : ((V.card - 3 : ℕ) : ℤ) = (V.card : ℤ) - 3 := by omega
      rw [this]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((V.erase u).erase v).card = V.card - 2 := by
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
    rw [hcard]; have : ((V.card - 2 : ℕ) : ℤ) = (V.card : ℤ) - 2 := by omega
    rw [this]; ring
  have hvsum : ∀ u ∈ V,
      ∑ v ∈ V.erase u, ((if D u v = true then (q : ℤ) else 0) - 1) = (q : ℤ) - 1 := by
    intro u hu
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hflt : (V.erase u).filter (fun v => D u v = true) = outN D V u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase, mem_outN]
      constructor
      · rintro ⟨⟨_, hvV⟩, huv⟩; exact ⟨hvV, huv⟩
      · rintro ⟨hvV, huv⟩
        exact ⟨⟨fun h => loopfree free (by omega) hu (h ▸ huv), hvV⟩, huv⟩
    rw [hflt, reg u hu, Finset.card_erase_of_mem hu]
    have hordZ : (V.card : ℤ) = (q : ℤ) * ((s : ℤ) - 1) + 2 := by
      rw [order]; push_cast [Nat.cast_sub (by omega : 1 ≤ s)]; ring
    have hq_cast : ((V.card - 1 : ℕ) : ℤ) = (q : ℤ) * ((s : ℤ) - 1) + 1 := by omega
    rw [hq_cast]; ring
  have heq : sum4Z V (fun u v _ _ => beta_q * ((if trit D u v == 1 then (q : ℤ) else 0) - 1)) =
      (V.card : ℤ) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) * (beta_q * ((q : ℤ) - 1)) := by
    unfold sum4Z
    have hstep1 : ∀ u ∈ V,
        ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v, ∑ _z ∈ ((V.erase u).erase v).erase w,
          beta_q * ((if trit D u v == 1 then (q : ℤ) else 0) - 1) =
        ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) * (beta_q * ((q : ℤ) - 1)) := by
      intro u hu
      rw [Finset.sum_congr rfl (hinner u hu)]
      have hpull : ∀ v ∈ V.erase u,
          ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) *
            (beta_q * ((if D u v = true then (q : ℤ) else 0) - 1)) =
          (((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) * beta_q) *
            ((if D u v = true then (q : ℤ) else 0) - 1) := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum, hvsum u hu]
      ring
    rw [Finset.sum_congr rfl hstep1, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [heq]
  have h1 : -edgePenS ≤ beta_q * ((q : ℤ) - 1) := hpen
  have h2 : (V.card : ℤ) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) * (-edgePenS) ≤
      (V.card : ℤ) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) * (beta_q * ((q : ℤ) - 1)) := by
    have h0a : (0 : ℤ) ≤ (V.card : ℤ) := by omega
    have h0b : (0 : ℤ) ≤ (V.card : ℤ) - 2 := by omega
    have h0c : (0 : ℤ) ≤ (V.card : ℤ) - 3 := by omega
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hdiff : (V.card : ℤ) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) * (-edgePenS) -
      (-((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * edgePenS)) =
      2 * (V.card : ℤ) * ((V.card : ℤ) - 2) * edgePenS := by ring
  have hnn : (0 : ℤ) ≤ 2 * (V.card : ℤ) * ((V.card : ℤ) - 2) * edgePenS := by
    have h0a : (0 : ℤ) ≤ (V.card : ℤ) := by omega
    have h0b : (0 : ℤ) ≤ (V.card : ℤ) - 2 := by omega
    positivity
  linarith

private theorem sum4Z_lin_lower {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (y_q : Fin 27 → ℤ) (linPenS : ℤ)
    (hlin : ∀ t01 t02 t12 : Fin 3, hasTriTrit t01 t02 t12 = false →
      -linPenS ≤ y_q (idx27 t01 t02 t12) *
        ((q : ℤ) + 1 - (q : ℤ) * ((if t01 == 1 then 1 else 0) + (if t02 == 1 then 1 else 0)))) :
    -((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * linPenS) ≤
      sum4Z V (fun u v w z =>
        y_q (idx27 (trit D u v) (trit D u w) (trit D v w)) *
          ((if trit D u z == 1 then (q : ℤ) else 0) - 1)) := by
  have hn4 : 4 ≤ V.card := by
    have : 3 * 1 ≤ q * (s - 1) := Nat.mul_le_mul hq (by omega)
    omega
  have hzsum : ∀ u ∈ V, ∀ v ∈ V.erase u, ∀ w ∈ (V.erase u).erase v,
      ∑ z ∈ ((V.erase u).erase v).erase w,
        y_q (idx27 (trit D u v) (trit D u w) (trit D v w)) *
          ((if trit D u z == 1 then (q : ℤ) else 0) - 1) ≥ -linPenS := by
    intro u hu v hv w hw
    have hvV : v ∈ V := (Finset.mem_erase.mp hv).2
    have hwV : w ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    rw [← Finset.mul_sum]
    have htr : ∀ z ∈ ((V.erase u).erase v).erase w,
        ((if trit D u z == 1 then (q : ℤ) else 0) - 1) =
        ((if D u z = true then (q : ℤ) else 0) - 1) := by
      intro z _
      by_cases huz : D u z = true
      · have h1 : trit D u z = 1 := trit_eq_one_iff.mpr huz
        simp [huz, h1]
      · have hne : trit D u z ≠ 1 := fun h => huz (trit_eq_one_iff.mp h)
        have hbeq : (trit D u z == 1) = false := beq_false_of_ne hne
        simp [huz, hbeq]
    rw [Finset.sum_congr rfl htr, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hflt : (((V.erase u).erase v).erase w).filter (fun z => D u z = true) =
        ((outN D V u).erase v).erase w := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, mem_outN]
      constructor
      · rintro ⟨⟨hzw, hzv, _, hzV⟩, huz⟩; exact ⟨hzw, hzv, hzV, huz⟩
      · rintro ⟨hzw, hzv, hzV, huz⟩
        exact ⟨⟨hzw, hzv, fun h => loopfree free (by omega) hu (h ▸ huz), hzV⟩, huz⟩
    rw [hflt]
    have hcard_out : ((((outN D V u).erase v).erase w).card : ℤ) =
        (s : ℤ) - (if trit D u v == 1 then 1 else 0) - (if trit D u w == 1 then 1 else 0) := by
      have hcardV : (outN D V u).card = s := reg u hu
      have hmemv : v ∈ outN D V u ↔ D u v = true := by simp [mem_outN, hvV]
      have hmemw : w ∈ (outN D V u).erase v ↔ D u w = true := by simp [mem_outN, hwV, hwv]
      have htv : (trit D u v == 1) = decide (D u v = true) := by
        by_cases h : D u v = true
        · have h1 : trit D u v = 1 := trit_eq_one_iff.mpr h; simp [h, h1]
        · have hne : trit D u v ≠ 1 := fun hx => h (trit_eq_one_iff.mp hx)
          simp [h, beq_false_of_ne hne]
      have htw : (trit D u w == 1) = decide (D u w = true) := by
        by_cases h : D u w = true
        · have h1 : trit D u w = 1 := trit_eq_one_iff.mpr h; simp [h, h1]
        · have hne : trit D u w ≠ 1 := fun hx => h (trit_eq_one_iff.mp hx)
          simp [h, beq_false_of_ne hne]
      rw [htv, htw]
      by_cases hdv : D u v = true <;> by_cases hdw : D u w = true
      · have h1 : v ∈ outN D V u := hmemv.mpr hdv
        have h2 : w ∈ (outN D V u).erase v := hmemw.mpr hdw
        have hpos1 : 1 ≤ (outN D V u).card := Finset.card_pos.mpr ⟨v, h1⟩
        have hpos2 : 1 ≤ ((outN D V u).erase v).card := Finset.card_pos.mpr ⟨w, h2⟩
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]
        simp only [hdv, hdw, decide_true, ↓reduceIte]; omega
      · have h1 : v ∈ outN D V u := hmemv.mpr hdv
        have h2 : w ∉ (outN D V u).erase v := fun hx => hdw (hmemw.mp hx)
        have hpos1 : 1 ≤ (outN D V u).card := Finset.card_pos.mpr ⟨v, h1⟩
        rw [Finset.erase_eq_of_notMem h2, Finset.card_erase_of_mem h1]
        simp only [hdv, hdw, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]; omega
      · have h1 : v ∉ outN D V u := fun hx => hdv (hmemv.mp hx)
        have h2 : w ∈ (outN D V u).erase v := hmemw.mpr hdw
        have hpos2 : 1 ≤ ((outN D V u).erase v).card := Finset.card_pos.mpr ⟨w, h2⟩
        rw [Finset.card_erase_of_mem h2, Finset.erase_eq_of_notMem h1]
        simp only [hdv, hdw, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]; omega
      · have h1 : v ∉ outN D V u := fun hx => hdv (hmemv.mp hx)
        have h2 : w ∉ (outN D V u).erase v := fun hx => hdw (hmemw.mp hx)
        rw [Finset.erase_eq_of_notMem h2, Finset.erase_eq_of_notMem h1]
        simp only [hdv, hdw, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    have hcard_u3 : ((((V.erase u).erase v).erase w).card : ℤ) = (V.card : ℤ) - 3 := by
      have hcard : (((V.erase u).erase v).erase w).card = V.card - 3 := by
        rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
      rw [hcard]; omega
    rw [hcard_out, hcard_u3]
    have hval : ((s : ℤ) - (if trit D u v == 1 then 1 else 0) - (if trit D u w == 1 then 1 else 0)) * (q : ℤ) -
        ((V.card : ℤ) - 3) =
        (q : ℤ) + 1 - (q : ℤ) * ((if trit D u v == 1 then 1 else 0) + (if trit D u w == 1 then 1 else 0)) := by
      have hord : (V.card : ℤ) = (q : ℤ) * ((s : ℤ) - 1) + 2 := by
        rw [order]; push_cast [Nat.cast_sub (by omega : 1 ≤ s)]; ring
      rw [hord]; ring
    rw [hval]
    exact hlin (trit D u v) (trit D u w) (trit D v w) (not_hasTriTrit_of_qfree hq free hu hvV hwV)
  have htriple :
      ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ _w ∈ (V.erase u).erase v, (-linPenS) =
        -((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * linPenS) := by
    have h2 : ∀ u ∈ V, ∀ v ∈ V.erase u,
        ∑ _w ∈ (V.erase u).erase v, (-linPenS) = ((V.card : ℤ) - 2) * (-linPenS) := by
      intro u hu v hv
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((V.erase u).erase v).card = V.card - 2 := by
        rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
      rw [hcard]; have : ((V.card - 2 : ℕ) : ℤ) = (V.card : ℤ) - 2 := by omega
      rw [this]
    have h1 : ∀ u ∈ V,
        ∑ v ∈ V.erase u, ∑ _w ∈ (V.erase u).erase v, (-linPenS) =
          ((V.card : ℤ) - 1) * (((V.card : ℤ) - 2) * (-linPenS)) := by
      intro u hu
      rw [Finset.sum_congr rfl (h2 u hu), Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hu]
      have : ((V.card - 1 : ℕ) : ℤ) = (V.card : ℤ) - 1 := by omega
      rw [this]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [← htriple]
  unfold sum4Z
  exact Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv =>
    Finset.sum_le_sum fun w hw => hzsum u hu v hv w hw

private theorem sum4Z_sos2_lower {D : CH.Digraph} {V : Finset ℕ} (hn4 : 4 ≤ V.card)
    (tag : Fin 3) (U : Fin 9 → Fin 9 → ℤ) (Q : Fin 9 → Fin 9 → ℤ) (sm B : ℤ)
    (hsm : 0 ≤ sm) (hB0 : 0 ≤ B)
    (hQ : ∀ i j : Fin 9, Q i j = sm * dot9 (U i) (U j))
    (hdiag : ∀ i : Fin 9, Q i i ≤ B) :
    -((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * B) ≤
      sum4Z V (fun u v w z =>
        if trit D u v == tag then Q (idx9 (trit D u w) (trit D v w)) (idx9 (trit D u z) (trit D v z))
        else 0) := by
  have hQsum : ∀ i j : Fin 9, Q i j = sm * ∑ k : Fin 9, U i k * U j k := fun i j => by
    rw [hQ i j, dot9_eq_sum]
  have hdiag' : ∀ i : Fin 9, sm * (∑ k : Fin 9, U i k * U i k) ≤ B := fun i => by
    rw [← hQsum i i]; exact hdiag i
  have huv : ∀ u ∈ V, ∀ v ∈ V.erase u,
      -(((V.card : ℤ) - 2) * B) ≤
        ∑ w ∈ (V.erase u).erase v, ∑ z ∈ ((V.erase u).erase v).erase w,
          if trit D u v == tag then
            Q (idx9 (trit D u w) (trit D v w)) (idx9 (trit D u z) (trit D v z))
          else 0 := by
    intro u hu v hv
    by_cases ht : (trit D u v == tag) = true
    · simp only [ht, ↓reduceIte]
      have hcard : (((V.erase u).erase v).card : ℤ) = (V.card : ℤ) - 2 := by
        have hc : ((V.erase u).erase v).card = V.card - 2 := by
          rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
        rw [hc]; omega
      have hlow := sum_offdiag_gram_lower ((V.erase u).erase v)
        (fun w => idx9 (trit D u w) (trit D v w)) U sm hsm B hdiag'
      rw [hcard] at hlow
      have hcongr :
          ∑ w ∈ (V.erase u).erase v, ∑ z ∈ ((V.erase u).erase v).erase w,
            Q (idx9 (trit D u w) (trit D v w)) (idx9 (trit D u z) (trit D v z)) =
          ∑ w ∈ (V.erase u).erase v, ∑ z ∈ ((V.erase u).erase v).erase w,
            sm * ∑ k : Fin 9, U (idx9 (trit D u w) (trit D v w)) k * U (idx9 (trit D u z) (trit D v z)) k :=
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => hQsum _ _
      rw [hcongr]
      linarith
    · have htf : (trit D u v == tag) = false := by cases h0 : (trit D u v == tag) <;> simp_all
      simp only [htf, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
      nlinarith
  have hsum_const :
      ∑ u ∈ V, ∑ _v ∈ V.erase u, -(((V.card : ℤ) - 2) * B) =
        -((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * B) := by
    have h1 : ∀ u ∈ V,
        ∑ _v ∈ V.erase u, -(((V.card : ℤ) - 2) * B) =
          ((V.card : ℤ) - 1) * -(((V.card : ℤ) - 2) * B) := by
      intro u hu
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hu]
      have : ((V.card - 1 : ℕ) : ℤ) = (V.card : ℤ) - 1 := by omega
      rw [this]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
  rw [← hsum_const]
  unfold sum4Z
  exact Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => huv u hu v hv

private theorem sum4Z_sos1_lower {D : CH.Digraph} {V : Finset ℕ} (hn4 : 4 ≤ V.card)
    (U : Fin 3 → Fin 3 → ℤ) (Q : Fin 3 → Fin 3 → ℤ) (sm B : ℤ)
    (hsm : 0 ≤ sm) (hB0 : 0 ≤ B)
    (hQ : ∀ i j : Fin 3, Q i j = sm * dot3 (U i) (U j))
    (hdiag : ∀ i : Fin 3, Q i i ≤ B) :
    -((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * B) ≤
      sum4Z V (fun u v w _ => Q (trit D u v) (trit D u w)) := by
  have hQsum : ∀ i j : Fin 3, Q i j = sm * ∑ k : Fin 3, U i k * U j k := fun i j => by
    rw [hQ i j, dot3_eq_sum]
  have hdiag' : ∀ i : Fin 3, sm * (∑ k : Fin 3, U i k * U i k) ≤ B := fun i => by
    rw [← hQsum i i]; exact hdiag i
  have hu_low : ∀ u ∈ V,
      -(((V.card : ℤ) - 1) * ((V.card : ℤ) - 3) * B) ≤
        ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v, ∑ _z ∈ ((V.erase u).erase v).erase w,
          Q (trit D u v) (trit D u w) := by
    intro u hu
    have hz : ∀ v ∈ V.erase u, ∀ w ∈ (V.erase u).erase v,
        ∑ _z ∈ ((V.erase u).erase v).erase w, Q (trit D u v) (trit D u w) =
          ((V.card : ℤ) - 3) * Q (trit D u v) (trit D u w) := by
      intro v hv w hw
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (((V.erase u).erase v).erase w).card = V.card - 3 := by
        rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
      rw [hc]; have : ((V.card - 3 : ℕ) : ℤ) = (V.card : ℤ) - 3 := by omega
      rw [this]
    have hpull :
        ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v, ∑ _z ∈ ((V.erase u).erase v).erase w,
          Q (trit D u v) (trit D u w) =
        ((V.card : ℤ) - 3) * ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
          sm * ∑ k : Fin 3, U (trit D u v) k * U (trit D u w) k := by
      have h1 : ∀ v ∈ V.erase u,
          ∑ w ∈ (V.erase u).erase v, ∑ _z ∈ ((V.erase u).erase v).erase w, Q (trit D u v) (trit D u w) =
          ((V.card : ℤ) - 3) * ∑ w ∈ (V.erase u).erase v,
            sm * ∑ k : Fin 3, U (trit D u v) k * U (trit D u w) k := by
        intro v hv
        rw [Finset.sum_congr rfl fun w hw => by rw [hz v hv w hw, hQsum]]
        rw [← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    rw [hpull]
    have hlow := sum_offdiag_gram_lower (V.erase u) (fun v => trit D u v) U sm hsm B hdiag'
    have hcard : ((V.erase u).card : ℤ) = (V.card : ℤ) - 1 := by
      rw [Finset.card_erase_of_mem hu]; omega
    rw [hcard] at hlow
    have hpos3 : 0 ≤ (V.card : ℤ) - 3 := by omega
    have hmul := mul_le_mul_of_nonneg_left hlow hpos3
    linarith
  have hsum_all :
      -((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 3) * B) ≤
        sum4Z V (fun u v w _ => Q (trit D u v) (trit D u w)) := by
    have hc : ∑ _u ∈ V, -(((V.card : ℤ) - 1) * ((V.card : ℤ) - 3) * B) =
        -((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 3) * B) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [← hc]
    unfold sum4Z
    exact Finset.sum_le_sum hu_low
  have hle : -((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * B) ≤
      -((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 3) * B) := by
    have hdiff : -((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 3) * B) -
        (-((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * B)) =
        (V.card : ℤ) * ((V.card : ℤ) - 1) * B := by ring
    have hnn : (0 : ℤ) ≤ (V.card : ℤ) * ((V.card : ℤ) - 1) * B := by
      have h0a : (0 : ℤ) ≤ (V.card : ℤ) := by omega
      have h0b : (0 : ℤ) ≤ (V.card : ℤ) - 1 := by omega
      positivity
    linarith
  linarith

/-- **Universal Pure-`ℤ` Flag-4 Master Theorem** (works for BOTH `q = 3` and `q = 4`):
If `cert` satisfies the finite `decide`-verifiable Gram, diagonal, linear-penalty, and canonical-code
nonnegativity checks, then on EVERY tight-regular Factor 3a host (`V.card = q * (s - 1) + 2`,
`OutEq s D V`, `QFree D V q`, `2 ≤ s`),
`n * (n - 1) * (n - 2) * ((n - 3) * alphaS - CS) ≤ sum4Z V (objCode ...)`. -/
private theorem flag4_master_int {D : CH.Digraph} {V : Finset ℕ} {s : ℕ} (cert : Flag4Cert)
    (hq3 : 3 ≤ cert.q) (hs : 2 ≤ s) (free : QFree D V cert.q) (reg : OutEq s D V)
    (order : V.card = cert.q * (s - 1) + 2)
    (hsm : 0 ≤ cert.sm) (hM0 : 0 ≤ cert.M0S) (hM1 : 0 ≤ cert.M1S) (hM2 : 0 ≤ cert.M2S)
    (hEdge0 : 0 ≤ cert.edgePenS)
    (hEdge : -cert.edgePenS ≤ cert.beta_q * ((cert.q : ℤ) - 1))
    (hQ0 : ∀ i j : Fin 9, cert.Q0 i j = cert.sm * dot9 (cert.U0 i) (cert.U0 j))
    (hQ1 : ∀ i j : Fin 9, cert.Q1 i j = cert.sm * dot9 (cert.U1 i) (cert.U1 j))
    (hQ2 : ∀ i j : Fin 3, cert.Q2 i j = cert.sm * dot3 (cert.U2 i) (cert.U2 j))
    (hD0 : ∀ i : Fin 9, cert.Q0 i i ≤ cert.M0S)
    (hD1 : ∀ i : Fin 9, cert.Q1 i i ≤ cert.M1S)
    (hD2 : ∀ i : Fin 3, cert.Q2 i i ≤ cert.M2S)
    (hLin : ∀ t01 t02 t12 : Fin 3, hasTriTrit t01 t02 t12 = false →
      -cert.linPenS ≤ cert.y_q (idx27 t01 t02 t12) *
        ((cert.q : ℤ) + 1 - (cert.q : ℤ) * ((if t01 == 1 then 1 else 0) + (if t02 == 1 then 1 else 0))))
    (hSlack : ∀ u ∈ V, ∀ v ∈ V.erase u, ∀ w ∈ (V.erase u).erase v,
      ∀ z ∈ ((V.erase u).erase v).erase w, 0 ≤ symmSlackCode cert (code4 D u v w z)) :
    (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (((V.card : ℤ) - 3) * cert.alphaS -
        (cert.M0S + cert.M1S + cert.M2S + cert.linPenS + cert.edgePenS)) ≤
      sum4Z V (fun u v w z => objCode cert.kind cert.q cert.S (code4 D u v w z)) := by
  have hn4 : 4 ≤ V.card := by
    have : 3 * 1 ≤ cert.q * (s - 1) := Nat.mul_le_mul hq3 (by omega)
    omega
  -- 1. `0 ≤ sum4Z V (rawSlackCode cert ∘ code4 D)` via `S_4` symmetrization!
  have hsymm_eq : ∀ u ∈ V, ∀ v ∈ V.erase u, ∀ w ∈ (V.erase u).erase v,
      ∀ z ∈ ((V.erase u).erase v).erase w,
      symm24 (fun a b c d => rawSlackCode cert (code4 D a b c d)) u v w z =
        symmSlackCode cert (code4 D u v w z) := by
    intro u hu v hv w hw z hz
    have hvV : v ∈ V := (Finset.mem_erase.mp hv).2
    have hwV : w ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    have hzV : z ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2
    unfold symm24 symmSlackCode
    rw [sum24_eq_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only
    rw [code4_applyP (by omega) free hu hvV hwV hzV p]
  have h24nonneg : 0 ≤ 24 * sum4Z V (fun u v w z => rawSlackCode cert (code4 D u v w z)) := by
    rw [← sum4Z_symm24, sum4Z_congr V hsymm_eq]
    exact sum4Z_nonneg V _ hSlack
  have hraw_nonneg : 0 ≤ sum4Z V (fun u v w z => rawSlackCode cert (code4 D u v w z)) := by omega
  have hrhs_le_obj :
      sum4Z V (fun u v w z => rhsCode cert (code4 D u v w z)) ≤
      sum4Z V (fun u v w z => objCode cert.kind cert.q cert.S (code4 D u v w z)) := by
    have hsub := sum4Z_sub V (fun u v w z => objCode cert.kind cert.q cert.S (code4 D u v w z))
      (fun u v w z => rhsCode cert (code4 D u v w z))
    unfold rawSlackCode at hraw_nonneg
    linarith
  -- 2. Split `rhsCode cert (code4 D u v w z)` into its 6 additive pieces using `get_pack6`!
  have hrhs_split :
      sum4Z V (fun u v w z => rhsCode cert (code4 D u v w z)) =
      sum4Z V (fun _ _ _ _ => cert.alphaS) +
      sum4Z V (fun u v _ _ => cert.beta_q * ((if trit D u v == 1 then (cert.q : ℤ) else 0) - 1)) +
      sum4Z V (fun u v w z =>
        cert.y_q (idx27 (trit D u v) (trit D u w) (trit D v w)) *
          ((if trit D u z == 1 then (cert.q : ℤ) else 0) - 1)) +
      sum4Z V (fun u v w z =>
        if trit D u v == 0 then
          cert.Q0 (idx9 (trit D u w) (trit D v w)) (idx9 (trit D u z) (trit D v z))
        else 0) +
      sum4Z V (fun u v w z =>
        if trit D u v == 1 then
          cert.Q1 (idx9 (trit D u w) (trit D v w)) (idx9 (trit D u z) (trit D v z))
        else 0) +
      sum4Z V (fun u v w _ => cert.Q2 (trit D u v) (trit D u w)) := by
    rw [← sum4Z_add, ← sum4Z_add, ← sum4Z_add, ← sum4Z_add, ← sum4Z_add]
    refine sum4Z_congr V fun u _ v _ w _ z _ => ?_
    have hg := get_pack6 (trit D u v) (trit D u w) (trit D u z) (trit D v w) (trit D v z) (trit D w z)
    simp only [rhsCode, code4, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1]
  have hConst := sum4Z_const V hn4 cert.alphaS
  have hEdgeL := sum4Z_edge_lower hq3 hs free reg order cert.beta_q cert.edgePenS hEdge hEdge0
  have hLinL := sum4Z_lin_lower hq3 hs free reg order cert.y_q cert.linPenS hLin
  have hQ0L := sum4Z_sos2_lower (D := D) hn4 0 cert.U0 cert.Q0 cert.sm cert.M0S hsm hM0 hQ0 hD0
  have hQ1L := sum4Z_sos2_lower (D := D) hn4 1 cert.U1 cert.Q1 cert.sm cert.M1S hsm hM1 hQ1 hD1
  have hQ2L := sum4Z_sos1_lower (D := D) hn4 cert.U2 cert.Q2 cert.sm cert.M2S hsm hM2 hQ2 hD2
  have hexp :
      (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
        (((V.card : ℤ) - 3) * cert.alphaS -
          (cert.M0S + cert.M1S + cert.M2S + cert.linPenS + cert.edgePenS)) =
      (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) * cert.alphaS -
      (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * cert.edgePenS -
      (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * cert.linPenS -
      (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * cert.M0S -
      (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * cert.M1S -
      (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * cert.M2S := by ring
  linarith

/-- Reduction of `symmSlackCode cert (code4 D u v w z)` to the `32` (`q = 3`) canonical codes! -/
private theorem symmSlack_nonneg_of_canon3 {D : CH.Digraph} {V : Finset ℕ} (cert : Flag4Cert)
    (free : QFree D V 3)
    (hcan : ∀ i : Fin 32, 0 ≤ symmSlackCode cert (canonCodes3 i)) :
    ∀ u ∈ V, ∀ v ∈ V.erase u, ∀ w ∈ (V.erase u).erase v,
      ∀ z ∈ ((V.erase u).erase v).erase w, 0 ≤ symmSlackCode cert (code4 D u v w z) := by
  intro u hu v hv w hw z hz
  have hvV : v ∈ V := (Finset.mem_erase.mp hv).2
  have hwV : w ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
  have hzV : z ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2
  set c := code4 D u v w z
  set p := canonPerm3 c
  have hmemP : ∀ k : Fin 4, applyP p u v w z k ∈ V := fun k => by
    unfold applyP
    have : ∀ a : Fin 4, vec4 u v w z a ∈ V := fun a => by fin_cases a <;> assumption
    exact this (pTab p k)
  have h1 : symmSlackCode cert c =
      symm24 (fun a b d e => rawSlackCode cert (code4 D a b d e)) u v w z := by
    unfold symmSlackCode symm24
    rw [sum24_eq_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only
    rw [code4_applyP (by omega) free hu hvV hwV hzV r]
  have h2 : symm24 (fun a b d e => rawSlackCode cert (code4 D a b d e))
      (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3) =
      symmSlackCode cert (permCode p c) := by
    unfold symmSlackCode symm24
    rw [sum24_eq_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only
    rw [code4_applyP (by omega) free (hmemP 0) (hmemP 1) (hmemP 2) (hmemP 3) r,
        code4_applyP (by omega) free hu hvV hwV hzV p]
  rw [h1, ← symm24_applyP _ p u v w z, h2, canon3_spec c (isQFreeCode3_code4 (by omega) free hu hvV hwV hzV)]
  exact hcan (canonIdx3 c)

/-- Reduction of `symmSlackCode cert (code4 D u v w z)` to the `31` (`q = 4`) canonical codes! -/
private theorem symmSlack_nonneg_of_canon4 {D : CH.Digraph} {V : Finset ℕ} (cert : Flag4Cert)
    (free : QFree D V 4)
    (hcan : ∀ i : Fin 31, 0 ≤ symmSlackCode cert (canonCodes4 i)) :
    ∀ u ∈ V, ∀ v ∈ V.erase u, ∀ w ∈ (V.erase u).erase v,
      ∀ z ∈ ((V.erase u).erase v).erase w, 0 ≤ symmSlackCode cert (code4 D u v w z) := by
  intro u hu v hv w hw z hz
  have hvV : v ∈ V := (Finset.mem_erase.mp hv).2
  have hwV : w ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
  have hzV : z ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2
  set c := code4 D u v w z
  set p := canonPerm4 c
  have hmemP : ∀ k : Fin 4, applyP p u v w z k ∈ V := fun k => by
    unfold applyP
    have : ∀ a : Fin 4, vec4 u v w z a ∈ V := fun a => by fin_cases a <;> assumption
    exact this (pTab p k)
  have h1 : symmSlackCode cert c =
      symm24 (fun a b d e => rawSlackCode cert (code4 D a b d e)) u v w z := by
    unfold symmSlackCode symm24
    rw [sum24_eq_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only
    rw [code4_applyP (by omega) free hu hvV hwV hzV r]
  have h2 : symm24 (fun a b d e => rawSlackCode cert (code4 D a b d e))
      (applyP p u v w z 0) (applyP p u v w z 1) (applyP p u v w z 2) (applyP p u v w z 3) =
      symmSlackCode cert (permCode p c) := by
    unfold symmSlackCode symm24
    rw [sum24_eq_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only
    rw [code4_applyP (by omega) free (hmemP 0) (hmemP 1) (hmemP 2) (hmemP 3) r,
        code4_applyP (by omega) free hu hvV hwV hzV p]
  rw [h1, ← symm24_applyP _ p u v w z, h2, canon4_spec c (isQFreeCode4_code4 (by omega) free hu hvV hwV hzV)]
  exact hcan (canonIdx4 c)

/-! ### Section 6: Exact `sum4Z` Bridges to `totalTransTri`, `totalEAR`, `totalInPair`, `totalIndep3` -/

private theorem sum4Z_obj_t2 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 2 ≤ q) (hn4 : 4 ≤ V.card)
    (free : QFree D V q) (S : ℤ) :
    sum4Z V (fun u v w z => objCode .t2 q S (code4 D u v w z)) =
      (q : ℤ) * q * S * ((V.card : ℤ) - 3) * (totalTransTri D V : ℤ) := by
  have hz : ∀ u ∈ V, ∀ v ∈ V.erase u, ∀ w ∈ (V.erase u).erase v,
      ∑ z ∈ ((V.erase u).erase v).erase w, objCode .t2 q S (code4 D u v w z) =
        ((q : ℤ) * q * S * ((V.card : ℤ) - 3)) *
          (if D u v = true ∧ D u w = true ∧ D v w = true then 1 else 0) := by
    intro u hu v hv w hw
    have hconst : ∀ z ∈ ((V.erase u).erase v).erase w,
        objCode .t2 q S (code4 D u v w z) =
          if D u v = true ∧ D u w = true ∧ D v w = true then (q : ℤ) * q * S else 0 := by
      intro z _
      have hg := get_pack6 (trit D u v) (trit D u w) (trit D u z) (trit D v w) (trit D v z) (trit D w z)
      simp only [objCode, code4, hg.1, hg.2.1, hg.2.2.2.1]
      by_cases h1 : D u v = true <;> by_cases h2 : D u w = true <;> by_cases h3 : D v w = true
      · simp [h1, h2, h3, trit_eq_one_iff.mpr h1, trit_eq_one_iff.mpr h2, trit_eq_one_iff.mpr h3]
      · have hne : (trit D v w == 1) = false := beq_false_of_ne fun h => h3 (trit_eq_one_iff.mp h)
        simp [h1, h2, h3, hne]
      · have hne : (trit D u w == 1) = false := beq_false_of_ne fun h => h2 (trit_eq_one_iff.mp h)
        simp [h1, h2, h3, hne]
      · have hne : (trit D u w == 1) = false := beq_false_of_ne fun h => h2 (trit_eq_one_iff.mp h)
        simp [h1, h2, h3, hne]
      all_goals
        have hne : (trit D u v == 1) = false := beq_false_of_ne fun h => h1 (trit_eq_one_iff.mp h)
        simp [h1, h2, h3, hne]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hc : (((V.erase u).erase v).erase w).card = V.card - 3 := by
      rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
    rw [hc]; have hcast : ((V.card - 3 : ℕ) : ℤ) = (V.card : ℤ) - 3 := by omega
    rw [hcast]
    split_ifs <;> ring
  unfold sum4Z
  have hpull :
      ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
        ∑ z ∈ ((V.erase u).erase v).erase w, objCode .t2 q S (code4 D u v w z) =
      ((q : ℤ) * q * S * ((V.card : ℤ) - 3)) *
        ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
          (if D u v = true ∧ D u w = true ∧ D v w = true then (1 : ℤ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (hz u hu v hv)
  rw [hpull]
  congr 1
  unfold totalTransTri
  push_cast
  refine Finset.sum_congr rfl fun u hu => ?_
  have hv_eq :
      ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
        (if D u v = true ∧ D u w = true ∧ D v w = true then (1 : ℤ) else 0) =
      ∑ v ∈ V.erase u, if D u v = true then ((outN D (outN D V u) v).card : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvV : v ∈ V := (Finset.mem_erase.mp hv).2
    by_cases huv : D u v = true
    · simp only [huv, true_and, ↓reduceIte]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase, mem_outN]
      constructor
      · rintro ⟨⟨_, _, hwV⟩, huw, hvw⟩; exact ⟨⟨hwV, huw⟩, hvw⟩
      · rintro ⟨⟨hwV, huw⟩, hvw⟩
        exact ⟨⟨fun h => loopfree free (by omega) hvV (h ▸ hvw),
                fun h => loopfree free (by omega) hu (h ▸ huw), hwV⟩, huw, hvw⟩
    · simp [huv]
  rw [hv_eq, ← Finset.sum_filter]
  have hflt : (V.erase u).filter (fun v => D u v = true) = outN D V u := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, mem_outN]
    constructor
    · rintro ⟨⟨_, hvV⟩, huv⟩; exact ⟨hvV, huv⟩
    · rintro ⟨hvV, huv⟩
      exact ⟨⟨fun h => loopfree free (by omega) hu (h ▸ huv), hvV⟩, huv⟩
  rw [hflt]

private theorem sum4Z_obj_eAR {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 2 ≤ q) (hn4 : 4 ≤ V.card)
    (free : QFree D V q) (S : ℤ) :
    sum4Z V (fun u v w z => objCode .eAR q S (code4 D u v w z)) =
      -((q : ℤ) * q * S * ((V.card : ℤ) - 3) * (totalEAR D V : ℤ)) := by
  have hz : ∀ u ∈ V, ∀ v ∈ V.erase u, ∀ w ∈ (V.erase u).erase v,
      ∑ z ∈ ((V.erase u).erase v).erase w, objCode .eAR q S (code4 D u v w z) =
        (-((q : ℤ) * q * S * ((V.card : ℤ) - 3))) *
          (if D v u = true ∧ D v w = true ∧ D u w ≠ true ∧ D w u ≠ true then 1 else 0) := by
    intro u hu v hv w hw
    have hvV : v ∈ V := (Finset.mem_erase.mp hv).2
    have hconst : ∀ z ∈ ((V.erase u).erase v).erase w,
        objCode .eAR q S (code4 D u v w z) =
          if D v u = true ∧ D v w = true ∧ D u w ≠ true ∧ D w u ≠ true then
            -((q : ℤ) * q * S)
          else 0 := by
      intro z _
      have hg := get_pack6 (trit D u v) (trit D u w) (trit D u z) (trit D v w) (trit D v z) (trit D w z)
      simp only [objCode, code4, hg.1, hg.2.1, hg.2.2.2.1]
      by_cases hcond : D v u = true ∧ D v w = true ∧ D u w ≠ true ∧ D w u ≠ true
      · have h1 : trit D u v = 2 := (trit_eq_two_iff hq free hu hvV).mpr hcond.1
        have h2 : trit D v w = 1 := trit_eq_one_iff.mpr hcond.2.1
        have h3 : trit D u w = 0 := trit_eq_zero_iff.mpr hcond.2.2
        simp only [h1, h2, h3, beq_self_eq_true, Bool.and_true, ↓reduceIte]
        split_ifs
        rfl
      · have hfalse : ((trit D u v == 2) && (trit D v w == 1) && (trit D u w == 0)) = false := by
          by_contra ht
          have ht' : ((trit D u v == 2) && (trit D v w == 1) && (trit D u w == 0)) = true := by
            cases h0 : ((trit D u v == 2) && (trit D v w == 1) && (trit D u w == 0)) <;> simp_all
          simp only [Bool.and_eq_true, beq_iff_eq] at ht'
          exact hcond ⟨(trit_eq_two_iff hq free hu hvV).mp ht'.1.1,
            trit_eq_one_iff.mp ht'.1.2, trit_eq_zero_iff.mp ht'.2⟩
        simp only [hcond, hfalse, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hc : (((V.erase u).erase v).erase w).card = V.card - 3 := by
      rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
    rw [hc]; have hcast : ((V.card - 3 : ℕ) : ℤ) = (V.card : ℤ) - 3 := by omega
    rw [hcast]
    split_ifs <;> ring
  unfold sum4Z
  have hpull :
      ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
        ∑ z ∈ ((V.erase u).erase v).erase w, objCode .eAR q S (code4 D u v w z) =
      (-((q : ℤ) * q * S * ((V.card : ℤ) - 3))) *
        ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
          (if D v u = true ∧ D v w = true ∧ D u w ≠ true ∧ D w u ≠ true then (1 : ℤ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (hz u hu v hv)
  rw [hpull]
  have hsum_eq :
      (∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
        (if D v u = true ∧ D v w = true ∧ D u w ≠ true ∧ D w u ≠ true then (1 : ℤ) else 0)) =
      (totalEAR D V : ℤ) := by
    unfold totalEAR
    push_cast
    refine Finset.sum_congr rfl fun u hu => ?_
    have hv_eq :
        ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
          (if D v u = true ∧ D v w = true ∧ D u w ≠ true ∧ D w u ≠ true then (1 : ℤ) else 0) =
        ∑ v ∈ V.erase u, if D v u = true then
          ((outN D (V \ insert u (inN D V u ∪ outN D V u)) v).card : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvV : v ∈ V := (Finset.mem_erase.mp hv).2
      by_cases hvu : D v u = true
      · simp only [hvu, true_and, ↓reduceIte]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase, mem_outN, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_union, mem_inN]
        constructor
        · rintro ⟨⟨_, hwu, hwV⟩, hvw, huw, hwu'⟩
          refine ⟨⟨hwV, ?_⟩, hvw⟩
          rintro (rfl | ⟨_, h1⟩ | ⟨_, h2⟩)
          · exact hwu rfl
          · exact hwu' h1
          · exact huw h2
        · rintro ⟨⟨hwV, hnot⟩, hvw⟩
          refine ⟨⟨fun h => loopfree free (by omega) hvV (h ▸ hvw),
                   fun h => hnot (Or.inl h), hwV⟩, hvw,
                  fun h => hnot (Or.inr (Or.inr ⟨hwV, h⟩)),
                  fun h => hnot (Or.inr (Or.inl ⟨hwV, h⟩))⟩
      · simp [hvu]
    rw [hv_eq, ← Finset.sum_filter]
    have hflt : (V.erase u).filter (fun v => D v u = true) = inN D V u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase, mem_inN]
      constructor
      · rintro ⟨⟨_, hvV⟩, hvu⟩; exact ⟨hvV, hvu⟩
      · rintro ⟨hvV, hvu⟩
        exact ⟨⟨fun h => loopfree free (by omega) hu (h ▸ hvu), hvV⟩, hvu⟩
    rw [hflt]
  rw [hsum_eq]
  ring

private theorem sum4Z_obj_var {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 2 ≤ q) (hn4 : 4 ≤ V.card)
    (free : QFree D V q) (S : ℤ) :
    sum4Z V (fun u v w z => objCode .var q S (code4 D u v w z)) =
      S * (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) -
      (q : ℤ) * q * S * ((V.card : ℤ) - 3) * (totalInPair D V : ℤ) := by
  have hsplit :
      sum4Z V (fun u v w z => objCode .var q S (code4 D u v w z)) =
      sum4Z V (fun _ _ _ _ => S) -
      sum4Z V (fun u v w _ => if D v u = true ∧ D w u = true then (q : ℤ) * q * S else 0) := by
    rw [← sum4Z_sub]
    refine sum4Z_congr V fun u hu v hv w hw z _ => ?_
    have hvV : v ∈ V := (Finset.mem_erase.mp hv).2
    have hwV : w ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    have hg := get_pack6 (trit D u v) (trit D u w) (trit D u z) (trit D v w) (trit D v z) (trit D w z)
    simp only [objCode, code4, hg.1, hg.2.1]
    have h1 : (trit D u v == 2) = decide (D v u = true) := by
      by_cases h : D v u = true
      · simp [h, (trit_eq_two_iff hq free hu hvV).mpr h]
      · simp [h, beq_false_of_ne fun hx => h ((trit_eq_two_iff hq free hu hvV).mp hx)]
    have h2 : (trit D u w == 2) = decide (D w u = true) := by
      by_cases h : D w u = true
      · simp [h, (trit_eq_two_iff hq free hu hwV).mpr h]
      · simp [h, beq_false_of_ne fun hx => h ((trit_eq_two_iff hq free hu hwV).mp hx)]
    rw [h1, h2]
    by_cases ha : D v u = true <;> by_cases hb : D w u = true <;> simp [ha, hb]
  rw [hsplit, sum4Z_const V hn4 S]
  have hpair :
      sum4Z V (fun u v w _ => if D v u = true ∧ D w u = true then (q : ℤ) * q * S else 0) =
      (q : ℤ) * q * S * ((V.card : ℤ) - 3) * (totalInPair D V : ℤ) := by
    unfold sum4Z
    have h1 : ∀ u ∈ V, ∀ v ∈ V.erase u, ∀ w ∈ (V.erase u).erase v,
        ∑ _z ∈ ((V.erase u).erase v).erase w,
          (if D v u = true ∧ D w u = true then (q : ℤ) * q * S else 0) =
        ((q : ℤ) * q * S * ((V.card : ℤ) - 3)) * (if D v u = true ∧ D w u = true then 1 else 0) := by
      intro u hu v hv w hw
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (((V.erase u).erase v).erase w).card = V.card - 3 := by
        rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
      rw [hc]; have hcast : ((V.card - 3 : ℕ) : ℤ) = (V.card : ℤ) - 3 := by omega
      rw [hcast]; split_ifs <;> ring
    have hpull :
        ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
          ∑ _z ∈ ((V.erase u).erase v).erase w,
            (if D v u = true ∧ D w u = true then (q : ℤ) * q * S else 0) =
        ((q : ℤ) * q * S * ((V.card : ℤ) - 3)) *
          ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
            (if D v u = true ∧ D w u = true then (1 : ℤ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (h1 u hu v hv)
    rw [hpull]
    congr 1
    unfold totalInPair
    push_cast
    refine Finset.sum_congr rfl fun u hu => ?_
    have hv_eq :
        ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
          (if D v u = true ∧ D w u = true then (1 : ℤ) else 0) =
        ∑ v ∈ V.erase u, if D v u = true then (((inN D V u).erase v).card : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      by_cases hvu : D v u = true
      · simp only [hvu, true_and, ↓reduceIte]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase, mem_inN]
        constructor
        · rintro ⟨⟨hwv, _, hwV⟩, hwu⟩; exact ⟨hwv, hwV, hwu⟩
        · rintro ⟨hwv, hwV, hwu⟩
          exact ⟨⟨hwv, fun h => loopfree free (by omega) hu (h ▸ hwu), hwV⟩, hwu⟩
      · simp [hvu]
    rw [hv_eq, ← Finset.sum_filter]
    have hflt : (V.erase u).filter (fun v => D v u = true) = inN D V u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase, mem_inN]
      constructor
      · rintro ⟨⟨_, hvV⟩, hvu⟩; exact ⟨hvV, hvu⟩
      · rintro ⟨hvV, hvu⟩
        exact ⟨⟨fun h => loopfree free (by omega) hu (h ▸ hvu), hvV⟩, hvu⟩
    rw [hflt]
    have hconst : ∀ v ∈ inN D V u, (((inN D V u).erase v).card : ℤ) = (((inN D V u).card - 1 : ℕ) : ℤ) :=
      fun v hv => by rw [Finset.card_erase_of_mem hv]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hpair]; ring

private theorem sum4Z_obj_e3 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hn4 : 4 ≤ V.card) (S : ℤ) :
    sum4Z V (fun u v w z => objCode .e3 q S (code4 D u v w z)) =
      S * ((V.card : ℤ) - 3) * (totalIndep3 D V : ℤ) := by
  have hz : ∀ u ∈ V, ∀ v ∈ V.erase u, ∀ w ∈ (V.erase u).erase v,
      ∑ z ∈ ((V.erase u).erase v).erase w, objCode .e3 q S (code4 D u v w z) =
        (S * ((V.card : ℤ) - 3)) *
          (if D u v ≠ true ∧ D v u ≠ true ∧ D u w ≠ true ∧ D w u ≠ true ∧
              D v w ≠ true ∧ D w v ≠ true then 1 else 0) := by
    intro u hu v hv w hw
    have hconst : ∀ z ∈ ((V.erase u).erase v).erase w,
        objCode .e3 q S (code4 D u v w z) =
          if D u v ≠ true ∧ D v u ≠ true ∧ D u w ≠ true ∧ D w u ≠ true ∧
             D v w ≠ true ∧ D w v ≠ true then S else 0 := by
      intro z _
      have hg := get_pack6 (trit D u v) (trit D u w) (trit D u z) (trit D v w) (trit D v z) (trit D w z)
      simp only [objCode, code4, hg.1, hg.2.1, hg.2.2.2.1]
      by_cases hcond : D u v ≠ true ∧ D v u ≠ true ∧ D u w ≠ true ∧ D w u ≠ true ∧
          D v w ≠ true ∧ D w v ≠ true
      · have h1 : trit D u v = 0 := trit_eq_zero_iff.mpr ⟨hcond.1, hcond.2.1⟩
        have h2 : trit D u w = 0 := trit_eq_zero_iff.mpr ⟨hcond.2.2.1, hcond.2.2.2.1⟩
        have h3 : trit D v w = 0 := trit_eq_zero_iff.mpr ⟨hcond.2.2.2.2.1, hcond.2.2.2.2.2⟩
        simp only [h1, h2, h3, beq_self_eq_true, Bool.and_true, ↓reduceIte]
        split_ifs
        rfl
      · have hfalse : ((trit D u v == 0) && (trit D u w == 0) && (trit D v w == 0)) = false := by
          by_contra ht
          have ht' : ((trit D u v == 0) && (trit D u w == 0) && (trit D v w == 0)) = true := by
            cases h0 : ((trit D u v == 0) && (trit D u w == 0) && (trit D v w == 0)) <;> simp_all
          simp only [Bool.and_eq_true, beq_iff_eq] at ht'
          have ha := trit_eq_zero_iff.mp ht'.1.1
          have hb := trit_eq_zero_iff.mp ht'.1.2
          have hc := trit_eq_zero_iff.mp ht'.2
          exact hcond ⟨ha.1, ha.2, hb.1, hb.2, hc.1, hc.2⟩
        simp only [hcond, hfalse, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hc : (((V.erase u).erase v).erase w).card = V.card - 3 := by
      rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
    rw [hc]; have hcast : ((V.card - 3 : ℕ) : ℤ) = (V.card : ℤ) - 3 := by omega
    rw [hcast]; split_ifs <;> ring
  unfold sum4Z
  have hpull :
      ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
        ∑ z ∈ ((V.erase u).erase v).erase w, objCode .e3 q S (code4 D u v w z) =
      (S * ((V.card : ℤ) - 3)) *
        ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ (V.erase u).erase v,
          (if D u v ≠ true ∧ D v u ≠ true ∧ D u w ≠ true ∧ D w u ≠ true ∧
              D v w ≠ true ∧ D w v ≠ true then (1 : ℤ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (hz u hu v hv)
  rw [hpull]
  congr 1
  unfold totalIndep3
  push_cast
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => by split_ifs <;> simp

/-! ### Section 7: Certified Integer Data & Verification of All 6 Certificates -/

/-! #### Certificate `q3T2` (`q = 3`, `M = 200`, `S = 120000`, `alpha = 39/100`) -/

private def q3T2_y (i : Fin 27) : ℤ :=
  match i.val with | 0 => 7020 | 1 => (-177000) | 2 => (-177000) | 3 => (-39200) | 4 => 14800 | 5 => 43160 | 6 => 37620 | 7 => 120200 | 8 => 74280 | 9 => (-39200) | 10 => 43160 | 11 => 14800 | 12 => 80360 | 13 => 74300 | 14 => 74300 | 15 => 209860 | 16 => 0 | 17 => 53540 | 18 => 37620 | 19 => 74280 | 20 => 120200 | 21 => 209860 | 22 => 53540 | 23 => 0 | 24 => 191420 | 25 => 238720 | 26 => 238720 | _ => 0

private def q3T2_U0 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 122 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 1 => match j.val with | 0 => (-42) | 1 => 154 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 2 => match j.val with | 0 => (-44) | 1 => 120 | 2 => 8 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 3 => match j.val with | 0 => (-42) | 1 => 154 | 2 => 4 | 3 => 8 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 4 => match j.val with | 0 => (-19) | 1 => 73 | 2 => 1 | 3 => 2 | 4 => 7 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 5 => match j.val with | 0 => (-13) | 1 => (-89) | 2 => (-3) | 3 => (-1) | 4 => (-1) | 5 => 7 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 6 => match j.val with | 0 => (-44) | 1 => 120 | 2 => 3 | 3 => 2 | 4 => 0 | 5 => (-2) | 6 => 7 | 7 => 0 | 8 => 0 | _ => 0
  | 7 => match j.val with | 0 => (-13) | 1 => (-89) | 2 => (-3) | 3 => (-1) | 4 => (-1) | 5 => 1 | 6 => (-2) | 7 => 7 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => (-126) | 1 => (-30) | 2 => (-2) | 3 => 0 | 4 => (-1) | 5 => 2 | 6 => (-1) | 7 => 1 | 8 => 10 | _ => 0
  | _ => 0

private def q3T2_U1 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 181 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 1 => match j.val with | 0 => (-84) | 1 => 102 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 2 => match j.val with | 0 => (-97) | 1 => (-84) | 2 => 11 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 3 => match j.val with | 0 => (-187) | 1 => 63 | 2 => 0 | 3 => 8 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 4 => match j.val with | 0 => 53 | 1 => (-102) | 2 => 4 | 3 => (-4) | 4 => 7 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 5 => match j.val with | 0 => 102 | 1 => 38 | 2 => (-3) | 3 => (-2) | 4 => (-3) | 5 => 7 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 6 => match j.val with | 0 => 201 | 1 => (-117) | 2 => 1 | 3 => (-6) | 4 => 5 | 5 => 1 | 6 => 9 | 7 => 0 | 8 => 0 | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => (-264) | 1 => 99 | 2 => 1 | 3 => 8 | 4 => (-4) | 5 => (-2) | 6 => (-4) | 7 => 7 | 8 => 0 | _ => 0
  | _ => 0

private def q3T2_U2 (i j : Fin 3) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 149 | 1 => 0 | 2 => 0 | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 6 | 2 => 0 | _ => 0
  | 2 => match j.val with | 0 => (-149) | 1 => 0 | 2 => 9 | _ => 0
  | _ => 0

private def q3T2_Q0 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 44652 | 1 => (-15372) | 2 => (-16104) | 3 => (-15372) | 4 => (-6954) | 5 => (-4758) | 6 => (-16104) | 7 => (-4758) | 8 => (-46116) | _ => 0
  | 1 => match j.val with | 0 => (-15372) | 1 => 76440 | 2 => 60984 | 3 => 76440 | 4 => 36120 | 5 => (-39480) | 6 => 60984 | 7 => (-39480) | 8 => 2016 | _ => 0
  | 2 => match j.val with | 0 => (-16104) | 1 => 60984 | 2 => 49200 | 3 => 61080 | 4 => 28812 | 5 => (-30396) | 6 => 49080 | 7 => (-30396) | 8 => 5784 | _ => 0
  | 3 => match j.val with | 0 => (-15372) | 1 => 76440 | 2 => 61080 | 3 => 76680 | 4 => 36180 | 5 => (-39540) | 6 => 61068 | 7 => (-39540) | 8 => 1992 | _ => 0
  | 4 => match j.val with | 0 => (-6954) | 1 => 36120 | 2 => 28812 | 3 => 36180 | 4 => 17232 | 5 => (-18786) | 6 => 28809 | 7 => (-18786) | 8 => 585 | _ => 0
  | 5 => match j.val with | 0 => (-4758) | 1 => (-39480) | 2 => (-30396) | 3 => (-39540) | 4 => (-18786) | 5 => 24450 | 6 => (-30399) | 7 => 24324 | 8 => 12987 | _ => 0
  | 6 => match j.val with | 0 => (-16104) | 1 => 60984 | 2 => 49080 | 3 => 61068 | 4 => 28809 | 5 => (-30399) | 6 => 49206 | 7 => (-30405) | 8 => 5781 | _ => 0
  | 7 => match j.val with | 0 => (-4758) | 1 => (-39480) | 2 => (-30396) | 3 => (-39540) | 4 => (-18786) | 5 => 24324 | 6 => (-30405) | 7 => 24465 | 8 => 12978 | _ => 0
  | 8 => match j.val with | 0 => (-46116) | 1 => 2016 | 2 => 5784 | 3 => 1992 | 4 => 585 | 5 => 12987 | 6 => 5781 | 7 => 12978 | 8 => 50661 | _ => 0
  | _ => 0

private def q3T2_Q1 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 98283 | 1 => (-45612) | 2 => (-52671) | 3 => (-101541) | 4 => 28779 | 5 => 55386 | 6 => 109143 | 7 => 0 | 8 => (-143352) | _ => 0
  | 1 => match j.val with | 0 => (-45612) | 1 => 52380 | 2 => (-1260) | 3 => 66402 | 4 => (-44568) | 5 => (-14076) | 6 => (-86454) | 7 => 0 | 8 => 96822 | _ => 0
  | 2 => match j.val with | 0 => (-52671) | 1 => (-1260) | 2 => 49758 | 3 => 38541 | 4 => 10413 | 5 => (-39357) | 6 => (-28974) | 7 => 0 | 8 => 51909 | _ => 0
  | 3 => match j.val with | 0 => (-101541) | 1 => 66402 | 2 => 38541 | 3 => 117006 | 4 => (-49107) | 5 => (-50088) | 6 => (-135018) | 7 => 0 | 8 => 167007 | _ => 0
  | 4 => match j.val with | 0 => 28779 | 1 => (-44568) | 2 => 10413 | 3 => (-49107) | 4 => 39882 | 5 => 4515 | 6 => 67950 | 7 => 0 | 8 => (-72438) | _ => 0
  | 5 => match j.val with | 0 => 55386 | 1 => (-14076) | 2 => (-39357) | 3 => (-50088) | 4 => 4515 | 5 => 35757 | 6 => 48171 | 7 => 0 | 8 => (-69561) | _ => 0
  | 6 => match j.val with | 0 => 109143 | 1 => (-86454) | 2 => (-28974) | 3 => (-135018) | 4 => 67950 | 5 => 48171 | 6 => 162702 | 7 => 0 | 8 => (-194256) | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => (-143352) | 1 => 96822 | 2 => 51909 | 3 => 167007 | 4 => (-72438) | 5 => (-69561) | 6 => (-194256) | 7 => 0 | 8 => 238941 | _ => 0
  | _ => 0

private def q3T2_Q2 (i j : Fin 3) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 66603 | 1 => 0 | 2 => (-66603) | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 108 | 2 => 0 | _ => 0
  | 2 => match j.val with | 0 => (-66603) | 1 => 0 | 2 => 66846 | _ => 0
  | _ => 0

private def cert_q3T2 : Flag4Cert where
  q := 3
  kind := ObjKind.t2
  S := 120000
  sm := 3
  alphaS := 46800
  beta_q := 151600
  y_q := q3T2_y
  U0 := q3T2_U0
  U1 := q3T2_U1
  U2 := q3T2_U2
  Q0 := q3T2_Q0
  Q1 := q3T2_Q1
  Q2 := q3T2_Q2
  M0S := 76680
  M1S := 238941
  M2S := 66846
  linPenS := 708000
  edgePenS := 0

private theorem q3T2_hQ0 : ∀ i j : Fin 9, cert_q3T2.Q0 i j = cert_q3T2.sm * dot9 (cert_q3T2.U0 i) (cert_q3T2.U0 j) := by decide
private theorem q3T2_hQ1 : ∀ i j : Fin 9, cert_q3T2.Q1 i j = cert_q3T2.sm * dot9 (cert_q3T2.U1 i) (cert_q3T2.U1 j) := by decide
private theorem q3T2_hQ2 : ∀ i j : Fin 3, cert_q3T2.Q2 i j = cert_q3T2.sm * dot3 (cert_q3T2.U2 i) (cert_q3T2.U2 j) := by decide
private theorem q3T2_hD0 : ∀ i : Fin 9, cert_q3T2.Q0 i i ≤ cert_q3T2.M0S := by decide
private theorem q3T2_hD1 : ∀ i : Fin 9, cert_q3T2.Q1 i i ≤ cert_q3T2.M1S := by decide
private theorem q3T2_hD2 : ∀ i : Fin 3, cert_q3T2.Q2 i i ≤ cert_q3T2.M2S := by decide
private theorem q3T2_hLin : ∀ t01 t02 t12 : Fin 3, hasTriTrit t01 t02 t12 = false →
    -cert_q3T2.linPenS ≤ cert_q3T2.y_q (idx27 t01 t02 t12) *
      ((cert_q3T2.q : ℤ) + 1 - (cert_q3T2.q : ℤ) * ((if t01 == 1 then 1 else 0) + (if t02 == 1 then 1 else 0))) := by decide
private theorem q3T2_hSlack : ∀ i : Fin 32, 0 ≤ symmSlackCode cert_q3T2 (canonCodes3 i) := by decide

/-! #### Certificate `q3EAR` (`q = 3`, `M = 1000`, `S = 3000000`, `alpha = -107/500`) -/

private def q3EAR_y (i : Fin 27) : ℤ :=
  match i.val with | 0 => 1267000 | 1 => (-7935000) | 2 => (-7935000) | 3 => (-4511500) | 4 => (-1813500) | 5 => (-3490500) | 6 => 1763500 | 7 => 5892000 | 8 => 6690500 | 9 => (-4511500) | 10 => (-3490500) | 11 => (-1813500) | 12 => (-2002500) | 13 => (-5400500) | 14 => (-5400500) | 15 => 6910000 | 16 => 0 | 17 => 2186500 | 18 => 1763500 | 19 => 6690500 | 20 => 5892000 | 21 => 6910000 | 22 => 2186500 | 23 => 0 | 24 => 8418000 | 25 => 13882500 | 26 => 13882500 | _ => 0

private def q3EAR_U0 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 863 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 1 => match j.val with | 0 => (-299) | 1 => 1087 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 2 => match j.val with | 0 => (-310) | 1 => 851 | 2 => 43 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 3 => match j.val with | 0 => (-299) | 1 => 1086 | 2 => 18 | 3 => 41 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 4 => match j.val with | 0 => (-130) | 1 => 518 | 2 => 14 | 3 => 5 | 4 => 29 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 5 => match j.val with | 0 => (-93) | 1 => (-629) | 2 => (-17) | 3 => (-6) | 4 => (-6) | 5 => 34 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 6 => match j.val with | 0 => (-310) | 1 => 851 | 2 => 20 | 3 => 10 | 4 => 10 | 5 => (-8) | 6 => 35 | 7 => 0 | 8 => 0 | _ => 0
  | 7 => match j.val with | 0 => (-93) | 1 => (-629) | 2 => (-17) | 3 => (-6) | 4 => (-6) | 5 => 5 | 6 => (-7) | 7 => 33 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => (-896) | 1 => (-211) | 2 => (-11) | 3 => 0 | 4 => (-5) | 5 => 6 | 6 => (-5) | 7 => 4 | 8 => 48 | _ => 0
  | _ => 0

private def q3EAR_U1 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 1277 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 1 => match j.val with | 0 => (-596) | 1 => 719 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 2 => match j.val with | 0 => (-683) | 1 => (-597) | 2 => 50 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 3 => match j.val with | 0 => (-1321) | 1 => 448 | 2 => 0 | 3 => 35 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 4 => match j.val with | 0 => 372 | 1 => (-721) | 2 => 30 | 3 => (-9) | 4 => 37 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 5 => match j.val with | 0 => 725 | 1 => 270 | 2 => (-26) | 3 => (-13) | 4 => (-3) | 5 => 37 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 6 => match j.val with | 0 => 1421 | 1 => (-825) | 2 => 22 | 3 => (-21) | 4 => 5 | 5 => 5 | 6 => 41 | 7 => 0 | 8 => 0 | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => (-1865) | 1 => 699 | 2 => 1 | 3 => 31 | 4 => (-14) | 5 => (-6) | 6 => (-23) | 7 => 36 | 8 => 0 | _ => 0
  | _ => 0

private def q3EAR_U2 (i j : Fin 3) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 1055 | 1 => 0 | 2 => 0 | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 32 | 2 => 0 | _ => 0
  | 2 => match j.val with | 0 => (-1054) | 1 => 0 | 2 => 45 | _ => 0
  | _ => 0

private def q3EAR_Q0 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 2234307 | 1 => (-774111) | 2 => (-802590) | 3 => (-774111) | 4 => (-336570) | 5 => (-240777) | 6 => (-802590) | 7 => (-240777) | 8 => (-2319744) | _ => 0
  | 1 => match j.val with | 0 => (-774111) | 1 => 3812910 | 2 => 3053181 | 3 => 3809649 | 4 => 1805808 | 5 => (-1967748) | 6 => 3053181 | 7 => (-1967748) | 8 => 115641 | _ => 0
  | 2 => match j.val with | 0 => (-802590) | 1 => 3053181 | 2 => 2466450 | 3 => 3052950 | 4 => 1445160 | 5 => (-1521540) | 6 => 2463483 | 7 => (-1521540) | 8 => 293178 | _ => 0
  | 3 => match j.val with | 0 => (-774111) | 1 => 3809649 | 2 => 3052950 | 3 => 3812406 | 4 => 1805625 | 5 => (-1967517) | 6 => 3052938 | 7 => (-1967517) | 8 => 115680 | _ => 0
  | 4 => match j.val with | 0 => (-336570) | 1 => 1805808 | 2 => 1445160 | 3 => 1805625 | 4 => 858858 | 5 => (-942522) | 6 => 1445214 | 7 => (-942522) | 8 => 20649 | _ => 0
  | 5 => match j.val with | 0 => (-240777) | 1 => (-1967748) | 2 => (-1521540) | 3 => (-1967517) | 4 => (-942522) | 5 => 1217421 | 6 => (-1521543) | 7 => 1214463 | 8 => 649404 | _ => 0
  | 6 => match j.val with | 0 => (-802590) | 1 => 3053181 | 2 => 2463483 | 3 => 3052938 | 4 => 1445214 | 5 => (-1521543) | 6 => 2466570 | 7 => (-1521582) | 8 => 293118 | _ => 0
  | 7 => match j.val with | 0 => (-240777) | 1 => (-1967748) | 2 => (-1521540) | 3 => (-1967517) | 4 => (-942522) | 5 => 1214463 | 6 => (-1521582) | 7 => 1217442 | 8 => 649383 | _ => 0
  | 8 => match j.val with | 0 => (-2319744) | 1 => 115641 | 2 => 293178 | 3 => 115680 | 4 => 20649 | 5 => 649404 | 6 => 293118 | 7 => 649383 | 8 => 2549592 | _ => 0
  | _ => 0

private def q3EAR_Q1 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 4892187 | 1 => (-2283276) | 2 => (-2616573) | 3 => (-5060751) | 4 => 1425132 | 5 => 2777475 | 6 => 5443851 | 7 => 0 | 8 => (-7144815) | _ => 0
  | 1 => match j.val with | 0 => (-2283276) | 1 => 2616531 | 2 => (-66525) | 3 => 3328284 | 4 => (-2220333) | 5 => (-713910) | 6 => (-4320273) | 7 => 0 | 8 => 4842363 | _ => 0
  | 2 => match j.val with | 0 => (-2616573) | 1 => (-66525) | 2 => 2476194 | 3 => 1904361 | 4 => 533583 | 5 => (-1972995) | 6 => (-1430754) | 7 => 0 | 8 => 2569626 | _ => 0
  | 3 => match j.val with | 0 => (-5060751) | 1 => 3328284 | 2 => 1904361 | 3 => 5840910 | 4 => (-2444205) | 5 => (-2511660) | 6 => (-6742428) | 7 => 0 | 8 => 8333706 | _ => 0
  | 4 => match j.val with | 0 => 1425132 | 1 => (-2220333) | 2 => 533583 | 3 => (-2444205) | 4 => 1981725 | 5 => 222768 | 6 => 3373413 | 7 => 0 | 8 => (-3595578) | _ => 0
  | 5 => match j.val with | 0 => 2777475 | 1 => (-713910) | 2 => (-1972995) | 3 => (-2511660) | 4 => 222768 | 5 => 1802244 | 6 => 2422038 | 7 => 0 | 8 => (-3492012) | _ => 0
  | 6 => match j.val with | 0 => 5443851 | 1 => (-4320273) | 2 => (-1430754) | 3 => (-6742428) | 4 => 3373413 | 5 => 2422038 | 6 => 8107566 | 7 => 0 | 8 => (-9685536) | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => (-7144815) | 1 => 4842363 | 2 => 2569626 | 3 => 8333706 | 4 => (-3595578) | 5 => (-3492012) | 6 => (-9685536) | 7 => 0 | 8 => 11909535 | _ => 0
  | _ => 0

private def q3EAR_Q2 (i j : Fin 3) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 3339075 | 1 => 0 | 2 => (-3335910) | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 3072 | 2 => 0 | _ => 0
  | 2 => match j.val with | 0 => (-3335910) | 1 => 0 | 2 => 3338823 | _ => 0
  | _ => 0

private def cert_q3EAR : Flag4Cert where
  q := 3
  kind := ObjKind.eAR
  S := 3000000
  sm := 3
  alphaS := (-642000)
  beta_q := 3665000
  y_q := q3EAR_y
  U0 := q3EAR_U0
  U1 := q3EAR_U1
  U2 := q3EAR_U2
  Q0 := q3EAR_Q0
  Q1 := q3EAR_Q1
  Q2 := q3EAR_Q2
  M0S := 3812910
  M1S := 11909535
  M2S := 3339075
  linPenS := 31740000
  edgePenS := 0

private theorem q3EAR_hQ0 : ∀ i j : Fin 9, cert_q3EAR.Q0 i j = cert_q3EAR.sm * dot9 (cert_q3EAR.U0 i) (cert_q3EAR.U0 j) := by decide
private theorem q3EAR_hQ1 : ∀ i j : Fin 9, cert_q3EAR.Q1 i j = cert_q3EAR.sm * dot9 (cert_q3EAR.U1 i) (cert_q3EAR.U1 j) := by decide
private theorem q3EAR_hQ2 : ∀ i j : Fin 3, cert_q3EAR.Q2 i j = cert_q3EAR.sm * dot3 (cert_q3EAR.U2 i) (cert_q3EAR.U2 j) := by decide
private theorem q3EAR_hD0 : ∀ i : Fin 9, cert_q3EAR.Q0 i i ≤ cert_q3EAR.M0S := by decide
private theorem q3EAR_hD1 : ∀ i : Fin 9, cert_q3EAR.Q1 i i ≤ cert_q3EAR.M1S := by decide
private theorem q3EAR_hD2 : ∀ i : Fin 3, cert_q3EAR.Q2 i i ≤ cert_q3EAR.M2S := by decide
private theorem q3EAR_hLin : ∀ t01 t02 t12 : Fin 3, hasTriTrit t01 t02 t12 = false →
    -cert_q3EAR.linPenS ≤ cert_q3EAR.y_q (idx27 t01 t02 t12) *
      ((cert_q3EAR.q : ℤ) + 1 - (cert_q3EAR.q : ℤ) * ((if t01 == 1 then 1 else 0) + (if t02 == 1 then 1 else 0))) := by decide
private theorem q3EAR_hSlack : ∀ i : Fin 32, 0 ≤ symmSlackCode cert_q3EAR (canonCodes3 i) := by decide

/-! #### Certificate `q3Var` (`q = 3`, `M = 100`, `S = 30000`, `alpha = -13/50`) -/

private def q3Var_y (i : Fin 27) : ℤ :=
  match i.val with | 0 => (-24340) | 1 => (-116480) | 2 => (-116480) | 3 => (-97500) | 4 => (-20970) | 5 => (-103560) | 6 => 34800 | 7 => 43875 | 8 => 99255 | 9 => (-97500) | 10 => (-103560) | 11 => (-20970) | 12 => (-25350) | 13 => (-37375) | 14 => (-37375) | 15 => 105900 | 16 => 0 | 17 => (-56425) | 18 => 34800 | 19 => 99255 | 20 => 43875 | 21 => 105900 | 22 => (-56425) | 23 => 0 | 24 => 115020 | 25 => 368630 | 26 => 368630 | _ => 0

private def q3Var_U0 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 29 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 1 => match j.val with | 0 => (-258) | 1 => 32 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 2 => match j.val with | 0 => 14 | 1 => (-2) | 2 => 3 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 3 => match j.val with | 0 => (-258) | 1 => 32 | 2 => 0 | 3 => 4 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 4 => match j.val with | 0 => (-53) | 1 => 6 | 2 => 1 | 3 => 0 | 4 => 3 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 5 => match j.val with | 0 => 109 | 1 => (-13) | 2 => 0 | 3 => (-1) | 4 => 0 | 5 => 3 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 6 => match j.val with | 0 => 14 | 1 => (-2) | 2 => (-1) | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 3 | 7 => 0 | 8 => 0 | _ => 0
  | 7 => match j.val with | 0 => 109 | 1 => (-13) | 2 => 0 | 3 => (-1) | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 3 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => (-312) | 1 => 38 | 2 => (-1) | 3 => 3 | 4 => 0 | 5 => (-1) | 6 => (-1) | 7 => (-1) | 8 => 4 | _ => 0
  | _ => 0

private def q3Var_U1 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 32 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 1 => match j.val with | 0 => 181 | 1 => 18 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 2 => match j.val with | 0 => 11 | 1 => 1 | 2 => 3 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 3 => match j.val with | 0 => 341 | 1 => 34 | 2 => 0 | 3 => 6 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 4 => match j.val with | 0 => (-62) | 1 => (-6) | 2 => 1 | 3 => 0 | 4 => 3 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 5 => match j.val with | 0 => (-161) | 1 => (-16) | 2 => 0 | 3 => (-2) | 4 => 1 | 5 => 3 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 6 => match j.val with | 0 => (-16) | 1 => (-2) | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 3 | 7 => 0 | 8 => 0 | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => 30 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => (-1) | 6 => 0 | 7 => 3 | 8 => 0 | _ => 0
  | _ => 0

private def q3Var_U2 (i j : Fin 3) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 3 | 1 => 0 | 2 => 0 | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 3 | 2 => 0 | _ => 0
  | 2 => match j.val with | 0 => 0 | 1 => 0 | 2 => 3 | _ => 0
  | _ => 0

private def q3Var_Q0 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 2523 | 1 => (-22446) | 2 => 1218 | 3 => (-22446) | 4 => (-4611) | 5 => 9483 | 6 => 1218 | 7 => 9483 | 8 => (-27144) | _ => 0
  | 1 => match j.val with | 0 => (-22446) | 1 => 202764 | 2 => (-11028) | 3 => 202764 | 4 => 41598 | 5 => (-85614) | 6 => (-11028) | 7 => (-85614) | 8 => 245136 | _ => 0
  | 2 => match j.val with | 0 => 1218 | 1 => (-11028) | 2 => 627 | 3 => (-11028) | 4 => (-2253) | 5 => 4656 | 6 => 591 | 7 => 4656 | 8 => (-13341) | _ => 0
  | 3 => match j.val with | 0 => (-22446) | 1 => 202764 | 2 => (-11028) | 3 => 202812 | 4 => 41598 | 5 => (-85626) | 6 => (-11028) | 7 => (-85626) | 8 => 245172 | _ => 0
  | 4 => match j.val with | 0 => (-4611) | 1 => 41598 | 2 => (-2253) | 3 => 41598 | 4 => 8565 | 5 => (-17565) | 6 => (-2256) | 7 => (-17565) | 8 => 50289 | _ => 0
  | 5 => match j.val with | 0 => 9483 | 1 => (-85614) | 2 => 4656 | 3 => (-85626) | 4 => (-17565) | 5 => 36180 | 6 => 4656 | 7 => 36162 | 8 => (-103524) | _ => 0
  | 6 => match j.val with | 0 => 1218 | 1 => (-11028) | 2 => 591 | 3 => (-11028) | 4 => (-2256) | 5 => 4656 | 6 => 633 | 7 => 4656 | 8 => (-13338) | _ => 0
  | 7 => match j.val with | 0 => 9483 | 1 => (-85614) | 2 => 4656 | 3 => (-85626) | 4 => (-17565) | 5 => 36162 | 6 => 4656 | 7 => 36183 | 8 => (-103527) | _ => 0
  | 8 => match j.val with | 0 => (-27144) | 1 => 245136 | 2 => (-13341) | 3 => 245172 | 4 => 50289 | 5 => (-103524) | 6 => (-13338) | 7 => (-103527) | 8 => 296451 | _ => 0
  | _ => 0

private def q3Var_Q1 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 3072 | 1 => 17376 | 2 => 1056 | 3 => 32736 | 4 => (-5952) | 5 => (-15456) | 6 => (-1536) | 7 => 0 | 8 => 2880 | _ => 0
  | 1 => match j.val with | 0 => 17376 | 1 => 99255 | 2 => 6027 | 3 => 186999 | 4 => (-33990) | 5 => (-88287) | 6 => (-8796) | 7 => 0 | 8 => 16452 | _ => 0
  | 2 => match j.val with | 0 => 1056 | 1 => 6027 | 2 => 393 | 3 => 11355 | 4 => (-2055) | 5 => (-5361) | 6 => (-534) | 7 => 0 | 8 => 999 | _ => 0
  | 3 => match j.val with | 0 => 32736 | 1 => 186999 | 2 => 11355 | 3 => 352419 | 4 => (-64038) | 5 => (-166371) | 6 => (-16572) | 7 => 0 | 8 => 31014 | _ => 0
  | 4 => match j.val with | 0 => (-5952) | 1 => (-33990) | 2 => (-2055) | 3 => (-64038) | 4 => 11670 | 5 => 30243 | 6 => 3012 | 7 => 0 | 8 => (-5634) | _ => 0
  | 5 => match j.val with | 0 => (-15456) | 1 => (-88287) | 2 => (-5361) | 3 => (-166371) | 4 => 30243 | 5 => 78573 | 6 => 7824 | 7 => 0 | 8 => (-14649) | _ => 0
  | 6 => match j.val with | 0 => (-1536) | 1 => (-8796) | 2 => (-534) | 3 => (-16572) | 4 => 3012 | 5 => 7824 | 6 => 807 | 7 => 0 | 8 => (-1458) | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => 2880 | 1 => 16452 | 2 => 999 | 3 => 31014 | 4 => (-5634) | 5 => (-14649) | 6 => (-1458) | 7 => 0 | 8 => 2760 | _ => 0
  | _ => 0

private def q3Var_Q2 (i j : Fin 3) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 27 | 1 => 0 | 2 => 0 | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 27 | 2 => 0 | _ => 0
  | 2 => match j.val with | 0 => 0 | 1 => 0 | 2 => 27 | _ => 0
  | _ => 0

private def cert_q3Var : Flag4Cert where
  q := 3
  kind := ObjKind.var
  S := 30000
  sm := 3
  alphaS := (-7800)
  beta_q := (-10645)
  y_q := q3Var_y
  U0 := q3Var_U0
  U1 := q3Var_U1
  U2 := q3Var_U2
  Q0 := q3Var_Q0
  Q1 := q3Var_Q1
  Q2 := q3Var_Q2
  M0S := 296451
  M1S := 352419
  M2S := 27
  linPenS := 465920
  edgePenS := 21290

private theorem q3Var_hQ0 : ∀ i j : Fin 9, cert_q3Var.Q0 i j = cert_q3Var.sm * dot9 (cert_q3Var.U0 i) (cert_q3Var.U0 j) := by decide
private theorem q3Var_hQ1 : ∀ i j : Fin 9, cert_q3Var.Q1 i j = cert_q3Var.sm * dot9 (cert_q3Var.U1 i) (cert_q3Var.U1 j) := by decide
private theorem q3Var_hQ2 : ∀ i j : Fin 3, cert_q3Var.Q2 i j = cert_q3Var.sm * dot3 (cert_q3Var.U2 i) (cert_q3Var.U2 j) := by decide
private theorem q3Var_hD0 : ∀ i : Fin 9, cert_q3Var.Q0 i i ≤ cert_q3Var.M0S := by decide
private theorem q3Var_hD1 : ∀ i : Fin 9, cert_q3Var.Q1 i i ≤ cert_q3Var.M1S := by decide
private theorem q3Var_hD2 : ∀ i : Fin 3, cert_q3Var.Q2 i i ≤ cert_q3Var.M2S := by decide
private theorem q3Var_hLin : ∀ t01 t02 t12 : Fin 3, hasTriTrit t01 t02 t12 = false →
    -cert_q3Var.linPenS ≤ cert_q3Var.y_q (idx27 t01 t02 t12) *
      ((cert_q3Var.q : ℤ) + 1 - (cert_q3Var.q : ℤ) * ((if t01 == 1 then 1 else 0) + (if t02 == 1 then 1 else 0))) := by decide
private theorem q3Var_hSlack : ∀ i : Fin 32, 0 ≤ symmSlackCode cert_q3Var (canonCodes3 i) := by decide

/-! #### Certificate `q4T2` (`q = 4`, `M = 100`, `S = 40000`, `alpha = 59/200`) -/

private def q4T2_y (i : Fin 27) : ℤ :=
  match i.val with | 0 => (-3260) | 1 => (-96785) | 2 => (-96785) | 3 => (-11245) | 4 => (-23740) | 5 => (-22350) | 6 => 49880 | 7 => 338950 | 8 => 22345 | 9 => (-11245) | 10 => (-22350) | 11 => (-23740) | 12 => 29675 | 13 => 16660 | 14 => 16660 | 15 => 86670 | 16 => 0 | 17 => (-13575) | 18 => 49880 | 19 => 22345 | 20 => 338950 | 21 => 86670 | 22 => (-13575) | 23 => 0 | 24 => 130100 | 25 => 248200 | 26 => 248200 | _ => 0

private def q4T2_U0 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 77 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 1 => match j.val with | 0 => (-103) | 1 => 156 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 2 => match j.val with | 0 => 26 | 1 => 44 | 2 => 4 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 3 => match j.val with | 0 => (-103) | 1 => 156 | 2 => 1 | 3 => 4 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 4 => match j.val with | 0 => 9 | 1 => 127 | 2 => 4 | 3 => 1 | 4 => 5 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 5 => match j.val with | 0 => 39 | 1 => (-295) | 2 => (-6) | 3 => (-3) | 4 => (-7) | 5 => 5 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 6 => match j.val with | 0 => 26 | 1 => 44 | 2 => 2 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => 3 | 7 => 0 | 8 => 0 | _ => 0
  | 7 => match j.val with | 0 => 39 | 1 => (-295) | 2 => (-6) | 3 => (-3) | 4 => (-7) | 5 => 3 | 6 => 0 | 7 => 4 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => (-230) | 1 => 15 | 2 => (-6) | 3 => 1 | 4 => (-5) | 5 => 3 | 6 => (-2) | 7 => 2 | 8 => 5 | _ => 0
  | _ => 0

private def q4T2_U1 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 151 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 1 => match j.val with | 0 => (-91) | 1 => 141 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 2 => match j.val with | 0 => 78 | 1 => 61 | 2 => 5 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 3 => match j.val with | 0 => (-99) | 1 => (-40) | 2 => (-2) | 3 => 4 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 4 => match j.val with | 0 => 33 | 1 => (-122) | 2 => (-1) | 3 => 1 | 4 => 4 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 5 => match j.val with | 0 => 8 | 1 => 180 | 2 => 3 | 3 => (-2) | 4 => (-3) | 5 => 4 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 6 => match j.val with | 0 => 47 | 1 => (-204) | 2 => (-2) | 3 => 1 | 4 => 2 | 5 => (-2) | 6 => 4 | 7 => 0 | 8 => 0 | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => (-358) | 1 => 60 | 2 => (-4) | 3 => 2 | 4 => (-1) | 5 => 0 | 6 => (-1) | 7 => 7 | 8 => 0 | _ => 0
  | _ => 0

private def q4T2_U2 (i j : Fin 3) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 3 | 1 => 0 | 2 => 0 | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 3 | 2 => 0 | _ => 0
  | 2 => match j.val with | 0 => 0 | 1 => 0 | 2 => 3 | _ => 0
  | _ => 0

private def q4T2_Q0 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 23716 | 1 => (-31724) | 2 => 8008 | 3 => (-31724) | 4 => 2772 | 5 => 12012 | 6 => 8008 | 7 => 12012 | 8 => (-70840) | _ => 0
  | 1 => match j.val with | 0 => (-31724) | 1 => 139780 | 2 => 16744 | 3 => 139780 | 4 => 75540 | 5 => (-200148) | 6 => 16744 | 7 => (-200148) | 8 => 104120 | _ => 0
  | 2 => match j.val with | 0 => 8008 | 1 => 16744 | 2 => 10512 | 3 => 16760 | 4 => 23352 | 5 => (-47960) | 6 => 10480 | 7 => (-47960) | 8 => (-21376) | _ => 0
  | 3 => match j.val with | 0 => (-31724) | 1 => 139780 | 2 => 16760 | 3 => 139848 | 4 => 75572 | 5 => (-200220) | 6 => 16752 | 7 => (-200220) | 8 => 104112 | _ => 0
  | 4 => match j.val with | 0 => 2772 | 1 => 75540 | 2 => 23352 | 3 => 75572 | 4 => 65008 | 5 => (-148704) | 6 => 23360 | 7 => (-148704) | 8 => (-852) | _ => 0
  | 5 => match j.val with | 0 => 12012 | 1 => (-200148) | 2 => (-47960) | 3 => (-200220) | 4 => (-148704) | 5 => 354660 | 6 => (-47968) | 7 => 354620 | 8 => (-53248) | _ => 0
  | 6 => match j.val with | 0 => 8008 | 1 => 16744 | 2 => 10480 | 3 => 16752 | 4 => 23360 | 5 => (-47968) | 6 => 10516 | 7 => (-47968) | 8 => (-21392) | _ => 0
  | 7 => match j.val with | 0 => 12012 | 1 => (-200148) | 2 => (-47960) | 3 => (-200220) | 4 => (-148704) | 5 => 354620 | 6 => (-47968) | 7 => 354660 | 8 => (-53240) | _ => 0
  | 8 => match j.val with | 0 => (-70840) | 1 => 104120 | 2 => (-21376) | 3 => 104112 | 4 => (-852) | 5 => (-53248) | 6 => (-21392) | 7 => (-53240) | 8 => 212916 | _ => 0
  | _ => 0

private def q4T2_Q1 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 91204 | 1 => (-54964) | 2 => 47112 | 3 => (-59796) | 4 => 19932 | 5 => 4832 | 6 => 28388 | 7 => 0 | 8 => (-216232) | _ => 0
  | 1 => match j.val with | 0 => (-54964) | 1 => 112648 | 2 => 6012 | 3 => 13476 | 4 => (-80820) | 5 => 98608 | 6 => (-132164) | 7 => 0 | 8 => 164152 | _ => 0
  | 2 => match j.val with | 0 => 47112 | 1 => 6012 | 2 => 39320 | 3 => (-40688) | 4 => (-19492) | 5 => 46476 | 6 => (-35152) | 7 => 0 | 8 => (-97136) | _ => 0
  | 3 => match j.val with | 0 => (-59796) | 1 => 13476 | 2 => (-40688) | 3 => 45684 | 4 => 6476 | 5 => (-32024) | 6 => 14060 | 7 => 0 | 8 => 132232 | _ => 0
  | 4 => match j.val with | 0 => 19932 | 1 => (-80820) | 2 => (-19492) | 3 => 6476 | 4 => 63964 | 5 => (-86852) | 6 => 105800 | 7 => 0 | 8 => (-76528) | _ => 0
  | 5 => match j.val with | 0 => 4832 | 1 => 98608 | 2 => 46476 | 3 => (-32024) | 4 => (-86852) | 5 => 130008 | 6 => (-145464) | 7 => 0 | 8 => 31692 | _ => 0
  | 6 => match j.val with | 0 => 28388 | 1 => (-132164) | 2 => (-35152) | 3 => 14060 | 4 => 105800 | 5 => (-145464) | 6 => 175416 | 7 => 0 | 8 => (-116248) | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => (-216232) | 1 => 164152 | 2 => (-97136) | 3 => 132232 | 4 => (-76528) | 5 => 31692 | 6 => (-116248) | 7 => 0 | 8 => 527340 | _ => 0
  | _ => 0

private def q4T2_Q2 (i j : Fin 3) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 36 | 1 => 0 | 2 => 0 | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 36 | 2 => 0 | _ => 0
  | 2 => match j.val with | 0 => 0 | 1 => 0 | 2 => 36 | _ => 0
  | _ => 0

private def cert_q4T2 : Flag4Cert where
  q := 4
  kind := ObjKind.t2
  S := 40000
  sm := 4
  alphaS := 11800
  beta_q := 38865
  y_q := q4T2_y
  U0 := q4T2_U0
  U1 := q4T2_U1
  U2 := q4T2_U2
  Q0 := q4T2_Q0
  Q1 := q4T2_Q1
  Q2 := q4T2_Q2
  M0S := 354660
  M1S := 527340
  M2S := 36
  linPenS := 483925
  edgePenS := 0

private theorem q4T2_hQ0 : ∀ i j : Fin 9, cert_q4T2.Q0 i j = cert_q4T2.sm * dot9 (cert_q4T2.U0 i) (cert_q4T2.U0 j) := by decide
private theorem q4T2_hQ1 : ∀ i j : Fin 9, cert_q4T2.Q1 i j = cert_q4T2.sm * dot9 (cert_q4T2.U1 i) (cert_q4T2.U1 j) := by decide
private theorem q4T2_hQ2 : ∀ i j : Fin 3, cert_q4T2.Q2 i j = cert_q4T2.sm * dot3 (cert_q4T2.U2 i) (cert_q4T2.U2 j) := by decide
private theorem q4T2_hD0 : ∀ i : Fin 9, cert_q4T2.Q0 i i ≤ cert_q4T2.M0S := by decide
private theorem q4T2_hD1 : ∀ i : Fin 9, cert_q4T2.Q1 i i ≤ cert_q4T2.M1S := by decide
private theorem q4T2_hD2 : ∀ i : Fin 3, cert_q4T2.Q2 i i ≤ cert_q4T2.M2S := by decide
private theorem q4T2_hLin : ∀ t01 t02 t12 : Fin 3, hasTriTrit t01 t02 t12 = false →
    -cert_q4T2.linPenS ≤ cert_q4T2.y_q (idx27 t01 t02 t12) *
      ((cert_q4T2.q : ℤ) + 1 - (cert_q4T2.q : ℤ) * ((if t01 == 1 then 1 else 0) + (if t02 == 1 then 1 else 0))) := by decide
private theorem q4T2_hSlack : ∀ i : Fin 31, 0 ≤ symmSlackCode cert_q4T2 (canonCodes4 i) := by decide

/-! #### Certificate `q4Var` (`q = 4`, `M = 500`, `S = 1000000`, `alpha = -29/50`) -/

private def q4Var_y (i : Fin 27) : ℤ :=
  match i.val with | 0 => 1027125 | 1 => (-5676750) | 2 => (-5676750) | 3 => (-3969125) | 4 => 1145000 | 5 => (-11774000) | 6 => 4427250 | 7 => 25847625 | 8 => 4123500 | 9 => (-3969125) | 10 => (-11774000) | 11 => 1145000 | 12 => (-7999000) | 13 => (-1173625) | 14 => (-1173625) | 15 => 4067250 | 16 => 0 | 17 => (-6235125) | 18 => 4427250 | 19 => 4123500 | 20 => 25847625 | 21 => 4067250 | 22 => (-6235125) | 23 => 0 | 24 => 9392250 | 25 => 43106000 | 26 => 43106000 | _ => 0

private def q4Var_U0 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 265 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 1 => match j.val with | 0 => (-2202) | 1 => 119 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 2 => match j.val with | 0 => 145 | 1 => (-8) | 2 => 15 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 3 => match j.val with | 0 => (-2202) | 1 => 117 | 2 => (-1) | 3 => 22 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 4 => match j.val with | 0 => (-700) | 1 => 36 | 2 => 4 | 3 => 4 | 4 => 15 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 5 => match j.val with | 0 => 2920 | 1 => (-154) | 2 => (-2) | 3 => (-15) | 4 => (-3) | 5 => 23 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 6 => match j.val with | 0 => 145 | 1 => (-8) | 2 => (-2) | 3 => (-1) | 4 => 5 | 5 => (-1) | 6 => 14 | 7 => 0 | 8 => 0 | _ => 0
  | 7 => match j.val with | 0 => 2920 | 1 => (-154) | 2 => (-2) | 3 => (-15) | 4 => (-3) | 5 => 7 | 6 => (-2) | 7 => 22 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => (-1219) | 1 => 66 | 2 => 1 | 3 => 6 | 4 => 5 | 5 => (-3) | 6 => 0 | 7 => (-2) | 8 => 15 | _ => 0
  | _ => 0

private def q4Var_U1 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 170 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 1 => match j.val with | 0 => (-1561) | 1 => 1015 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 2 => match j.val with | 0 => 285 | 1 => (-126) | 2 => 19 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 3 => match j.val with | 0 => (-1957) | 1 => 2581 | 2 => 95 | 3 => 187 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 4 => match j.val with | 0 => 1120 | 1 => (-502) | 2 => 18 | 3 => 31 | 4 => 22 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 5 => match j.val with | 0 => 396 | 1 => (-1567) | 2 => (-97) | 3 => (-182) | 4 => (-12) | 5 => 26 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 6 => match j.val with | 0 => 578 | 1 => 343 | 2 => 52 | 3 => 98 | 4 => 12 | 5 => (-9) | 6 => 17 | 7 => 0 | 8 => 0 | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => (-792) | 1 => 309 | 2 => (-17) | 3 => (-24) | 4 => (-1) | 5 => 2 | 6 => (-2) | 7 => 17 | 8 => 0 | _ => 0
  | _ => 0

private def q4Var_U2 (i j : Fin 3) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 16 | 1 => 0 | 2 => 0 | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 16 | 2 => 0 | _ => 0
  | 2 => match j.val with | 0 => 0 | 1 => 0 | 2 => 16 | _ => 0
  | _ => 0

private def q4Var_Q0 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 280900 | 1 => (-2334120) | 2 => 153700 | 3 => (-2334120) | 4 => (-742000) | 5 => 3095200 | 6 => 153700 | 7 => 3095200 | 8 => (-1292140) | _ => 0
  | 1 => match j.val with | 0 => (-2334120) | 1 => 19451860 | 2 => (-1280968) | 3 => 19450908 | 4 => 6182736 | 5 => (-25792664) | 6 => (-1280968) | 7 => (-25792664) | 8 => 10768368 | _ => 0
  | 2 => match j.val with | 0 => 153700 | 1 => (-1280968) | 2 => 85256 | 3 => (-1280964) | 4 => (-406912) | 5 => 1698408 | 6 => 84236 | 7 => 1698408 | 8 => (-709072) | _ => 0
  | 3 => match j.val with | 0 => (-2334120) | 1 => 19450908 | 2 => (-1280964) | 3 => 19451912 | 4 => 6182784 | 5 => (-25792744) | 6 => (-1280984) | 7 => (-25792744) | 8 => 10768364 | _ => 0
  | 4 => match j.val with | 0 => (-742000) | 1 => 6182736 | 2 => (-406912) | 3 => 6182784 | 4 => 1966212 | 5 => (-8198628) | 6 => (-406900) | 7 => (-8198628) | 8 => 3423116 | _ => 0
  | 5 => match j.val with | 0 => 3095200 | 1 => (-25792664) | 2 => 1698408 | 3 => (-25792744) | 4 => (-8198628) | 5 => 34203532 | 6 => 1698452 | 7 => 34202060 | 8 => (-14279280) | _ => 0
  | 6 => match j.val with | 0 => 153700 | 1 => (-1280968) | 2 => 84236 | 3 => (-1280984) | 4 => (-406900) | 5 => 1698452 | 6 => 85264 | 7 => 1698404 | 8 => (-709052) | _ => 0
  | 7 => match j.val with | 0 => 3095200 | 1 => (-25792664) | 2 => 1698408 | 3 => (-25792744) | 4 => (-8198628) | 5 => 34202060 | 6 => 1698404 | 7 => 34203564 | 8 => (-14279264) | _ => 0
  | 8 => match j.val with | 0 => (-1292140) | 1 => 10768368 | 2 => (-709072) | 3 => 10768364 | 4 => 3423116 | 5 => (-14279280) | 6 => (-709052) | 7 => (-14279264) | 8 => 5962468 | _ => 0
  | _ => 0

private def q4Var_Q1 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 115600 | 1 => (-1061480) | 2 => 193800 | 3 => (-1330760) | 4 => 761600 | 5 => 269280 | 6 => 393040 | 7 => 0 | 8 => (-538560) | _ => 0
  | 1 => match j.val with | 0 => (-1061480) | 1 => 13867784 | 2 => (-2291100) | 3 => 22698368 | 4 => (-9031400) | 5 => (-8834644) | 6 => (-2216452) | 7 => 0 | 8 => 6199788 | _ => 0
  | 2 => match j.val with | 0 => 193800 | 1 => (-2291100) | 2 => 389848 | 3 => (-3524584) | 4 => 1531176 | 5 => 1233836 | 6 => 490000 | 7 => 0 | 8 => (-1059908) | _ => 0
  | 3 => match j.val with | 0 => (-1330760) | 1 => 22698368 | 2 => (-3524584) | 3 => 42141616 | 4 => (-13919980) | 5 => (-19450592) | 6 => (-890388) | 7 => 0 | 8 => 9365480 | _ => 0
  | 4 => match j.val with | 0 => 761600 | 1 => (-9031400) | 2 => 1531176 | 3 => (-13919980) | 4 => 6032692 | 5 => 4890008 | 6 => 1917648 | 7 => 0 | 8 => (-4172920) | _ => 0
  | 5 => match j.val with | 0 => 269280 | 1 => (-8834644) | 2 => 1233836 | 3 => (-19450592) | 4 => 4890008 | 5 => 10622632 | 6 => (-1327404) | 7 => 0 | 8 => (-3167016) | _ => 0
  | 6 => match j.val with | 0 => 393040 | 1 => (-2216452) | 2 => 490000 | 3 => (-890388) | 4 => 1917648 | 5 => (-1327404) | 6 => 1858220 | 7 => 0 | 8 => (-1420356) | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => (-538560) | 1 => 6199788 | 2 => (-1059908) | 3 => 9365480 | 4 => (-4172920) | 5 => (-3167016) | 6 => (-1420356) | 7 => 0 | 8 => 2895632 | _ => 0
  | _ => 0

private def q4Var_Q2 (i j : Fin 3) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 1024 | 1 => 0 | 2 => 0 | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 1024 | 2 => 0 | _ => 0
  | 2 => match j.val with | 0 => 0 | 1 => 0 | 2 => 1024 | _ => 0
  | _ => 0

private def cert_q4Var : Flag4Cert where
  q := 4
  kind := ObjKind.var
  S := 1000000
  sm := 4
  alphaS := (-580000)
  beta_q := (-2321750)
  y_q := q4Var_y
  U0 := q4Var_U0
  U1 := q4Var_U1
  U2 := q4Var_U2
  Q0 := q4Var_Q0
  Q1 := q4Var_Q1
  Q2 := q4Var_Q2
  M0S := 34203564
  M1S := 42141616
  M2S := 1024
  linPenS := 28383750
  edgePenS := 6965250

private theorem q4Var_hQ0 : ∀ i j : Fin 9, cert_q4Var.Q0 i j = cert_q4Var.sm * dot9 (cert_q4Var.U0 i) (cert_q4Var.U0 j) := by decide
private theorem q4Var_hQ1 : ∀ i j : Fin 9, cert_q4Var.Q1 i j = cert_q4Var.sm * dot9 (cert_q4Var.U1 i) (cert_q4Var.U1 j) := by decide
private theorem q4Var_hQ2 : ∀ i j : Fin 3, cert_q4Var.Q2 i j = cert_q4Var.sm * dot3 (cert_q4Var.U2 i) (cert_q4Var.U2 j) := by decide
private theorem q4Var_hD0 : ∀ i : Fin 9, cert_q4Var.Q0 i i ≤ cert_q4Var.M0S := by decide
private theorem q4Var_hD1 : ∀ i : Fin 9, cert_q4Var.Q1 i i ≤ cert_q4Var.M1S := by decide
private theorem q4Var_hD2 : ∀ i : Fin 3, cert_q4Var.Q2 i i ≤ cert_q4Var.M2S := by decide
private theorem q4Var_hLin : ∀ t01 t02 t12 : Fin 3, hasTriTrit t01 t02 t12 = false →
    -cert_q4Var.linPenS ≤ cert_q4Var.y_q (idx27 t01 t02 t12) *
      ((cert_q4Var.q : ℤ) + 1 - (cert_q4Var.q : ℤ) * ((if t01 == 1 then 1 else 0) + (if t02 == 1 then 1 else 0))) := by decide
private theorem q4Var_hSlack : ∀ i : Fin 31, 0 ≤ symmSlackCode cert_q4Var (canonCodes4 i) := by decide

/-! #### Certificate `q4E3` (`q = 4`, `M = 1000`, `S = 1000000`, `alpha = 3/50`) -/

private def q4E3_y (i : Fin 27) : ℤ :=
  match i.val with | 0 => (-98000) | 1 => (-98100) | 2 => (-98100) | 3 => (-490500) | 4 => (-477650) | 5 => (-490450) | 6 => (-98100) | 7 => (-98100) | 8 => (-31500) | 9 => (-490500) | 10 => (-490450) | 11 => (-477650) | 12 => (-286150) | 13 => (-882800) | 14 => (-882800) | 15 => (-490450) | 16 => 0 | 17 => (-490450) | 18 => (-98100) | 19 => (-31500) | 20 => (-98100) | 21 => (-490450) | 22 => (-490450) | 23 => 0 | 24 => (-74750) | 25 => (-98100) | 26 => (-98100) | _ => 0

private def q4E3_U0 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 14 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 14 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 2 => match j.val with | 0 => 0 | 1 => 0 | 2 => 14 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 3 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 14 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 4 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 14 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 5 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 14 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 6 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 14 | 7 => 0 | 8 => 0 | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 14 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 14 | _ => 0
  | _ => 0

private def q4E3_U1 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 14 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 14 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 2 => match j.val with | 0 => 0 | 1 => 0 | 2 => 14 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 3 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 14 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 4 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 14 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 5 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 14 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 6 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 14 | 7 => 0 | 8 => 0 | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 14 | 8 => 0 | _ => 0
  | _ => 0

private def q4E3_U2 (i j : Fin 3) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 917 | 1 => 0 | 2 => 0 | _ => 0
  | 1 => match j.val with | 0 => (-896) | 1 => 173 | 2 => 0 | _ => 0
  | 2 => match j.val with | 0 => (-753) | 1 => (-170) | 2 => 28 | _ => 0
  | _ => 0

private def q4E3_Q0 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 196 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 196 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 2 => match j.val with | 0 => 0 | 1 => 0 | 2 => 196 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 3 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 196 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 4 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 196 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 5 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 196 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 6 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 196 | 7 => 0 | 8 => 0 | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 196 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 196 | _ => 0
  | _ => 0

private def q4E3_Q1 (i j : Fin 9) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 196 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 196 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 2 => match j.val with | 0 => 0 | 1 => 0 | 2 => 196 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 3 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 196 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 4 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 196 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 5 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 196 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 6 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 196 | 7 => 0 | 8 => 0 | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
  | 8 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 196 | _ => 0
  | _ => 0

private def q4E3_Q2 (i j : Fin 3) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 840889 | 1 => (-821632) | 2 => (-690501) | _ => 0
  | 1 => match j.val with | 0 => (-821632) | 1 => 832745 | 2 => 645278 | _ => 0
  | 2 => match j.val with | 0 => (-690501) | 1 => 645278 | 2 => 596693 | _ => 0
  | _ => 0

private def cert_q4E3 : Flag4Cert where
  q := 4
  kind := ObjKind.e3
  S := 1000000
  sm := 1
  alphaS := 60000
  beta_q := 0
  y_q := q4E3_y
  U0 := q4E3_U0
  U1 := q4E3_U1
  U2 := q4E3_U2
  Q0 := q4E3_Q0
  Q1 := q4E3_Q1
  Q2 := q4E3_Q2
  M0S := 196
  M1S := 196
  M2S := 840889
  linPenS := 490500
  edgePenS := 0

private theorem q4E3_hQ0 : ∀ i j : Fin 9, cert_q4E3.Q0 i j = cert_q4E3.sm * dot9 (cert_q4E3.U0 i) (cert_q4E3.U0 j) := by decide
private theorem q4E3_hQ1 : ∀ i j : Fin 9, cert_q4E3.Q1 i j = cert_q4E3.sm * dot9 (cert_q4E3.U1 i) (cert_q4E3.U1 j) := by decide
private theorem q4E3_hQ2 : ∀ i j : Fin 3, cert_q4E3.Q2 i j = cert_q4E3.sm * dot3 (cert_q4E3.U2 i) (cert_q4E3.U2 j) := by decide
private theorem q4E3_hD0 : ∀ i : Fin 9, cert_q4E3.Q0 i i ≤ cert_q4E3.M0S := by decide
private theorem q4E3_hD1 : ∀ i : Fin 9, cert_q4E3.Q1 i i ≤ cert_q4E3.M1S := by decide
private theorem q4E3_hD2 : ∀ i : Fin 3, cert_q4E3.Q2 i i ≤ cert_q4E3.M2S := by decide
private theorem q4E3_hLin : ∀ t01 t02 t12 : Fin 3, hasTriTrit t01 t02 t12 = false →
    -cert_q4E3.linPenS ≤ cert_q4E3.y_q (idx27 t01 t02 t12) *
      ((cert_q4E3.q : ℤ) + 1 - (cert_q4E3.q : ℤ) * ((if t01 == 1 then 1 else 0) + (if t02 == 1 then 1 else 0))) := by decide
private theorem q4E3_hSlack : ∀ i : Fin 31, 0 ≤ symmSlackCode cert_q4E3 (canonCodes4 i) := by decide

/-! ### Section 8: Public Headline Theorems (Exact Finite-`n` Factor 3a Flag-4 Bounds) -/

private theorem master_q3T2 {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (((V.card : ℤ) - 3) * 46800 - 1090467) ≤
      sum4Z V (fun u v w z => objCode ObjKind.t2 3 120000 (code4 D u v w z)) := by
  have h := flag4_master_int cert_q3T2 (by decide) hs free reg order
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    q3T2_hQ0 q3T2_hQ1 q3T2_hQ2 q3T2_hD0 q3T2_hD1 q3T2_hD2 q3T2_hLin
    (symmSlack_nonneg_of_canon3 cert_q3T2 free q3T2_hSlack)
  simpa [cert_q3T2] using h

private theorem master_q3EAR {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (((V.card : ℤ) - 3) * (-642000) - 50801520) ≤
      sum4Z V (fun u v w z => objCode ObjKind.eAR 3 3000000 (code4 D u v w z)) := by
  have h := flag4_master_int cert_q3EAR (by decide) hs free reg order
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    q3EAR_hQ0 q3EAR_hQ1 q3EAR_hQ2 q3EAR_hD0 q3EAR_hD1 q3EAR_hD2 q3EAR_hLin
    (symmSlack_nonneg_of_canon3 cert_q3EAR free q3EAR_hSlack)
  simpa [cert_q3EAR] using h

private theorem master_q3Var {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (((V.card : ℤ) - 3) * (-7800) - 1136107) ≤
      sum4Z V (fun u v w z => objCode ObjKind.var 3 30000 (code4 D u v w z)) := by
  have h := flag4_master_int cert_q3Var (by decide) hs free reg order
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    q3Var_hQ0 q3Var_hQ1 q3Var_hQ2 q3Var_hD0 q3Var_hD1 q3Var_hD2 q3Var_hLin
    (symmSlack_nonneg_of_canon3 cert_q3Var free q3Var_hSlack)
  simpa [cert_q3Var] using h

private theorem master_q4T2 {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) :
    (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (((V.card : ℤ) - 3) * 11800 - 1365961) ≤
      sum4Z V (fun u v w z => objCode ObjKind.t2 4 40000 (code4 D u v w z)) := by
  have h := flag4_master_int cert_q4T2 (by decide) hs free reg order
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    q4T2_hQ0 q4T2_hQ1 q4T2_hQ2 q4T2_hD0 q4T2_hD1 q4T2_hD2 q4T2_hLin
    (symmSlack_nonneg_of_canon4 cert_q4T2 free q4T2_hSlack)
  simpa [cert_q4T2] using h

private theorem master_q4Var {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) :
    (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (((V.card : ℤ) - 3) * (-580000) - 111695204) ≤
      sum4Z V (fun u v w z => objCode ObjKind.var 4 1000000 (code4 D u v w z)) := by
  have h := flag4_master_int cert_q4Var (by decide) hs free reg order
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    q4Var_hQ0 q4Var_hQ1 q4Var_hQ2 q4Var_hD0 q4Var_hD1 q4Var_hD2 q4Var_hLin
    (symmSlack_nonneg_of_canon4 cert_q4Var free q4Var_hSlack)
  simpa [cert_q4Var] using h

private theorem master_q4E3 {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) :
    (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (((V.card : ℤ) - 3) * 60000 - 1331781) ≤
      sum4Z V (fun u v w z => objCode ObjKind.e3 4 1000000 (code4 D u v w z)) := by
  have h := flag4_master_int cert_q4E3 (by decide) hs free reg order
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    q4E3_hQ0 q4E3_hQ1 q4E3_hQ2 q4E3_hD0 q4E3_hD1 q4E3_hD2 q4E3_hLin
    (symmSlack_nonneg_of_canon4 cert_q4E3 free q4E3_hSlack)
  simpa [cert_q4E3] using h

/-- **Theorem 1 (`flag4_q3_t2_int`)**: Exact integer 4-vertex Flag Algebra lower bound on transitive
triangles for every `QFree 3`, `s`-out-regular tight host (`V.card = 3 * (s - 1) + 2`, `2 ≤ s`). -/
theorem flag4_q3_t2_int {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (5200 * ((V.card : ℤ) - 3) - 121163) ≤
      120000 * ((V.card : ℤ) - 3) * (totalTransTri D V : ℤ) := by
  have hn4 : 4 ≤ V.card := by omega
  have h := master_q3T2 hs free reg order
  rw [sum4Z_obj_t2 (by omega) hn4 free] at h
  push_cast at h
  have hL : (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (((V.card : ℤ) - 3) * 46800 - 1090467) =
      9 * ((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
        (5200 * ((V.card : ℤ) - 3) - 121163)) := by ring
  have hR : (3 : ℤ) * 3 * 120000 * ((V.card : ℤ) - 3) * (totalTransTri D V : ℤ) =
      9 * (120000 * ((V.card : ℤ) - 3) * (totalTransTri D V : ℤ)) := by ring
  linarith

/-- **Theorem 1Q (`flag4_q3_t2_bound`)**: Rational form `39/100 - (363489/40000) / (n - 3) ≤ 9 * t2_dens`. -/
theorem flag4_q3_t2_bound {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    (39 / 100 - (363489 / 40000 : ℚ) / ((V.card : ℚ) - 3)) *
      (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) ≤
      9 * (totalTransTri D V : ℚ) := by
  have hn4 : 4 ≤ V.card := by omega
  have hn3 : (0 : ℚ) < (V.card : ℚ) - 3 := by
    have : (4 : ℚ) ≤ (V.card : ℚ) := by exact_mod_cast hn4
    linarith
  have hi : ((V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) *
      (5200 * ((V.card : ℚ) - 3) - 121163)) ≤
      120000 * ((V.card : ℚ) - 3) * (totalTransTri D V : ℚ) := by
    exact_mod_cast flag4_q3_t2_int hs free reg order
  have hmul :
      ((39 / 100 - (363489 / 40000 : ℚ) / ((V.card : ℚ) - 3)) *
        (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2)) * ((V.card : ℚ) - 3) ≤
      (9 * (totalTransTri D V : ℚ)) * ((V.card : ℚ) - 3) := by
    have hL :
        ((39 / 100 - (363489 / 40000 : ℚ) / ((V.card : ℚ) - 3)) *
          (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2)) * ((V.card : ℚ) - 3) =
        (9 / 120000 : ℚ) * ((V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) *
          (5200 * ((V.card : ℚ) - 3) - 121163)) := by
      field_simp [ne_of_gt hn3]; ring
    have hR : (9 * (totalTransTri D V : ℚ)) * ((V.card : ℚ) - 3) =
        (9 / 120000 : ℚ) * (120000 * ((V.card : ℚ) - 3) * (totalTransTri D V : ℚ)) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right hmul hn3

/-- **Theorem 2 (`flag4_q3_eAR_int`)**: Exact integer 4-vertex Flag Algebra upper bound on
`∑_p e(A_p, R_p)` for every `QFree 3`, `s`-out-regular tight host (`V.card = 3 * (s - 1) + 2`, `2 ≤ s`). -/
theorem flag4_q3_eAR_int {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    112500 * ((V.card : ℤ) - 3) * (totalEAR D V : ℤ) ≤
      (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
        (2675 * ((V.card : ℤ) - 3) + 211673) := by
  have hn4 : 4 ≤ V.card := by omega
  have h := master_q3EAR hs free reg order
  rw [sum4Z_obj_eAR (by omega) hn4 free] at h
  push_cast at h
  have hL : (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (((V.card : ℤ) - 3) * (-642000) - 50801520) =
      -(240 * ((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
        (2675 * ((V.card : ℤ) - 3) + 211673))) := by ring
  have hR : -((3 : ℤ) * 3 * 3000000 * ((V.card : ℤ) - 3) * (totalEAR D V : ℤ)) =
      -(240 * (112500 * ((V.card : ℤ) - 3) * (totalEAR D V : ℤ))) := by ring
  linarith

/-- **Theorem 2Q (`flag4_q3_eAR_bound`)**: Direct all-`s` kill threshold
`9 * eAR_dens ≤ 107/500 + (211673/12500) / (n - 3)`. -/
theorem flag4_q3_eAR_bound {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    9 * (totalEAR D V : ℚ) ≤
      (107 / 500 + (211673 / 12500 : ℚ) / ((V.card : ℚ) - 3)) *
        (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) := by
  have hn4 : 4 ≤ V.card := by omega
  have hn3 : (0 : ℚ) < (V.card : ℚ) - 3 := by
    have : (4 : ℚ) ≤ (V.card : ℚ) := by exact_mod_cast hn4
    linarith
  have hi : (112500 * ((V.card : ℚ) - 3) * (totalEAR D V : ℚ)) ≤
      (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) *
        (2675 * ((V.card : ℚ) - 3) + 211673) := by
    exact_mod_cast flag4_q3_eAR_int hs free reg order
  have hmul :
      (9 * (totalEAR D V : ℚ)) * ((V.card : ℚ) - 3) ≤
      ((107 / 500 + (211673 / 12500 : ℚ) / ((V.card : ℚ) - 3)) *
        (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2)) * ((V.card : ℚ) - 3) := by
    have hL : (9 * (totalEAR D V : ℚ)) * ((V.card : ℚ) - 3) =
        (9 / 112500 : ℚ) * (112500 * ((V.card : ℚ) - 3) * (totalEAR D V : ℚ)) := by ring
    have hR :
        ((107 / 500 + (211673 / 12500 : ℚ) / ((V.card : ℚ) - 3)) *
          (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2)) * ((V.card : ℚ) - 3) =
        (9 / 112500 : ℚ) * ((V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) *
          (2675 * ((V.card : ℚ) - 3) + 211673)) := by
      field_simp [ne_of_gt hn3]; ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right hmul hn3

/-- **Theorem 3 (`flag4_q3_inPair_int`)**: Exact integer 4-vertex Flag Algebra upper bound on
`∑_p a_p (a_p - 1)` for every `QFree 3`, `s`-out-regular tight host (`V.card = 3 * (s - 1) + 2`, `2 ≤ s`). -/
theorem flag4_q3_inPair_int {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    270000 * ((V.card : ℤ) - 3) * (totalInPair D V : ℤ) ≤
      (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
        (37800 * ((V.card : ℤ) - 3) + 1136107) := by
  have hn4 : 4 ≤ V.card := by omega
  have h := master_q3Var hs free reg order
  rw [sum4Z_obj_var (by omega) hn4 free] at h
  push_cast at h
  have hdiff :
      (30000 * (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) -
        (3 : ℤ) * 3 * 30000 * ((V.card : ℤ) - 3) * (totalInPair D V : ℤ)) -
      (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
        (((V.card : ℤ) - 3) * (-7800) - 1136107) =
      1 * ((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
        (37800 * ((V.card : ℤ) - 3) + 1136107) -
        270000 * ((V.card : ℤ) - 3) * (totalInPair D V : ℤ)) := by ring
  linarith

/-- **Theorem 3Q (`flag4_q3_inPair_bound`)**: Rational form `9 * in2_dens ≤ 63/50 + (1136107/30000) / (n - 3)`. -/
theorem flag4_q3_inPair_bound {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    9 * (totalInPair D V : ℚ) ≤
      (63 / 50 + (1136107 / 30000 : ℚ) / ((V.card : ℚ) - 3)) *
        (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) := by
  have hn4 : 4 ≤ V.card := by omega
  have hn3 : (0 : ℚ) < (V.card : ℚ) - 3 := by
    have : (4 : ℚ) ≤ (V.card : ℚ) := by exact_mod_cast hn4
    linarith
  have hi : (270000 * ((V.card : ℚ) - 3) * (totalInPair D V : ℚ)) ≤
      (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) *
        (37800 * ((V.card : ℚ) - 3) + 1136107) := by
    exact_mod_cast flag4_q3_inPair_int hs free reg order
  have hmul :
      (9 * (totalInPair D V : ℚ)) * ((V.card : ℚ) - 3) ≤
      ((63 / 50 + (1136107 / 30000 : ℚ) / ((V.card : ℚ) - 3)) *
        (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2)) * ((V.card : ℚ) - 3) := by
    have hL : (9 * (totalInPair D V : ℚ)) * ((V.card : ℚ) - 3) =
        (9 / 270000 : ℚ) * (270000 * ((V.card : ℚ) - 3) * (totalInPair D V : ℚ)) := by ring
    have hR :
        ((63 / 50 + (1136107 / 30000 : ℚ) / ((V.card : ℚ) - 3)) *
          (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2)) * ((V.card : ℚ) - 3) =
        (9 / 270000 : ℚ) * ((V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) *
          (37800 * ((V.card : ℚ) - 3) + 1136107)) := by
      field_simp [ne_of_gt hn3]; ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right hmul hn3

/-- **Theorem 4 (`flag4_q4_t2_int`)**: Exact integer 4-vertex Flag Algebra lower bound on transitive
triangles for every `QFree 4`, `s`-out-regular tight host (`V.card = 4 * (s - 1) + 2`, `2 ≤ s`). -/
theorem flag4_q4_t2_int {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) :
    (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (11800 * ((V.card : ℤ) - 3) - 1365961) ≤
      640000 * ((V.card : ℤ) - 3) * (totalTransTri D V : ℤ) := by
  have hn4 : 4 ≤ V.card := by omega
  have h := master_q4T2 hs free reg order
  rw [sum4Z_obj_t2 (by omega) hn4 free] at h
  push_cast at h
  have hL : (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (((V.card : ℤ) - 3) * 11800 - 1365961) =
      1 * ((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
        (11800 * ((V.card : ℤ) - 3) - 1365961)) := by ring
  have hR : (4 : ℤ) * 4 * 40000 * ((V.card : ℤ) - 3) * (totalTransTri D V : ℤ) =
      1 * (640000 * ((V.card : ℤ) - 3) * (totalTransTri D V : ℤ)) := by ring
  linarith

/-- **Theorem 4Q (`flag4_q4_t2_bound`)**: Rational form `59/200 - (1365961/40000) / (n - 3) ≤ 16 * t2_dens`. -/
theorem flag4_q4_t2_bound {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) :
    (59 / 200 - (1365961 / 40000 : ℚ) / ((V.card : ℚ) - 3)) *
      (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) ≤
      16 * (totalTransTri D V : ℚ) := by
  have hn4 : 4 ≤ V.card := by omega
  have hn3 : (0 : ℚ) < (V.card : ℚ) - 3 := by
    have : (4 : ℚ) ≤ (V.card : ℚ) := by exact_mod_cast hn4
    linarith
  have hi : ((V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) *
      (11800 * ((V.card : ℚ) - 3) - 1365961)) ≤
      640000 * ((V.card : ℚ) - 3) * (totalTransTri D V : ℚ) := by
    exact_mod_cast flag4_q4_t2_int hs free reg order
  have hmul :
      ((59 / 200 - (1365961 / 40000 : ℚ) / ((V.card : ℚ) - 3)) *
        (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2)) * ((V.card : ℚ) - 3) ≤
      (16 * (totalTransTri D V : ℚ)) * ((V.card : ℚ) - 3) := by
    have hL :
        ((59 / 200 - (1365961 / 40000 : ℚ) / ((V.card : ℚ) - 3)) *
          (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2)) * ((V.card : ℚ) - 3) =
        (16 / 640000 : ℚ) * ((V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) *
          (11800 * ((V.card : ℚ) - 3) - 1365961)) := by
      field_simp [ne_of_gt hn3]; ring
    have hR : (16 * (totalTransTri D V : ℚ)) * ((V.card : ℚ) - 3) =
        (16 / 640000 : ℚ) * (640000 * ((V.card : ℚ) - 3) * (totalTransTri D V : ℚ)) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right hmul hn3

/-- **Theorem 5 (`flag4_q4_inPair_int`)**: Exact integer 4-vertex Flag Algebra upper bound on
`∑_p a_p (a_p - 1)` for every `QFree 4`, `s`-out-regular tight host (`V.card = 4 * (s - 1) + 2`, `2 ≤ s`). -/
theorem flag4_q4_inPair_int {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) :
    4000000 * ((V.card : ℤ) - 3) * (totalInPair D V : ℤ) ≤
      (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
        (395000 * ((V.card : ℤ) - 3) + 27923801) := by
  have hn4 : 4 ≤ V.card := by omega
  have h := master_q4Var hs free reg order
  rw [sum4Z_obj_var (by omega) hn4 free] at h
  push_cast at h
  have hdiff :
      (1000000 * (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) -
        (4 : ℤ) * 4 * 1000000 * ((V.card : ℤ) - 3) * (totalInPair D V : ℤ)) -
      (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
        (((V.card : ℤ) - 3) * (-580000) - 111695204) =
      4 * ((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
        (395000 * ((V.card : ℤ) - 3) + 27923801) -
        4000000 * ((V.card : ℤ) - 3) * (totalInPair D V : ℤ)) := by ring
  linarith

/-- **Theorem 5Q (`flag4_q4_inPair_bound`)**: Rational form `16 * in2_dens ≤ 79/50 + (27923801/250000) / (n - 3)`. -/
theorem flag4_q4_inPair_bound {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) :
    16 * (totalInPair D V : ℚ) ≤
      (79 / 50 + (27923801 / 250000 : ℚ) / ((V.card : ℚ) - 3)) *
        (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) := by
  have hn4 : 4 ≤ V.card := by omega
  have hn3 : (0 : ℚ) < (V.card : ℚ) - 3 := by
    have : (4 : ℚ) ≤ (V.card : ℚ) := by exact_mod_cast hn4
    linarith
  have hi : (4000000 * ((V.card : ℚ) - 3) * (totalInPair D V : ℚ)) ≤
      (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) *
        (395000 * ((V.card : ℚ) - 3) + 27923801) := by
    exact_mod_cast flag4_q4_inPair_int hs free reg order
  have hmul :
      (16 * (totalInPair D V : ℚ)) * ((V.card : ℚ) - 3) ≤
      ((79 / 50 + (27923801 / 250000 : ℚ) / ((V.card : ℚ) - 3)) *
        (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2)) * ((V.card : ℚ) - 3) := by
    have hL : (16 * (totalInPair D V : ℚ)) * ((V.card : ℚ) - 3) =
        (16 / 4000000 : ℚ) * (4000000 * ((V.card : ℚ) - 3) * (totalInPair D V : ℚ)) := by ring
    have hR :
        ((79 / 50 + (27923801 / 250000 : ℚ) / ((V.card : ℚ) - 3)) *
          (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2)) * ((V.card : ℚ) - 3) =
        (16 / 4000000 : ℚ) * ((V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) *
          (395000 * ((V.card : ℚ) - 3) + 27923801)) := by
      field_simp [ne_of_gt hn3]; ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right hmul hn3

/-- **Theorem 6 (`flag4_q4_e3_hompe_int`)**: Quantitative Hompe `α ≥ 3` integer bound on every
`QFree 4`, `s`-out-regular tight host (`V.card = 4 * (s - 1) + 2`, `2 ≤ s`, ZERO `NoHost` needed!). -/
theorem flag4_q4_e3_hompe_int {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) :
    (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (60000 * ((V.card : ℤ) - 3) - 1331781) ≤
      1000000 * ((V.card : ℤ) - 3) * (totalIndep3 D V : ℤ) := by
  have hn4 : 4 ≤ V.card := by omega
  have h := master_q4E3 hs free reg order
  rw [sum4Z_obj_e3 hn4] at h
  have hL : (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (((V.card : ℤ) - 3) * 60000 - 1331781) =
      1 * ((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
        (60000 * ((V.card : ℤ) - 3) - 1331781)) := by ring
  have hR : 1000000 * ((V.card : ℤ) - 3) * (totalIndep3 D V : ℤ) =
      1 * (1000000 * ((V.card : ℤ) - 3) * (totalIndep3 D V : ℤ)) := by ring
  linarith

/-- **Theorem 6Q (`flag4_q4_e3_hompe_bound`)**: Rational form `3/50 - (1331781/1000000) / (n - 3) ≤ P(E_3)`. -/
theorem flag4_q4_e3_hompe_bound {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) :
    (3 / 50 - (1331781 / 1000000 : ℚ) / ((V.card : ℚ) - 3)) *
      (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) ≤
      (totalIndep3 D V : ℚ) := by
  have hn4 : 4 ≤ V.card := by omega
  have hn3 : (0 : ℚ) < (V.card : ℚ) - 3 := by
    have : (4 : ℚ) ≤ (V.card : ℚ) := by exact_mod_cast hn4
    linarith
  have hi : ((V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) *
      (60000 * ((V.card : ℚ) - 3) - 1331781)) ≤
      1000000 * ((V.card : ℚ) - 3) * (totalIndep3 D V : ℚ) := by
    exact_mod_cast flag4_q4_e3_hompe_int hs free reg order
  have hmul :
      ((3 / 50 - (1331781 / 1000000 : ℚ) / ((V.card : ℚ) - 3)) *
        (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2)) * ((V.card : ℚ) - 3) ≤
      (totalIndep3 D V : ℚ) * ((V.card : ℚ) - 3) := by
    have hL :
        ((3 / 50 - (1331781 / 1000000 : ℚ) / ((V.card : ℚ) - 3)) *
          (V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2)) * ((V.card : ℚ) - 3) =
        (1 / 1000000 : ℚ) * ((V.card : ℚ) * ((V.card : ℚ) - 1) * ((V.card : ℚ) - 2) *
          (60000 * ((V.card : ℚ) - 3) - 1331781)) := by
      field_simp [ne_of_gt hn3]; ring
    have hR : (totalIndep3 D V : ℚ) * ((V.card : ℚ) - 3) =
        (1 / 1000000 : ℚ) * (1000000 * ((V.card : ℚ) - 3) * (totalIndep3 D V : ℚ)) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right hmul hn3

/-- **Corollary 6 (`flag4_q4_exists_indep3_of_ge_seven`)**:
Every `QFree 4`, `s`-out-regular tight host (`V.card = 4 * (s - 1) + 2`) with `7 ≤ s`
(ZERO `NoHost` required!) contains an independent set of size 3 (`α(G) ≥ 3`). -/
theorem flag4_q4_exists_indep3_of_ge_seven {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 7 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) :
    ∃ u ∈ V, ∃ v ∈ V, ∃ w ∈ V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      D u v ≠ true ∧ D v u ≠ true ∧ D u w ≠ true ∧ D w u ≠ true ∧
      D v w ≠ true ∧ D w v ≠ true := by
  have hi := flag4_q4_e3_hompe_int (by omega) free reg order
  have hn26 : 26 ≤ V.card := by omega
  have hpos_lhs : (0 : ℤ) < (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) *
      (60000 * ((V.card : ℤ) - 3) - 1331781) := by
    have h1 : (0 : ℤ) < (V.card : ℤ) := by omega
    have h2 : (0 : ℤ) < (V.card : ℤ) - 1 := by omega
    have h3 : (0 : ℤ) < (V.card : ℤ) - 2 := by omega
    have h4 : (0 : ℤ) < 60000 * ((V.card : ℤ) - 3) - 1331781 := by omega
    positivity
  have hpos_rhs : (0 : ℤ) < 1000000 * ((V.card : ℤ) - 3) * (totalIndep3 D V : ℤ) :=
    lt_of_lt_of_le hpos_lhs hi
  have htot_pos : 0 < totalIndep3 D V := by
    by_contra h0
    have hz : totalIndep3 D V = 0 := by omega
    rw [hz] at hpos_rhs
    simp at hpos_rhs
  unfold totalIndep3 at htot_pos
  obtain ⟨u, hu, hu_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt htot_pos)
  obtain ⟨v, hv, hv_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_pos
  obtain ⟨w, hw, hw_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv_pos
  have hvV : v ∈ V := (Finset.mem_erase.mp hv).2
  have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
  have hwV : w ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
  have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
  have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
  by_cases hind : D u v ≠ true ∧ D v u ≠ true ∧ D u w ≠ true ∧ D w u ≠ true ∧
      D v w ≠ true ∧ D w v ≠ true
  · exact ⟨u, hu, v, hvV, w, hwV, hvu.symm, hwu.symm, hwv.symm, hind⟩
  · simp only [hind, ↓reduceIte] at hw_pos
    exact absurd rfl hw_pos

/-! ### Axiom Audits -/

ch_catalog_axioms flag4_q3_t2_int
ch_catalog_axioms flag4_q3_t2_bound
ch_catalog_axioms flag4_q3_eAR_int
ch_catalog_axioms flag4_q3_eAR_bound
ch_catalog_axioms flag4_q3_inPair_int
ch_catalog_axioms flag4_q3_inPair_bound
ch_catalog_axioms flag4_q4_t2_int
ch_catalog_axioms flag4_q4_t2_bound
ch_catalog_axioms flag4_q4_inPair_int
ch_catalog_axioms flag4_q4_inPair_bound
ch_catalog_axioms flag4_q4_e3_hompe_int
ch_catalog_axioms flag4_q4_e3_hompe_bound
ch_catalog_axioms flag4_q4_exists_indep3_of_ge_seven

end LeanCH.BR.Closure.Flag4RationalSOSClosure
