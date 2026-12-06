import checkpoints.fisher_ssnc.EndpointMixtures
import checkpoints.fisher_ssnc.AllQGrowth
import checkpoints.fisher_ssnc.LocalHeads
import checkpoints.gate6.MissedTargetReplay
import checkpoints.shen_extension.Factor3aCorePack
import checkpoints.shen_extension.Factor3aPowerAndJensen
import checkpoints.shen_extension.IndependenceAndGirthCatalog
import checkpoints.shen_extension.HompeAndKernelShellBridge
import checkpoints.shen_extension.CatalogRuleRegistration

/-!
# All-`3 ≤ q` Parametric Fisher Endpoint Cuts & `q = 3` Bucket A/B Lifts (`AllQEndpointAndQ3Lifts.lean`, Module #33)

Zero-`sorry`, zero-`native_decide`, `autoImplicit = false` Lean 4.35.0 formalization of Items #1–#7
from `q3_generalization_audit.md`:

## Headline Lifts
1. **All 8 Fisher `Endpoint*` Cut & Moment Rules lifted from `c = 3` to general `0 ≤ c` / ALL `2 ≤ q`:**
   - `endpoint_missing_cut_all_c`: `(c - 1) + w u ≤ c ^ 2 * weight w (Missing · u)`
   - `endpoint_cut_moment_all_c`: `(3 * c - 1) * (∑ w) + (c - 1) ^ 2 * (∑ w ^ 2) ≤ c ^ 2 * (∑ w) ^ 2`
   - `endpoint_neighbor_escape_all_c`: parametric overlap + escape + missing bound
   - `endpoint_surplus_missing_all_c`: `(c - 1) + w u - r u ≤ c ^ 2 * weight w (Missing · u)`
   - `endpoint_surplus_moment_all_c`: `(3 * c - 1) * (∑ w) + (c - 1) ^ 2 * (∑ w ^ 2) + (2 * c - 1) * (∑ w * r) ≤ c ^ 2 * (∑ w) ^ 2`
   - `endpoint_third_layer_all_c` & `endpoint_qth_layer_all_q`: full `(q - 2)`-layer proper-child cut under `ShortFree A q`
   - `endpoint_shared_neighbor_all_c`: `(c - 1) * b i + W i u - r i u + c * ∑ p v * r i v ≤ c ^ 2 * weight (W i) (Missing · u)`
   - `endpoint_mixture_cuts_all_q`: full convex mixture of corrected inverse rows for ALL `2 ≤ q`!
2. **Zero-Split Tight-Regular `PairCover` & Full `(q - 2)`-Step Biclique Caps (ALL `3 ≤ q`, ZERO `AtTriangle`!):**
   - `all_q_in_O_head_cap` & `carrier_all_q_in_O_head_cap`: `(inN D (outN D V p) x).card + 4 ≤ (inN D V x).card`
   - `all_q_him_cap` & `carrier_all_q_him_cap`: `2 * |outN(inN p, w)| + |inN(inN p, w)| + 4 ≤ 2 * |inN p|`
   - `k_fold_all_q_biclique_cap` & `carrier_all_q_biclique_cap`:
     `q ^ (q - 2) * (T.card + k) + (q - 1) ^ (q - 2) * P.card + q ^ (q - 1) ≤ (q - 1) ^ (q - 2) * (q * s + 1)`
     (`3|T| + 2|P| + 3k + 7 ≤ 6s` at `q = 3`; `16|T| + 9|P| + 16k + 55 ≤ 36s` at `q = 4`; `125|T| + 64|P| + 125k + 561 ≤ 320s` at `q = 5`!)
3. **All-`3 ≤ q` Combinatorial / Growth / `three_free`-Retiring Lifts:**
   - `shortest_cycle_nonadj_savings_all_q` & `carrier_shortest_cycle_nonadj_savings_all_q`:
     `2 * ∑_{u ∈ A} |inN D A u| + (q + 1) * (q - 2) ≤ |A| * (|A| - 1)` (`+4` at `q=3`, `+10` at `q=4`, `+18` at `q=5`!)
   - `carrier_all_q_stable_blocks_cap`: `¬HasIndepSet D V (2 * ((q + 1) / 2)) → X.card + Y.card + r ≤ V.card`
   - `qfree_ge_three_degree_vertex`, `outFork_exists_sink_all_q`, `law_of_noOutFork_all_q` (retiring `CatalogSync.three_free`!)
   - `ch_all_q_counterexample_low_indegree` & `singleton_closes_of_smaller_all_q`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.AllQEndpointAndQ3Lifts

open Classical

/-! ### Section 1 — All 8 Parametric Fisher `Endpoint*` Cut & Moment Rules (`0 ≤ c` / ALL `2 ≤ q`) -/

section ParametricFisherEndpoints

open OAI.SeymourSecondNeighborhood LeanCH.BR.FiniteDual LeanCH.Fisher LeanCH.Fisher.Growth
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Parametric missing-neighbor cut for any `0 ≤ c` (`c = 3` recovers `endpoint_missing_cut`). -/
theorem endpoint_missing_cut_all_c {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    {w : V → ℝ} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i)
    (eq : ∀ i, w i + c * weight w (A i) = 1)
    (proper : ProperEndpointRows A c w) (u : V) (out : ∃ v, A u v) :
    (c - 1) + w u ≤ c ^ 2 * weight w (fun j => Missing A j u) := by
  let S := image A {u}
  have mem {z} : z ∈ S ↔ A u z := by simp [S]
  have exclude : u ∉ S := fun h => ori u u (mem.mp h) (mem.mp h)
  have ne : S.Nonempty := out.elim (fun z hz => ⟨z, mem.mpr hz⟩)
  have cut := endpoint_external_boundary hw hc eq proper S ne
    (fun h => exclude (h ▸ Finset.mem_univ u))
  have sub : image A S \ S ⊆ Finset.univ.filter (fun j => Missing A j u) := by
    intro j hj
    obtain ⟨hit, miss⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨z, hz, zj⟩ := mem_image.mp hit
    have uz := mem.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ju => ori u z uz (ju ▸ zj),
      tri u z j uz zj, fun uj => miss (mem.mpr uj)⟩
  have first : mass w S = weight w (A u) := by
    rw [mass_weight]; congr 1; ext z; simp [S]
  rw [first] at cut
  have b := mass_mono hw sub
  rw [← mass_weight] at b
  have h1 : c * 1 ≤ c * (weight w (A u) + c * mass w (image A S \ S)) :=
    mul_le_mul_of_nonneg_left cut hc
  have h2 : c ^ 2 * mass w (image A S \ S) ≤ c ^ 2 * weight w (fun j => Missing A j u) :=
    mul_le_mul_of_nonneg_left b (sq_nonneg c)
  have h3 : c * weight w (A u) = 1 - w u := by linarith only [eq u]
  nlinarith only [h1, h2, h3]

/-- Parametric quadratic cut for any `0 ≤ c` (`c = 3` gives `8 s + 4 ∑ w² ≤ 9 s²`). -/
theorem endpoint_cut_moment_all_c {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    {w : V → ℝ} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i)
    (eq : ∀ i, w i + c * weight w (A i) = 1)
    (proper : ProperEndpointRows A c w) (out : ∀ u, ∃ v, A u v) :
    (3 * c - 1) * (∑ i, w i) + (c - 1) ^ 2 * (∑ i, w i ^ 2) ≤ c ^ 2 * (∑ i, w i) ^ 2 := by
  let s := ∑ i, w i
  have bound i : w i * ((c - 1) + w i) ≤
      c ^ 2 * (w i * s - w i * weight w (A i) - w i * weight w (fun j => A j i) - w i ^ 2) := by
    have cut := endpoint_missing_cut_all_c ori tri hc hw eq proper i (out i)
    have part := missing_weight ori w i
    change _ = s at part
    have hmul := mul_le_mul_of_nonneg_left cut (hw i)
    have hpart := congrArg (w i * ·) part
    nlinarith only [hmul, hpart]
  have moment i : w i ^ 2 + c * (w i * weight w (A i)) = w i := by
    have h := congrArg (w i * ·) (eq i)
    nlinarith only [h]
  have transpose := payoff_transpose (fun i j => bit (A i j)) w w
  simp only [payoff, FiniteDual.row, FiniteDual.col, mul_comm (bit _) _] at transpose
  change (∑ i, w i * weight w (A i)) = ∑ i, w i * weight w (fun j => A j i) at transpose
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  have m := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => moment i)
  simp only [mul_add, ← sq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul] at b m
  dsimp only [s] at b
  have hm2 : 2 * c * ((∑ i, w i ^ 2) + c * ∑ i, w i * weight w (A i)) = 2 * c * ∑ i, w i :=
    congrArg ((2 * c) * ·) m
  nlinarith only [b, hm2, transpose]

/-- Parametric escaping-neighbor overlap and missing-neighbor bound for any `0 ≤ c`. -/
theorem endpoint_neighbor_escape_all_c {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ u v z, A u v → A v z → ¬ A z u) {w r : V → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ j, 0 ≤ w j) (eq : ∀ j, w j + c * weight w (A j) = 1 + r j)
    (proper : ProperEndpointRows A c w) (u : V) (out : ∃ v, A u v) :
    ∃ v, A u v ∧
      c ^ 2 * weight w (fun j => A u j ∧ A v j) + w u + c * w v ≤ 1 + r u ∧
      (c - 1) + w u - r u + c * r v ≤ c ^ 2 * weight w (fun j => A v j ∧ ¬ A u j) ∧
      weight w (fun j => A v j ∧ ¬ A u j) ≤ weight w (fun j => Missing A j u) := by
  let S := Finset.univ.filter (A u)
  have mem {j} : j ∈ S ↔ A u j := by simp [S]
  have ne : S.Nonempty := out.elim (fun v h => ⟨v, mem.mpr h⟩)
  have small : S ≠ Finset.univ := fun h =>
    have a := mem.mp (h ▸ Finset.mem_univ u); ori u u a a
  obtain ⟨v, hv, inside, outside⟩ := endpoint_escape_vertex eq proper S ne small
  have extMass : mass w ((Finset.univ.filter (A v)) \ S) = weight w (fun j => A v j ∧ ¬ A u j) := by
    rw [mass_weight]; congr 1; ext j; simp [S]
  have intMass : mass w (S.filter (A v)) = weight w (fun j => A u j ∧ A v j) := by
    rw [mass_weight]; congr 1; ext j; simp [S]
  have first : mass w S = weight w (A u) := (mass_weight ..).symm
  rw [extMass, first] at outside
  rw [intMass, first] at inside
  have hin : c * (w v + c * weight w (fun j => A u j ∧ A v j)) ≤ c * weight w (A u) :=
    mul_le_mul_of_nonneg_left inside hc
  have hout : c * (1 + r v) ≤ c * (weight w (A u) + c * weight w (fun j => A v j ∧ ¬ A u j)) :=
    mul_le_mul_of_nonneg_left outside hc
  refine ⟨v, mem.mp hv, by nlinarith only [hin, eq u], by nlinarith only [hout, eq u], ?_⟩
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hw j)
  by_cases h : A v j ∧ ¬ A u j
  · have m : Missing A j u :=
      ⟨fun e => ori u v (mem.mp hv) (e ▸ h.1), tri u v j (mem.mp hv) h.1, h.2⟩
    simp [bit, h, m]
  · simp [bit, h]
    positivity

/-- Parametric missing-neighbor inequality with nonnegative surplus `r` for any `0 ≤ c`. -/
theorem endpoint_surplus_missing_all_c {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ u v z, A u v → A v z → ¬ A z u) {w r : V → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, 0 ≤ r j)
    (eq : ∀ j, w j + c * weight w (A j) = 1 + r j)
    (proper : ProperEndpointRows A c w) (u : V) (out : ∃ v, A u v) :
    (c - 1) + w u - r u ≤ c ^ 2 * weight w (fun j => Missing A j u) := by
  obtain ⟨v, _, _, escape, pay⟩ := endpoint_neighbor_escape_all_c ori tri hc hw eq proper u out
  have h1 : 0 ≤ c * r v := mul_nonneg hc (hr v)
  have h2 : c ^ 2 * weight w (fun j => A v j ∧ ¬ A u j) ≤ c ^ 2 * weight w (fun j => Missing A j u) :=
    mul_le_mul_of_nonneg_left pay (sq_nonneg c)
  linarith only [h1, escape, h2]

/-- Parametric localized quadratic cut with arbitrary nonnegative surplus vector `r` for any `0 ≤ c`
(`c = 3` gives `8 s + 4 ∑ w² + 5 ∑ w r ≤ 9 s²`; `c = 4` gives `11 s + 9 ∑ w² + 7 ∑ w r ≤ 16 s²`). -/
theorem endpoint_surplus_moment_all_c {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ u v z, A u v → A v z → ¬ A z u) {w r : V → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, 0 ≤ r j)
    (eq : ∀ j, w j + c * weight w (A j) = 1 + r j)
    (proper : ProperEndpointRows A c w) (out : ∀ u, ∃ v, A u v) :
    (3 * c - 1) * (∑ i, w i) + (c - 1) ^ 2 * (∑ i, w i ^ 2) + (2 * c - 1) * (∑ i, w i * r i) ≤
      c ^ 2 * (∑ i, w i) ^ 2 := by
  let s := ∑ i, w i
  have bound i : w i * ((c - 1) + w i - r i) ≤
      c ^ 2 * (w i * s - w i * weight w (A i) - w i * weight w (fun j => A j i) - w i ^ 2) := by
    have cut := endpoint_surplus_missing_all_c ori tri hc hw hr eq proper i (out i)
    have part := missing_weight ori w i
    change _ = s at part
    have hmul := mul_le_mul_of_nonneg_left cut (hw i)
    have hpart := congrArg (w i * ·) part
    nlinarith only [hmul, hpart]
  have moment i : w i ^ 2 + c * (w i * weight w (A i)) = w i + w i * r i := by
    have h := congrArg (w i * ·) (eq i)
    nlinarith only [h]
  have transpose := payoff_transpose (fun i j => bit (A i j)) w w
  simp only [payoff, FiniteDual.row, FiniteDual.col, mul_comm (bit _) _] at transpose
  change (∑ i, w i * weight w (A i)) = ∑ i, w i * weight w (fun j => A j i) at transpose
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  have m := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => moment i)
  simp only [mul_sub, mul_add, ← sq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul] at b m
  dsimp only [s] at b
  have hm2 : 2 * c * ((∑ i, w i ^ 2) + c * ∑ i, w i * weight w (A i)) =
      2 * c * ((∑ i, w i) + ∑ i, w i * r i) :=
    congrArg ((2 * c) * ·) m
  nlinarith only [b, hm2, transpose]

/-- Parametric 3rd-layer proper-child cut for ANY `c : ℝ`. -/
theorem endpoint_third_layer_all_c {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ u v z, A u v → A v z → ¬ A z u) {w r : V → ℝ} {c : ℝ}
    (eq : ∀ j, w j + c * weight w (A j) = 1 + r j) (proper : ProperEndpointRows A c w)
    (u : V) (out : ∃ v, A u v) :
    let S := ball A 1 (image A {u})
    u ∉ S ∧ u ∉ image A S ∧ ∃ v ∈ S,
      1 + r v ≤ mass w S + c * mass w ((Finset.univ.filter (A v)) \ S) := by
  let S := ball A 1 (image A {u})
  have mem {z} : z ∈ S ↔ A u z ∨ ∃ v, A u v ∧ A v z := by
    simp [S, ball, mem_image]
  have root : u ∉ S := fun h => (mem.mp h).elim (fun a => ori u u a a)
    (fun ⟨v, uv, vu⟩ => ori u v uv vu)
  have miss : u ∉ image A S := by
    intro h
    obtain ⟨z, hz, zu⟩ := mem_image.mp h
    exact (mem.mp hz).elim (fun uz => ori u z uz zu)
      (fun ⟨v, uv, vz⟩ => tri u v z uv vz zu)
  have ne : S.Nonempty := out.elim (fun v uv => ⟨v, mem.mpr (Or.inl uv)⟩)
  obtain ⟨v, hv, _, cut⟩ := endpoint_escape_vertex eq proper S ne (fun h => root (h ▸ Finset.mem_univ u))
  exact ⟨root, miss, v, hv, cut⟩

/-- Full `(q - 1)`-layer proper-child cut for ALL `2 ≤ q` under `ShortFree A q`:
`S := ball A (q - 2) (image A {u})` avoids `u` and its image avoids `u`, giving an escaping vertex into layer `q`. -/
theorem endpoint_qth_layer_all_q {A : V → V → Prop} {q : ℕ} (hq : 2 ≤ q)
    (free : ShortFree A q) {w r : V → ℝ}
    (eq : ∀ j, w j + (q : ℝ) * weight w (A j) = 1 + r j)
    (proper : ProperEndpointRows A (q : ℝ) w)
    (u : V) (out : ∃ v, A u v) :
    let S := ball A (q - 2) (image A {u})
    u ∉ S ∧ u ∉ image A S ∧ ∃ v ∈ S,
      1 + r v ≤ mass w S + (q : ℝ) * mass w ((Finset.univ.filter (A v)) \ S) := by
  let S := ball A (q - 2) (image A {u})
  have root : u ∉ S := free u (q - 2) (by omega)
  have miss : u ∉ image A S := by
    intro hu
    have hmem : u ∈ ball A (q - 1) (image A {u}) := by
      rw [show q - 1 = (q - 2) + 1 by omega]
      exact Finset.mem_union_right _ hu
    exact free u (q - 1) (by omega) hmem
  have ne : S.Nonempty := out.elim fun v uv =>
    ⟨v, start_mem A (q - 2) (image A {u}) (mem_image.mpr ⟨u, Finset.mem_singleton_self u, uv⟩)⟩
  obtain ⟨v, hv, _, cut⟩ := endpoint_escape_vertex eq proper S ne (fun h => root (h ▸ Finset.mem_univ u))
  exact ⟨root, miss, v, hv, cut⟩

/-- Parametric shared-neighbor cut across an arbitrary family of marked rows for any `0 ≤ c`. -/
theorem endpoint_shared_neighbor_all_c {I : Type*} {A : V → V → Prop} {c : ℝ} (hc : 0 ≤ c)
    (ori : ∀ u v, A u v → ¬ A v u) (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    (u : V) {W : I → V → ℝ} {b : I → ℝ} {r : I → V → ℝ}
    (nn : ∀ i j, 0 ≤ W i j) (load : ∀ i v, W i v + c * weight (W i) (A v) = b i + r i v) :
    let S := Finset.univ.filter (A u)
    (∃ p : S → ℝ, p ∈ simplex ∧ ∀ v : S, p v + c * weight p (fun j : S => A j v) ≤ 1) →
    ∃ p : S → ℝ, p ∈ simplex ∧ ∀ i,
      (c - 1) * b i + W i u - r i u + c * ∑ v : S, p v * r i v ≤
        c ^ 2 * weight (W i) (fun j => Missing A j u) := by
  let S := Finset.univ.filter (A u)
  change (∃ p : S → ℝ, _) → _
  intro child
  obtain ⟨p, hp, escape⟩ := endpoint_shared_child S child nn load
  refine ⟨p, hp, fun i => ?_⟩
  have bound (v : S) : mass (W i) ((Finset.univ.filter (A v)) \ S) ≤
      weight (W i) (fun j => Missing A j u) := by
    rw [mass_weight]
    apply mass_mono (nn i)
    intro j hj
    obtain ⟨hit, outside⟩ := Finset.mem_sdiff.mp hj
    have uv := (Finset.mem_filter.mp v.2).2
    have vj := (Finset.mem_filter.mp hit).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun eq => ori u v uv (eq ▸ vj),
      tri u v j uv vj, fun uj => outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _, uj⟩)⟩
  have upper := Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => mul_le_mul_of_nonneg_left (bound v) (hp.1 v))
  rw [← Finset.sum_mul, hp.2, one_mul] at upper
  have e := escape i
  rw [show mass (W i) S = weight (W i) (A u) from (mass_weight ..).symm] at e
  have hce := mul_le_mul_of_nonneg_left e hc
  have hcu := mul_le_mul_of_nonneg_left upper (sq_nonneg c)
  nlinarith only [hce, hcu, load i u]

private theorem deletion_from_children_all_q {A : V → V → Prop} {q : ℕ}
    (other : ∀ i : V, ∃ j, j ≠ i)
    (child : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ p : S → ℝ, p ∈ simplex ∧
      ∀ z : S, p z + (q : ℝ) * weight p (fun i : S => A i z) ≤ 1) :
    DeletionFeasible (fun i j => qCostMatrix q A i j - 1) := by
  intro j
  let S := Finset.univ.erase j
  obtain ⟨k, hk⟩ := other j
  have mem {i} : i ∈ S ↔ i ≠ j := by simp [S]
  have small : S ≠ Finset.univ := fun h => (mem.mp (h ▸ Finset.mem_univ j)) rfl
  obtain ⟨p, hp, cols⟩ := child S ⟨k, mem.mpr hk⟩ small
  let z i := if h : i ∈ S then p ⟨i, h⟩ else 0
  have sums (f : V → ℝ) : (∑ i, z i * f i) = ∑ i : S, p i * f i := by
    calc
      _ = ∑ i ∈ S, z i * f i := (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [z, hi])).symm
      _ = ∑ i : S, z i * f i := (Finset.sum_coe_sort S _).symm
      _ = _ := by simp [z]
  have total : ∑ i, z i = 1 := by simpa only [mul_one, hp.2] using sums (fun _ => 1)
  refine ⟨z, ⟨fun i => by by_cases h : i ∈ S <;> simp [z, h, hp.1], total⟩, by simp [z, S], ?_⟩
  intro i hj
  have center : FiniteDual.row (fun u v => qCostMatrix q A u v - 1) z i =
      FiniteDual.row (qCostMatrix q A) z i - 1 := by
    simp [FiniteDual.row, sub_mul, Finset.sum_sub_distrib, total]
  have load : FiniteDual.row (qCostMatrix q A) z i = z i + (q : ℝ) * weight z (fun v => A v i) := by
    change (qCostMatrix q A).mulVec z i = _
    simpa only [qLoad] using qCostMatrix_apply q A z i
  have wz : weight z (fun v => A v i) = weight p (fun k : S => A k i) := sums _
  rw [center, load, wz]
  have h := cols ⟨i, mem.mpr hj⟩
  simpa [z, mem.mpr hj] using h

omit [DecidableEq V] in
private theorem mix_spikes_all_q {M : Matrix V V ℝ} {W : V → V → ℝ} {h a : V → ℝ}
    (spikes : ∀ i, W i ∈ simplex ∧ ∀ k, FiniteDual.col M (W i) k = 1 + h i * bit (i = k))
    (ha : a ∈ simplex) :
    let w j := ∑ i, a i * W i j
    w ∈ simplex ∧ ∀ k, FiniteDual.col M w k = 1 + a k * h k := by
  let w j := ∑ i, a i * W i j
  have wp : w ∈ simplex := by
    refine ⟨fun j => Finset.sum_nonneg (fun i _ => mul_nonneg (ha.1 i) ((spikes i).1.1 j)), ?_⟩
    change (∑ j, ∑ i, a i * W i j) = 1
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (spikes _).1.2, mul_one, ha.2]
  refine ⟨wp, fun k => ?_⟩
  have eq : FiniteDual.col M w k = ∑ i, a i * FiniteDual.col M (W i) k := by
    simp only [FiniteDual.col, w, Finset.sum_mul, mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [eq]
  simp only [(spikes _).2, mul_add, mul_one, Finset.sum_add_distrib, ha.2, ← mul_assoc]
  simp [bit, mul_ite]

/-- Full convex mixture of corrected inverse rows for ALL `2 ≤ q` (`q = 3` recovers `endpoint_mixture_cuts`;
`q = 4` yields `9 * ∑ w² + 7 * ∑ w r ≤ 5` and `3 + w i - r i ≤ 16 * weight w (Missing · i)`!). -/
theorem endpoint_mixture_cuts_all_q [Nonempty V] {A : V → V → Prop} {q : ℕ} (hq : 2 ≤ q)
    (ori : ∀ u v, A u v → ¬ A v u) (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    {x y : V → ℝ} (hx : ∀ i, FiniteDual.row (qCostMatrix q A) x i = 1)
    (hy : ∀ i, FiniteDual.col (qCostMatrix q A) y i = 1) (xp : ∀ i, 0 < x i) (yp : ∀ i, 0 < y i)
    (sums : ∑ j, x j = ∑ j, y j) (low : ∑ j, x j < 1)
    (child : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ p : S → ℝ, p ∈ simplex ∧
      ∀ z : S, p z + (q : ℝ) * weight p (fun i : S => A i z) ≤ 1)
    {a : V → ℝ} (ha : a ∈ simplex) :
    let E := endpointKernel (qCostMatrix q A) x y
    let w j := ∑ i, a i * (E i j / x i)
    let r i := a i * ((1 - ∑ j, x j) / x i)
    w ∈ simplex ∧
      (∀ i, ((q : ℝ) - 1) + w i - r i ≤ (q : ℝ) ^ 2 * weight w (fun j => Missing A j i)) ∧
      ((q : ℝ) - 1) ^ 2 * (∑ i, w i ^ 2) + (2 * (q : ℝ) - 1) * (∑ i, w i * r i) ≤
        (q : ℝ) ^ 2 - 3 * (q : ℝ) + 1 := by
  have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have out i : ∃ j, A i j := by
    by_contra! no
    have eq := hy i
    rw [qCostMatrix_col] at eq
    simp [weight, bit, no] at eq
    have le := Finset.single_le_sum (f := y) (fun k _ => (yp k).le) (Finset.mem_univ i)
    linarith only [eq, le, sums, low]
  have other i : ∃ j, j ≠ i := (out i).elim (fun j h => ⟨j, fun e => ori i j h (e ▸ h)⟩)
  have unit := isUnit_iff_ne_zero.mpr (qCostMatrix_det_ne_zero q hq A)
  have d := (endpoint_kernel_distributions unit hx hy xp yp sums low
    (deletion_from_children_all_q other child)).1
  let E := endpointKernel (qCostMatrix q A) x y
  let w j := ∑ i, a i * (E i j / x i)
  let r i := a i * ((1 - ∑ j, x j) / x i)
  obtain ⟨wp, loads⟩ := mix_spikes_all_q d ha
  change w ∈ simplex at wp
  have eq i : w i + (q : ℝ) * weight w (A i) = 1 + r i := by
    simpa only [qCostMatrix_col] using loads i
  have hr i : 0 ≤ r i := mul_nonneg (ha.1 i) (div_nonneg (sub_nonneg.mpr low.le) (xp i).le)
  have proper := proper_rows_of_columns wp.1 child
  have m := endpoint_surplus_moment_all_c ori tri hqnn wp.1 hr eq proper out
  rw [wp.2] at m
  refine ⟨wp, fun i => endpoint_surplus_missing_all_c ori tri hqnn wp.1 hr eq proper i (out i), ?_⟩
  linarith only [m]

end
end ParametricFisherEndpoints

/-! ### Section 2 — Zero-Split Tight-Regular `PairCover` & Full `(q - 2)`-Step Biclique Lifts (ALL `3 ≤ q`) -/

section TightRegularAllQLifts

open Finset BRq2 BRq3 BR45 BypassRepair BypassBankReplay JointShortcutReplay
open CommonCoreCompression WeightedSD Factor3aPowerAndJensen Factor3aCorePack

private theorem qfree_mono_le {D : CH.Digraph} {V : Finset ℕ} {q₁ q₂ : ℕ}
    (h : q₁ ≤ q₂) (hf : QFree D V q₂) : QFree D V q₁ :=
  fun a k lo hi => hf a k lo (hi.trans h)

private theorem pair_cover_of_noHost {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (none : NoHost q (s - 1))
    {u v : ℕ} (uv : u ∈ V) (vv : v ∈ V) :
    ∃ w ∈ V, D w u = true ∧ D w v = true := by
  have hV4 : 4 ≤ V.card := by
    have hmul : 2 * 1 ≤ q * (s - 1) := Nat.mul_le_mul hq (by omega)
    omega
  have hdistinct : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → ∃ w ∈ V, D w a = true ∧ D w b = true := by
    intro a ha b hb hab
    by_contra! hfail
    set B : Finset ℕ := {a, b}
    have hBV : B ⊆ V := insert_subset ha (singleton_subset_iff.mpr hb)
    set U := V \ B
    have hUcard : U.card = q * (s - 1) := by
      rw [card_sdiff_of_subset hBV, card_pair hab, order]
      omega
    have hUne : U.Nonempty := card_pos.mp (by rw [hUcard]; exact Nat.mul_pos (by omega) (by omega))
    apply none D U hUne hUcard.le (free.mono_set sdiff_subset)
    intro w hwU
    have hwV : w ∈ V := (mem_sdiff.mp hwU).1
    have hsplit : (outN D V w).card = (outN D U w).card + (outN D B w).card := by
      rw [← card_outN_union disjoint_sdiff_self_left, sdiff_union_of_subset hBV]
    have hB1 : (outN D B w).card ≤ 1 := by
      by_contra! h2
      have heq : outN D B w = B := eq_of_subset_of_card_le outN_subset (by rw [card_pair hab]; omega)
      have ha' : a ∈ outN D B w := by rw [heq]; exact mem_insert_self a {b}
      have hb' : b ∈ outN D B w := by rw [heq]; exact mem_insert_of_mem (mem_singleton_self b)
      exact hfail w hwV (mem_outN.mp ha').2 (mem_outN.mp hb').2
    rw [reg w hwV] at hsplit
    omega
  by_cases huv : u = v
  · subst huv
    have hne : (V.erase u).Nonempty := card_pos.mp (by rw [card_erase_of_mem uv]; omega)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨w, hwV, hwu, _⟩ := hdistinct u uv x (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
    exact ⟨w, hwV, hwu, hwu⟩
  · exact hdistinct u uv v vv huv

private theorem common_parent_le_two_all_q {D : CH.Digraph} {V S : Finset ℕ} {q s : ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (none : NoHost q (s - 1))
    (hSV : S ⊆ V) (hS2 : S.card ≤ 2) :
    ∃ r ∈ V, ∀ w ∈ S, D r w = true := by
  have hVne : V.Nonempty := card_pos.mp (by omega)
  by_cases h0 : S.card = 0
  · obtain ⟨r, hrV⟩ := hVne
    have hSe : S = ∅ := card_eq_zero.mp h0
    subst hSe
    exact ⟨r, hrV, fun _ hw => False.elim (notMem_empty _ hw)⟩
  · by_cases h1 : S.card = 1
    · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
      obtain ⟨r, hrV, hra, _⟩ :=
        pair_cover_of_noHost hq hs free reg order none (hSV (mem_singleton_self a)) (hSV (mem_singleton_self a))
      exact ⟨r, hrV, fun w hw => by rw [mem_singleton.mp hw]; exact hra⟩
    · obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp (by omega : S.card = 2)
      obtain ⟨r, hrV, hra, hrb⟩ :=
        pair_cover_of_noHost hq hs free reg order none
          (hSV (mem_insert_self a {b})) (hSV (mem_insert_of_mem (mem_singleton_self b)))
      refine ⟨r, hrV, fun w hw => ?_⟩
      rcases mem_insert.mp hw with rfl | hwb
      · exact hra
      · rw [mem_singleton.mp hwb]; exact hrb

/-- **All-`3 ≤ q` sharp `O_p`-side head cap (ZERO `AtTriangle`!):**
for EVERY `3 ≤ q` and EVERY arc `p → x`, `(inN D (outN D V p) x).card + 4 ≤ (inN D V x).card`! -/
theorem all_q_in_O_head_cap {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (none : NoHost q (s - 1))
    {p x : ℕ} (pv : p ∈ V) (hxO : x ∈ outN D V p) :
    (inN D (outN D V p) x).card + 4 ≤ (inN D V x).card := by
  have hxV : x ∈ V := (mem_outN.mp hxO).1
  have hpx : D p x = true := (mem_outN.mp hxO).2
  set S := inN D V x \ insert p (outN D V p)
  have hSV : S ⊆ V := fun w hw => (mem_inN.mp (mem_sdiff.mp hw).1).1
  have hp_in_x : p ∈ inN D V x := mem_inN.mpr ⟨pv, hpx⟩
  have hp_not_O : p ∉ inN D (outN D V p) x := fun h =>
    loopfree free (by omega) pv (mem_outN.mp (mem_inN.mp h).1).2
  have hsub_in : insert p (inN D (outN D V p) x) ⊆ inN D V x := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw'
    · exact hp_in_x
    · exact mem_inN.mpr ⟨(mem_outN.mp (mem_inN.mp hw').1).1, (mem_inN.mp hw').2⟩
  have hSeq : S = inN D V x \ insert p (inN D (outN D V p) x) := by
    ext w
    simp only [S, mem_sdiff, mem_insert, mem_inN, mem_outN]
    tauto
  have hScard : S.card = (inN D V x).card - (1 + (inN D (outN D V p) x).card) := by
    rw [hSeq, card_sdiff_of_subset hsub_in, card_insert_of_notMem hp_not_O]
    omega
  have hsub_card := card_le_card hsub_in
  rw [card_insert_of_notMem hp_not_O] at hsub_card
  by_contra! hlt
  have hS2 : S.card ≤ 2 := by omega
  obtain ⟨r, hrV, hrS⟩ := common_parent_le_two_all_q (by omega) hs free reg order none hSV hS2
  obtain ⟨u, huV, hup, hur⟩ := pair_cover_of_noHost (by omega) hs free reg order none pv hrV
  obtain ⟨w, hwV, hwx, hwu⟩ := pair_cover_of_noHost (by omega) hs free reg order none hxV huV
  have hwS : w ∈ S := by
    refine mem_sdiff.mpr ⟨mem_inN.mpr ⟨hwV, hwx⟩, ?_⟩
    intro hmem
    rcases mem_insert.mp hmem with rfl | hwO
    · exact digonfree free (by omega) pv huV hwu hup
    · exact free p 3 (by omega) hq
        (.step hwV (mem_outN.mp hwO).2 (.step huV hwu (.step pv hup (.refl p))))
  exact free r 3 (by omega) hq (.step hwV (hrS w hwS) (.step huV hwu (.step hrV hur (.refl r))))

/-- **All-`3 ≤ q` sharp `H, I, M` joint cap (ZERO `AtTriangle`!):**
for EVERY `3 ≤ q`, `p ∈ V`, `w ∈ V`:
`2 * |outN(inN p, w)| + |inN(inN p, w)| + 4 ≤ 2 * |inN p|`! -/
theorem all_q_him_cap {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (none : NoHost q (s - 1))
    {p w : ℕ} (pv : p ∈ V) (wv : w ∈ V) :
    2 * (outN D (inN D V p) w).card + (inN D (inN D V p) w).card + 4 ≤ 2 * (inN D V p).card := by
  set A := inN D V p
  set H := outN D A w
  set I := inN D A w
  have hAV : A ⊆ V := fun _ h => (mem_inN.mp h).1
  have hHV : H ⊆ A := outN_subset
  have hIV : I ⊆ A := fun _ h => (mem_inN.mp h).1
  have hdisjHI : Disjoint H I := by
    rw [disjoint_left]
    intro u huH huI
    exact digonfree free (by omega) wv (hAV (hHV huH)) (mem_outN.mp huH).2 (mem_inN.mp huI).2
  have hHI_le : H.card + I.card ≤ A.card := by
    rw [← card_union_of_disjoint hdisjHI]
    exact card_le_card (union_subset hHV hIV)
  have hH3 : H.card + 3 ≤ A.card := by
    by_contra! hlt
    set S := A \ H
    have hSV : S ⊆ V := sdiff_subset.trans hAV
    have hS2 : S.card ≤ 2 := by rw [card_sdiff_of_subset hHV]; omega
    obtain ⟨y, hyV, hyS⟩ := common_parent_le_two_all_q (by omega) hs free reg order none hSV hS2
    obtain ⟨r, hrV, hrw, hry⟩ := pair_cover_of_noHost (by omega) hs free reg order none wv hyV
    obtain ⟨u, huV, hup, hur⟩ := pair_cover_of_noHost (by omega) hs free reg order none pv hrV
    have huA : u ∈ A := mem_inN.mpr ⟨huV, hup⟩
    by_cases huH : u ∈ H
    · exact free r 3 (by omega) hq
        (.step wv hrw (.step huV (mem_outN.mp huH).2 (.step hrV hur (.refl r))))
    · exact free r 3 (by omega) hq
        (.step hyV hry (.step huV (hyS u (mem_sdiff.mpr ⟨huA, huH⟩)) (.step hrV hur (.refl r))))
  by_cases hH4 : H.card + 4 ≤ A.card
  · omega
  · set M := A \ (H ∪ I)
    have hMcard : M.card = A.card - (H.card + I.card) := by
      rw [card_sdiff_of_subset (union_subset hHV hIV), card_union_of_disjoint hdisjHI]
    have hM_pos : 1 ≤ M.card := by
      by_contra! hM0
      have hMe : M = ∅ := card_eq_zero.mp (by omega)
      have hI3 : I.card = 3 := by omega
      have hIne : I.Nonempty := card_pos.mp (by omega)
      have hminI : ∀ u ∈ I, 1 ≤ (inN D I u).card := by
        intro u huI
        have huA : u ∈ A := hIV huI
        have huw : D u w = true := (mem_inN.mp huI).2
        obtain ⟨z, hzV, hzu, hzp⟩ :=
          pair_cover_of_noHost (by omega) hs free reg order none (hAV huA) pv
        have hzA : z ∈ A := mem_inN.mpr ⟨hzV, hzp⟩
        have hzNotH : z ∉ H := fun hzH =>
          free u 3 (by omega) hq
            (.step wv huw (.step hzV (mem_outN.mp hzH).2 (.step (hAV huA) hzu (.refl u))))
        have hzI : z ∈ I := by
          by_contra hzNotI
          have hzM : z ∈ M := mem_sdiff.mpr ⟨hzA, fun h => (mem_union.mp h).elim hzNotH hzNotI⟩
          rw [hMe] at hzM
          exact notMem_empty z hzM
        exact card_pos.mpr ⟨z, mem_inN.mpr ⟨hzI, hzu⟩⟩
      let E : CH.Digraph := fun a b => D b a
      have hfreeE : QFree E I 3 := ((qfree_mono_le hq free).mono_set (hIV.trans hAV)).reverse
      obtain ⟨t, htI, htsink⟩ := exists_sink hfreeE hIne hI3.le
      obtain ⟨z, hz⟩ := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hminI t htI))
      exact htsink z (mem_inN.mp hz).1 (mem_inN.mp hz).2
    omega

/-- **Full `(q - 2)`-step All-`3 ≤ q` Biclique Cap (ZERO `ℕ` subtraction, ZERO `AtTriangle`!):**
`q ^ (q - 2) * (T.card + k) + (q - 1) ^ (q - 2) * P.card + q ^ (q - 1) ≤ (q - 1) ^ (q - 2) * (q * s + 1)`.
Specializes to `3|T| + 2|P| + 3k + 7 ≤ 6s` (`q = 3`), `16|T| + 9|P| + 16k + 55 ≤ 36s` (`q = 4`),
`125|T| + 64|P| + 125k + 561 ≤ 320s` (`q = 5`)! -/
theorem k_fold_all_q_biclique_cap {D : CH.Digraph} {V T P : Finset ℕ} {q s k : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hks : k < s)
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (lower : ∀ t, 0 < t → t < s → NoHost q t)
    (tv : T ⊆ V) (pv : P ⊆ V) (hP : s - k ≤ P.card) (hT : q * (k - 1) + 3 ≤ T.card)
    (core : ∀ a ∈ T, ∀ b ∈ P, D a b = true) :
    q ^ (q - 2) * (T.card + k) + (q - 1) ^ (q - 2) * P.card + q ^ (q - 1) ≤
      (q - 1) ^ (q - 2) * (q * s + 1) := by
  have hPne : P.Nonempty := card_pos.mp (by omega)
  have hT2 : 2 ≤ T.card := by omega
  have hgrow : ∀ m, m ≤ q - 2 →
      (q - 1) ^ m * P.card + q ^ m * (q * s + 1) ≤
        q ^ m * (unionBall D V P m).card + (q - 1) ^ m * (q * s + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (unionBall D V P 0).card = P.card :=
        congrArg Finset.card (Factor3aCorePack.unionBall_zero pv)
      simp only [pow_zero, one_mul, h0]
      exact le_rfl
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hstep := unionBall_growth_linear_step (j := m) hq hs free reg order lower
        tv pv hPne hT2 core (by omega)
      have h1 : (q - 1) * ((q - 1) ^ m * P.card + q ^ m * (q * s + 1)) ≤
          (q - 1) * (q ^ m * (unionBall D V P m).card + (q - 1) ^ m * (q * s + 1)) :=
        Nat.mul_le_mul_left (q - 1) hih
      have h2 : q ^ m * ((q - 1) * (unionBall D V P m).card + q * s + 1) ≤
          q ^ m * (q * (unionBall D V P (m + 1)).card) :=
        Nat.mul_le_mul_left (q ^ m) hstep
      have hpow_q : (q - 1) * q ^ m + q ^ m = q ^ (m + 1) := by
        calc (q - 1) * q ^ m + q ^ m = ((q - 1) + 1) * q ^ m := by ring
          _ = q * q ^ m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
          _ = q ^ (m + 1) := by rw [pow_succ']
      have hpow_qm1 : (q - 1) * (q - 1) ^ m = (q - 1) ^ (m + 1) := (pow_succ' (q - 1) m).symm
      have hq_succ : q ^ m * q = q ^ (m + 1) := (pow_succ q m).symm
      calc (q - 1) ^ (m + 1) * P.card + q ^ (m + 1) * (q * s + 1)
          = (q - 1) * ((q - 1) ^ m * P.card + q ^ m * (q * s + 1)) + q ^ m * (q * s + 1) := by
            rw [← hpow_qm1, ← hpow_q]; ring
        _ ≤ (q - 1) * (q ^ m * (unionBall D V P m).card + (q - 1) ^ m * (q * s + 1)) +
              q ^ m * (q * s + 1) := Nat.add_le_add_right h1 _
        _ = q ^ m * ((q - 1) * (unionBall D V P m).card + q * s + 1) +
              (q - 1) ^ (m + 1) * (q * s + 1) := by
            rw [← hpow_qm1]; ring
        _ ≤ q ^ m * (q * (unionBall D V P (m + 1)).card) + (q - 1) ^ (m + 1) * (q * s + 1) :=
            Nat.add_le_add_right h2 _
        _ = q ^ (m + 1) * (unionBall D V P (m + 1)).card + (q - 1) ^ (m + 1) * (q * s + 1) := by
            rw [← mul_assoc, hq_succ]
  have hfin := hgrow (q - 2) le_rfl
  have hbud := k_fold_biclique_budget hq hs hk1 hks free reg order lower tv pv hP hT core
  have hqs : q * (s - 1) + q = q * s := by
    calc q * (s - 1) + q = q * ((s - 1) + 1) := by ring
      _ = q * s := by rw [Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hbud' : (unionBall D V P (q - 2)).card + (T.card + k) + q ≤ q * s + 1 := by omega
  have hbud_mul : q ^ (q - 2) * ((unionBall D V P (q - 2)).card + (T.card + k) + q) ≤
      q ^ (q - 2) * (q * s + 1) := Nat.mul_le_mul_left (q ^ (q - 2)) hbud'
  have hqpow : q ^ (q - 2) * q = q ^ (q - 1) := by
    rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
  have hcomb :
      q ^ (q - 2) * (unionBall D V P (q - 2)).card + q ^ (q - 2) * (T.card + k) +
        (q - 1) ^ (q - 2) * P.card + q ^ (q - 1) + q ^ (q - 2) * (q * s + 1) ≤
      q ^ (q - 2) * (unionBall D V P (q - 2)).card + (q - 1) ^ (q - 2) * (q * s + 1) +
        q ^ (q - 2) * (q * s + 1) := by
    calc _ = (q ^ (q - 2) * ((unionBall D V P (q - 2)).card + (T.card + k) + q)) +
              ((q - 1) ^ (q - 2) * P.card + q ^ (q - 2) * (q * s + 1)) := by
            rw [← hqpow]; ring
      _ ≤ q ^ (q - 2) * (q * s + 1) +
            (q ^ (q - 2) * (unionBall D V P (q - 2)).card + (q - 1) ^ (q - 2) * (q * s + 1)) :=
          Nat.add_le_add hbud_mul hfin
      _ = _ := by ring
  omega

/-- Generic `CHGraphFamilies` wrapper: ALL-`3 ≤ q` `O_p`-head cap (ZERO `AtTriangle`!). -/
theorem carrier_all_q_in_O_head_cap {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (none : NoHost q (s - 1)) :
    ∀ p ∈ V, ∀ x ∈ outN D V p, (inN D (outN D V p) x).card + 4 ≤ (inN D V x).card :=
  fun _ pv _ hxO => all_q_in_O_head_cap hq hs free reg order none pv hxO

/-- Generic `CHGraphFamilies` wrapper: ALL-`3 ≤ q` `H, I, M` joint cap (ZERO `AtTriangle`!). -/
theorem carrier_all_q_him_cap {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (none : NoHost q (s - 1)) :
    ∀ p ∈ V, ∀ w ∈ V,
      2 * (outN D (inN D V p) w).card + (inN D (inN D V p) w).card + 4 ≤ 2 * (inN D V p).card :=
  fun _ pv _ wv => all_q_him_cap hq hs free reg order none pv wv

/-- Non-reducible wrapper keeping `D` and `V` in Aesop `conclusionDeps`. -/
def AllQBicliqueCap (D : CH.Digraph) (V : Finset ℕ) (q s : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k < s → ∀ T P : Finset ℕ,
    T ⊆ V → P ⊆ V → s - k ≤ P.card → q * (k - 1) + 3 ≤ T.card →
    (∀ a ∈ T, ∀ b ∈ P, D a b = true) →
    q ^ (q - 2) * (T.card + k) + (q - 1) ^ (q - 2) * P.card + q ^ (q - 1) ≤
      (q - 1) ^ (q - 2) * (q * s + 1)

/-- Generic `CHGraphFamilies` wrapper: ALL-`3 ≤ q` full `(q - 2)`-step biclique cap (ZERO `AtTriangle`!). -/
theorem carrier_all_q_biclique_cap {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    AllQBicliqueCap D V q s :=
  fun _ hk1 hks _ _ tv pv hP hT core =>
    k_fold_all_q_biclique_cap hq hs hk1 hks free reg order (fun t _ hts => lower t hts)
      tv pv hP hT core

end TightRegularAllQLifts

/-! ### Section 3 — All-`3 ≤ q` Combinatorial / Growth / `three_free`-Retiring Lifts (Items #4–#7) -/

section AllQCombinatorialLifts

open Finset BRq2 BRq3 BR45 WeightedSD IndependenceAndGirthCatalog HompeAndKernelShellBridge
open Factor3aPowerAndJensen LeanCH.Fisher LeanCH.Fisher.Growth

private theorem walk_between_local {D : CH.Digraph} {A : Finset ℕ} {f : ℕ → ℕ} {L : ℕ}
    (hfe : ∀ i, i < L → f (i + 1) ∈ A ∧ D (f i) (f (i + 1)) = true) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ L → Walk D A (f a) (f b) (b - a) := by
  intro a b hab hbL
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => exact .refl (f a)
  | succ k ih =>
    have hstep := hfe (a + k) (by omega)
    have hprev : Walk D A (f a) (f (a + k)) k := ih (by omega)
    rw [← Nat.add_assoc]
    exact hprev.snoc hstep.1 hstep.2

/-- **Item #4 (All-`3 ≤ q` Shortest-Cycle Non-Adjacent Diagonal Savings):**
every nonempty `q`-free set `A` (`3 ≤ q`) with minimum internal in-degree `1 ≤ |inN D A u|`
contains a shortest cycle of length `q + 1 ≤ L` whose `L * (L - 3) ≥ (q + 1) * (q - 2)`
non-consecutive ordered pairs are absent in BOTH directions!
(`+ 4` at `q = 3`, `+ 10` at `q = 4`, `+ 18` at `q = 5`, `+ 28` at `q = 6`!) -/
theorem shortest_cycle_nonadj_savings_all_q {D : CH.Digraph} {A : Finset ℕ} {q : ℕ}
    (hq : 3 ≤ q) (free : QFree D A q) (hne : A.Nonempty)
    (hmin : ∀ u ∈ A, 1 ≤ (inN D A u).card) :
    2 * (∑ u ∈ A, (inN D A u).card) + (q + 1) * (q - 2) ≤ A.card * (A.card - 1) := by
  classical
  let E : CH.Digraph := fun x y => D y x
  have hex : ∃ L, 1 ≤ L ∧ ∃ v ∈ A, Walk D A v v L := by
    have hnot : ¬ QFree E A A.card := by
      intro hfreeE
      obtain ⟨t, htA, htsink⟩ := exists_sink hfreeE hne le_rfl
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (inN D A t).card by have := hmin t htA; omega)
      exact htsink z (mem_inN.mp hz).1 (mem_inN.mp hz).2
    unfold QFree at hnot
    push Not at hnot
    obtain ⟨v, m, hm1, _, w⟩ := hnot
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨_, _, hvA, _⟩ := w.unsnoc
    exact ⟨m' + 1, hm1, v, hvA, w.reverse_of_mem hvA⟩
  let L := Nat.find hex
  have hL_spec : 1 ≤ L ∧ ∃ v ∈ A, Walk D A v v L := Nat.find_spec hex
  have hL_min : ∀ m, m < L → ¬ (1 ≤ m ∧ ∃ v ∈ A, Walk D A v v m) :=
    fun m hm => Nat.find_min hex hm
  obtain ⟨v, hvA, w⟩ := hL_spec.2
  have hLq : q + 1 ≤ L := by
    by_contra! hle
    exact free v L hL_spec.1 (by omega) w
  obtain ⟨f, hf0, hfL, hfe⟩ := w.toFun
  have hmem : ∀ i, i ≤ L → f i ∈ A := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rwa [hf0]
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using (hfe (i - 1) (by omega)).1
  have hne_idx : ∀ i j, i < j → j < L → f i ≠ f j := by
    intro i j hij hjL heq
    have wc := walk_between_local hfe hij.le (by omega : j ≤ L)
    rw [← heq] at wc
    exact hL_min (j - i) (by omega) ⟨by omega, f i, hmem i (by omega), wc⟩
  have hwalk_cyc : ∀ i j, i < L → j < L → i ≠ j →
      ∃ d, 1 ≤ d ∧ d ≤ L - 1 ∧ Walk D A (f j) (f i) d := by
    intro i j hiL hjL hij
    by_cases hji : j < i
    · exact ⟨i - j, by omega, by omega, walk_between_local hfe hji.le hiL.le⟩
    · have hij' : i < j := by omega
      have w1 := walk_between_local hfe hjL.le le_rfl
      have w2 := walk_between_local hfe (Nat.zero_le i) hiL.le
      rw [hfL, ← hf0] at w1
      exact ⟨(L - j) + i, by omega, by omega, w1.append w2⟩
  -- Non-consecutive index pairs: i, j < L with j ≠ i, j ≠ (i + 1) % L, i ≠ (j + 1) % L
  have hno_chord : ∀ i j, i < L → j < L → i ≠ j → j ≠ (i + 1) % L → D (f i) (f j) ≠ true := by
    intro i j hiL hjL hij hnext hDij
    by_cases hji : j < i
    · have wc : Walk D A (f i) (f i) ((i - j) + 1) :=
        Walk.step (hmem j hjL.le) hDij (walk_between_local hfe hji.le hiL.le)
      have hlen_lt : (i - j) + 1 < L := by
        by_contra hge
        have : i = L - 1 ∧ j = 0 := by omega
        rw [this.1, this.2] at hnext
        have hmod : (L - 1 + 1) % L = 0 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.mod_self]
        exact hnext hmod.symm
      exact hL_min ((i - j) + 1) hlen_lt ⟨by omega, f i, hmem i hiL.le, wc⟩
    · have hij' : i < j := by omega
      have hnext' : j ≠ i + 1 := fun heq => by
        subst heq
        have hlt : i + 1 < L := hjL
        exact hnext (Nat.mod_eq_of_lt hlt).symm
      have w1 := walk_between_local hfe hjL.le le_rfl
      have w2 := walk_between_local hfe (Nat.zero_le i) hiL.le
      rw [hfL, ← hf0] at w1
      have wc : Walk D A (f i) (f i) (((L - j) + i) + 1) :=
        Walk.step (hmem j hjL.le) hDij (w1.append w2)
      exact hL_min (((L - j) + i) + 1) (by omega) ⟨by omega, f i, hmem i hiL.le, wc⟩
  let idxPairs : Finset (ℕ × ℕ) :=
    (range L ×ˢ range L).filter fun p =>
      p.1 ≠ p.2 ∧ p.2 ≠ (p.1 + 1) % L ∧ p.1 ≠ (p.2 + 1) % L
  let miss : Finset (ℕ × ℕ) := idxPairs.image fun p => (f p.1, f p.2)
  have hmiss_card : miss.card = idxPairs.card := by
    apply card_image_of_injOn
    intro p hp q' hq' heq
    have hp1 : p.1 < L := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1
    have hp2 : p.2 < L := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2
    have hq1 : q'.1 < L := mem_range.mp (mem_product.mp (mem_filter.mp hq').1).1
    have hq2 : q'.2 < L := mem_range.mp (mem_product.mp (mem_filter.mp hq').1).2
    have h1 : p.1 = q'.1 := by
      rcases lt_trichotomy p.1 q'.1 with h | h | h
      · exact (hne_idx p.1 q'.1 h hq1 (Prod.mk.inj heq).1).elim
      · exact h
      · exact (hne_idx q'.1 p.1 h hp1 (Prod.mk.inj heq).1.symm).elim
    have h2 : p.2 = q'.2 := by
      rcases lt_trichotomy p.2 q'.2 with h | h | h
      · exact (hne_idx p.2 q'.2 h hq2 (Prod.mk.inj heq).2).elim
      · exact h
      · exact (hne_idx q'.2 p.2 h hp2 (Prod.mk.inj heq).2.symm).elim
    exact Prod.ext h1 h2
  have hidx_card : L * (L - 3) ≤ idxPairs.card := by
    -- Partition by first coordinate i ∈ range L: each i excludes at most 3 j's: {i, (i+1)%L, (i+L-1)%L}!
    have hrow : ∀ i ∈ range L, L - 3 ≤
        ((range L).filter fun j => i ≠ j ∧ j ≠ (i + 1) % L ∧ i ≠ (j + 1) % L).card := by
      intro i hi
      have hiL : i < L := mem_range.mp hi
      let bad : Finset ℕ := {i, (i + 1) % L, (i + L - 1) % L}
      have hsub : range L \ bad ⊆ (range L).filter fun j => i ≠ j ∧ j ≠ (i + 1) % L ∧ i ≠ (j + 1) % L := by
        intro j hj
        obtain ⟨hjR, hjnb⟩ := mem_sdiff.mp hj
        have hjL : j < L := mem_range.mp hjR
        have hji : j ≠ i := fun e => hjnb (by rw [e]; exact mem_insert_self _ _)
        have hjnext : j ≠ (i + 1) % L := fun e => hjnb (by rw [e]; exact mem_insert_of_mem (mem_insert_self _ _))
        have hjprev : j ≠ (i + L - 1) % L := fun e =>
          hjnb (by rw [e]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        refine mem_filter.mpr ⟨hjR, hji.symm, hjnext, ?_⟩
        intro heq
        apply hjprev
        by_cases hjL1 : j + 1 < L
        · rw [Nat.mod_eq_of_lt hjL1] at heq
          have : i + L - 1 = j + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjL]
        · have hjend : j = L - 1 := by omega
          rw [hjend, Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.mod_self] at heq
          subst heq
          rw [zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
          exact hjend
      have hbad3 : bad.card ≤ 3 :=
        ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)).trans (by simp)
      have hsd := card_le_card hsub
      have hdiff : (range L).card - bad.card ≤ (range L \ bad).card := le_card_sdiff bad (range L)
      rw [card_range] at hdiff
      omega
    have hbij : idxPairs.card =
        ∑ i ∈ range L, ((range L).filter fun j => i ≠ j ∧ j ≠ (i + 1) % L ∧ i ≠ (j + 1) % L).card := by
      have hpeq : idxPairs = (range L).biUnion fun i =>
          ((range L).filter fun j => i ≠ j ∧ j ≠ (i + 1) % L ∧ i ≠ (j + 1) % L).image (fun j => (i, j)) := by
        ext ⟨i, j⟩
        simp only [idxPairs, mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hi, hj⟩, h⟩
          exact ⟨i, hi, j, ⟨hj, h⟩, rfl, rfl⟩
        · rintro ⟨i', hi', j', ⟨hj', h⟩, rfl, rfl⟩
          exact ⟨⟨hi', hj'⟩, h⟩
      rw [hpeq, card_biUnion]
      · refine sum_congr rfl fun i _ => ?_
        exact card_image_of_injective _ fun a b h => (Prod.mk.inj h).2
      · intro i _ i' _ hne
        exact Finset.disjoint_left.mpr fun p hp hp' => by
          obtain ⟨_, _, rfl⟩ := mem_image.mp hp
          obtain ⟨_, _, h2⟩ := mem_image.mp hp'
          exact hne (Prod.mk.inj h2).1.symm
    rw [hbij]
    calc L * (L - 3) = ∑ _i ∈ range L, (L - 3) := by rw [sum_const, card_range, smul_eq_mul]
      _ ≤ _ := sum_le_sum hrow
  let fwd := A.offDiag.filter fun e => D e.1 e.2 = true
  let bwd := A.offDiag.filter fun e => D e.2 e.1 = true
  have hdisj_fb : Disjoint fwd bwd := by
    rw [disjoint_left]
    intro e he1 he2
    have hmem' := mem_offDiag.mp (mem_filter.mp he1).1
    exact digonfree free (by omega) hmem'.1 hmem'.2.1 (mem_filter.mp he1).2 (mem_filter.mp he2).2
  have hmiss_off : miss ⊆ A.offDiag := by
    intro e he
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp he
    have h1 := mem_filter.mp hij
    have hiL : i < L := mem_range.mp (mem_product.mp h1.1).1
    have hjL : j < L := mem_range.mp (mem_product.mp h1.1).2
    have hne : f i ≠ f j := by
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact hne_idx i j hlt hjL
      · exact (h1.2.1 heq).elim
      · exact (hne_idx j i hgt hiL).symm
    exact mem_offDiag.mpr ⟨hmem i hiL.le, hmem j hjL.le, hne⟩
  have hdisj_mf : Disjoint miss (fwd ∪ bwd) := by
    rw [disjoint_left]
    intro e he hfb
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp he
    have h1 := mem_filter.mp hij
    have hiL : i < L := mem_range.mp (mem_product.mp h1.1).1
    have hjL : j < L := mem_range.mp (mem_product.mp h1.1).2
    rcases mem_union.mp hfb with hf | hb
    · exact hno_chord i j hiL hjL h1.2.1 h1.2.2.1 (mem_filter.mp hf).2
    · exact hno_chord j i hjL hiL h1.2.1.symm h1.2.2.2 (mem_filter.mp hb).2
  have hsub : miss ∪ (fwd ∪ bwd) ⊆ A.offDiag :=
    union_subset hmiss_off (union_subset (filter_subset _ _) (filter_subset _ _))
  have hcard := card_le_card hsub
  have hfwd_eq : fwd.card = ∑ u ∈ A, (inN D A u).card := by
    have hswap : fwd.card = (A.offDiag.filter fun e => D e.2 e.1 = true).card := by
      refine card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro e he
        have hm := mem_filter.mp he
        have ho := mem_offDiag.mp hm.1
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨ho.2.1, ho.1, ho.2.2.symm⟩, hm.2⟩
      · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro e he
        have hm := mem_filter.mp he
        have ho := mem_offDiag.mp hm.1
        exact ⟨(e.2, e.1), mem_filter.mpr ⟨mem_offDiag.mpr ⟨ho.2.1, ho.1, ho.2.2.symm⟩, hm.2⟩, rfl⟩
    rw [hswap]
    have hbwd_eq : (A.offDiag.filter fun e => D e.2 e.1 = true) =
        A.biUnion fun u => (inN D A u).image fun x => (u, x) := by
      ext ⟨u, x⟩
      simp only [mem_filter, mem_offDiag, mem_biUnion, mem_image, mem_inN, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hx, _⟩, hxu⟩
        exact ⟨u, hu, x, ⟨hx, hxu⟩, rfl, rfl⟩
      · rintro ⟨u', hu', x', ⟨hx', hxu'⟩, rfl, rfl⟩
        exact ⟨⟨hu', hx', fun h => loopfree free (by omega) hu' (h ▸ hxu')⟩, hxu'⟩
    rw [hbwd_eq, card_biUnion]
    · exact sum_congr rfl fun u _ => card_image_of_injective _ fun a b h => (Prod.mk.inj h).2
    · intro u _ v' _ huv
      exact Finset.disjoint_left.mpr fun e he1 he2 => by
        obtain ⟨_, _, rfl⟩ := mem_image.mp he1
        obtain ⟨_, _, h2⟩ := mem_image.mp he2
        exact huv (Prod.mk.inj h2).1.symm
  have hbwd_card : bwd.card = ∑ u ∈ A, (inN D A u).card := by
    have hbwd_eq : bwd = A.biUnion fun u => (inN D A u).image fun x => (u, x) := by
      ext ⟨u, x⟩
      simp only [bwd, mem_filter, mem_offDiag, mem_biUnion, mem_image, mem_inN, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hx, _⟩, hxu⟩
        exact ⟨u, hu, x, ⟨hx, hxu⟩, rfl, rfl⟩
      · rintro ⟨u', hu', x', ⟨hx', hxu'⟩, rfl, rfl⟩
        exact ⟨⟨hu', hx', fun h => loopfree free (by omega) hu' (h ▸ hxu')⟩, hxu'⟩
    rw [hbwd_eq, card_biUnion]
    · exact sum_congr rfl fun u _ => card_image_of_injective _ fun a b h => (Prod.mk.inj h).2
    · intro u _ v' _ huv
      exact Finset.disjoint_left.mpr fun e he1 he2 => by
        obtain ⟨_, _, rfl⟩ := mem_image.mp he1
        obtain ⟨_, _, h2⟩ := mem_image.mp he2
        exact huv (Prod.mk.inj h2).1.symm
  rw [card_union_of_disjoint hdisj_mf, card_union_of_disjoint hdisj_fb, hfwd_eq, hbwd_card,
    offDiag_card, hmiss_card] at hcard
  have hmul : A.card * (A.card - 1) = A.card * A.card - A.card := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hmono : (q + 1) * (q - 2) ≤ L * (L - 3) := Nat.mul_le_mul hLq (by omega)
  omega

/-- Generic `CHGraphFamilies` wrapper: ALL-`3 ≤ q` shortest-cycle non-adjacent diagonal savings
(ZERO dependency on `CatalogSync.three_free`!). -/
theorem carrier_shortest_cycle_nonadj_savings_all_q {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) :
    ∀ A ⊆ V, A.Nonempty → (∀ u ∈ A, 1 ≤ (inN D A u).card) →
      2 * (∑ u ∈ A, (inN D A u).card) + (q + 1) * (q - 2) ≤ A.card * (A.card - 1) :=
  fun _ hAV hne hmin => shortest_cycle_nonadj_savings_all_q hq (free.mono_set hAV) hne hmin

/-- Non-reducible wrapper keeping `D` and `V` in Aesop `conclusionDeps`. -/
def AllQStableBlocksCap (D : CH.Digraph) (V : Finset ℕ) (q r : ℕ) : Prop :=
  ¬HasIndepSet D V (2 * ((q + 1) / 2)) → ∀ X Y : Finset ℕ, X ⊆ V → Y ⊆ V →
    X.Nonempty → Y.Nonempty → StableBetween D X Y → X.card + Y.card + r ≤ V.card

/-- **Item #5 (All-`3 ≤ q` Disjoint Stable-Blocks Cap, ZERO `three_free` dependency!):**
for EVERY `3 ≤ q`, on any `q`-free carrier with `∀ x ∈ V, r ≤ |outN D V x|`, if
`¬HasIndepSet D V (2 * ((q + 1) / 2))` then any two nonempty stable-between subsets `X, Y ⊆ V`
satisfy `X.card + Y.card + r ≤ V.card`! -/
theorem carrier_all_q_stable_blocks_cap {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (degree : ∀ x ∈ V, r ≤ (outN D V x).card) :
    AllQStableBlocksCap D V q r := by
  classical
  set k := (q + 1) / 2
  have hk2 : 2 ≤ k := by omega
  have h2km1 : 2 * k - 1 ≤ q := by omega
  intro hno2k X Y hXV hYV hXne hYne hstab
  have hdisj : Disjoint X Y := hstab.1
  have hno_one : ¬HasIndepSet D X k ∨ ¬HasIndepSet D Y k := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨Ix, ⟨hIxX, hIx_ind⟩, hIx_c⟩, ⟨Iy, ⟨hIyY, hIy_ind⟩, hIy_c⟩⟩ := hboth
    have hdisjI : Disjoint Ix Iy := disjoint_left.mpr fun z hzX hzY =>
      disjoint_left.mp hdisj (hIxX hzX) (hIyY hzY)
    apply hno2k
    refine ⟨Ix ∪ Iy, ⟨union_subset (hIxX.trans hXV) (hIyY.trans hYV), ?_⟩, ?_⟩
    · intro a ha b hb
      rcases mem_union.mp ha with haX | haY <;> rcases mem_union.mp hb with hbX | hbY
      · exact hIx_ind a haX b hbX
      · exact (hstab.2 a (hIxX haX) b (hIyY hbY)).1
      · exact (hstab.2 b (hIxX hbX) a (hIyY haY)).2
      · exact hIy_ind a haY b hbY
    · rw [card_union_of_disjoint hdisjI]; omega
  rcases hno_one with hnoX | hnoY
  · obtain ⟨s, hsX, hssink⟩ := sink_of_qfree_no_indep hk2 (qfree_mono_le h2km1 free) hXV hXne hnoX
    have hdisj_out : Disjoint (outN D V s) (X ∪ Y) := by
      rw [disjoint_left]
      intro u huO huXY
      have hsu : D s u = true := (mem_outN.mp huO).2
      rcases mem_union.mp huXY with huX | huY
      · exact hssink u huX hsu
      · have := (hstab.2 s hsX u huY).1
        rw [this] at hsu; cases hsu
    have hout_sub : outN D V s ⊆ V := fun _ h => (mem_outN.mp h).1
    have hcard := card_le_card (union_subset hout_sub (union_subset hXV hYV))
    rw [card_union_of_disjoint hdisj_out, card_union_of_disjoint hdisj] at hcard
    have hdeg := degree s (hXV hsX)
    omega
  · obtain ⟨s, hsY, hssink⟩ := sink_of_qfree_no_indep hk2 (qfree_mono_le h2km1 free) hYV hYne hnoY
    have hdisj_out : Disjoint (outN D V s) (X ∪ Y) := by
      rw [disjoint_left]
      intro u huO huXY
      have hsu : D s u = true := (mem_outN.mp huO).2
      rcases mem_union.mp huXY with huX | huY
      · have := (hstab.2 u huX s hsY).2
        rw [this] at hsu; cases hsu
      · exact hssink u huY hsu
    have hout_sub : outN D V s ⊆ V := fun _ h => (mem_outN.mp h).1
    have hcard := card_le_card (union_subset hout_sub (union_subset hXV hYV))
    rw [card_union_of_disjoint hdisj_out, card_union_of_disjoint hdisj] at hcard
    have hdeg := degree s (hYV hsY)
    omega

/-- **Item #6a (All-`3 ≤ q` Semidegree Vertex — Retires `CatalogSync.three_free`!):** -/
theorem qfree_ge_three_degree_vertex {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq : 3 ≤ q) (hV : V.Nonempty) (hf : QFree D V q) :
    ∃ u ∈ V, 1 + 2 * (outN D V u).card + (inN D V u).card ≤ V.card :=
  qfree_three_degree_vertex hV (qfree_mono_le hq hf)

/-- **Item #6b (All-`3 ≤ q` `NoOutFork` Out-Neighborhood Sink — Retires `CatalogSync.three_free`!):** -/
theorem outFork_exists_sink_all_q {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq : 3 ≤ q) (hf : QFree D V q) (fork : OutFork.NoOutFork D V)
    {u : ℕ} (hu : u ∈ V) (hne : (outN D V u).Nonempty) :
    ∃ s ∈ outN D V u, ∀ t ∈ outN D V u, ¬ D s t = true :=
  OutFork.exists_sink (qfree_mono_le hq hf) fork hu hne

/-- **Item #6c (All-`3 ≤ q` `NoOutFork` Fisher Law — Retires `CatalogSync.three_free`!):** -/
theorem law_of_noOutFork_all_q {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq : 3 ≤ q) (hV : V.Nonempty) (hf : QFree D V q) (fork : OutFork.NoOutFork D V)
    {c : ℝ} (hc : 0 ≤ c) :
    Law (fun x y : V => D x y = true) c :=
  law_of_noOutFork_three hV (qfree_mono_le hq hf) fork hc

/-- **Item #7a (All-`3 ≤ q` Counterexample Low In-Degree Vertex):**
on any `q`-free carrier (`3 ≤ q`) with `|W| ≤ q * r` and `∀ x ∈ W, r ≤ |outN D W x|`,
there exists a vertex `u ∈ W` with `((inN D W u).card : ℝ) + 1 ≤ ((q : ℝ) - coefficient q) * r`!
(At `q = 3`, `coefficient 3 = 2` gives `inDeg u + 1 ≤ r`, i.e., `inDeg u < r`!) -/
theorem ch_all_q_counterexample_low_indegree {D : CH.Digraph} {W : Finset ℕ} {q r : ℕ}
    (hq : 3 ≤ q) (hW : W.Nonempty) (free : QFree D W q)
    (outD : ∀ x ∈ W, r ≤ (outN D W x).card) (bad : W.card ≤ q * r) :
    ∃ u ∈ W, ((inN D W u).card : ℝ) + 1 ≤ ((q : ℝ) - coefficient q) * (r : ℝ) := by
  obtain ⟨u, huW, hdeg⟩ := qfree_degree_vertex hq hW free
  have hspec := shellRoot_spec hq
  have hsc := coefficient_scale hq
  have hcoeff_nn : 0 ≤ coefficient q := by
    by_contra! hlt
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hspec.1.le) hlt.le
    linarith only [h1, hsc, hspec.1]
  have hout_r : (r : ℝ) ≤ ((outN D W u).card : ℝ) := by exact_mod_cast outD u huW
  have hW_le : (W.card : ℝ) ≤ (q : ℝ) * (r : ℝ) := by exact_mod_cast bad
  have hmul : coefficient q * (r : ℝ) ≤ coefficient q * ((outN D W u).card : ℝ) :=
    mul_le_mul_of_nonneg_left hout_r hcoeff_nn
  refine ⟨u, huW, ?_⟩
  linarith only [hdeg, hmul, hW_le]

/-- **Item #7b (All-`2 ≤ q` `MissedTargetReplay` Singleton Closure):**
lifts `MissedTargetReplay.singleton_closes_of_smaller` from `q = 3` to ALL `2 ≤ q`! -/
theorem singleton_closes_of_smaller_all_q {D : CH.Digraph} {W : Finset ℕ} {q d : ℕ}
    (hq : 2 ≤ q) (free : QFree D W q) (smaller : WeightedSD.SmallerSmallRow q W.card)
    (order : W.card = q * d + 1)
    (lower : ∀ x ∈ W, d ≤ (outN D W x).card)
    (attained : ∃ x ∈ W, (outN D W x).card = d)
    (singleton : ∀ x ∈ W, (DegreeSevenShell.positiveBall D W x q).card + q ≤ q * (outN D W x).card) :
    False := by
  classical
  obtain ⟨x, hx, dx⟩ := attained
  have full := MissedTargetReplay.full_ball_of_smaller hq free smaller order.le lower hx
  have cut := singleton x hx
  rw [DegreeSevenShell.positiveBall, full, Finset.card_erase_of_mem hx, dx] at cut
  omega

/-- **Item #6c (Catalog Wrapper, `c = 1` — Zero Unanchored `0 ≤ c` Slot!):** -/
theorem law_of_noOutFork_one_all_q {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq : 3 ≤ q) (hV : V.Nonempty) (hf : QFree D V q) (fork : OutFork.NoOutFork D V) :
    Law (fun x y : V => D x y = true) 1 :=
  law_of_noOutFork_all_q hq hV hf fork zero_le_one

end AllQCombinatorialLifts

/-! ### Section 3b — Catalog-Native `(q : ℝ)` Wrappers (Zero Unanchored `0 ≤ c` Slots!) -/

section CatalogNatEndpointWrappers

open OAI.SeymourSecondNeighborhood LeanCH.BR.FiniteDual LeanCH.Fisher LeanCH.Fisher.Growth
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem endpoint_missing_cut_all_q {A : V → V → Prop} {q : ℕ}
    (ori : ∀ u v, A u v → ¬ A v u) (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (eq : ∀ i, w i + (q : ℝ) * weight w (A i) = 1)
    (proper : ProperEndpointRows A (q : ℝ) w) (u : V) (out : ∃ v, A u v) :
    ((q : ℝ) - 1) + w u ≤ (q : ℝ) ^ 2 * weight w (fun j => Missing A j u) :=
  endpoint_missing_cut_all_c ori tri (Nat.cast_nonneg q) hw eq proper u out

theorem endpoint_cut_moment_all_q {A : V → V → Prop} {q : ℕ}
    (ori : ∀ u v, A u v → ¬ A v u) (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (eq : ∀ i, w i + (q : ℝ) * weight w (A i) = 1)
    (proper : ProperEndpointRows A (q : ℝ) w) (out : ∀ u, ∃ v, A u v) :
    (3 * (q : ℝ) - 1) * (∑ i, w i) + ((q : ℝ) - 1) ^ 2 * (∑ i, w i ^ 2) ≤
      (q : ℝ) ^ 2 * (∑ i, w i) ^ 2 :=
  endpoint_cut_moment_all_c ori tri (Nat.cast_nonneg q) hw eq proper out

theorem endpoint_neighbor_escape_all_q {A : V → V → Prop} {q : ℕ}
    (ori : ∀ u v, A u v → ¬ A v u) (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    {w r : V → ℝ} (hw : ∀ j, 0 ≤ w j) (eq : ∀ j, w j + (q : ℝ) * weight w (A j) = 1 + r j)
    (proper : ProperEndpointRows A (q : ℝ) w) (u : V) (out : ∃ v, A u v) :
    ∃ v, A u v ∧
      (q : ℝ) ^ 2 * weight w (fun j => A u j ∧ A v j) + w u + (q : ℝ) * w v ≤ 1 + r u ∧
      ((q : ℝ) - 1) + w u - r u + (q : ℝ) * r v ≤ (q : ℝ) ^ 2 * weight w (fun j => A v j ∧ ¬ A u j) ∧
      weight w (fun j => A v j ∧ ¬ A u j) ≤ weight w (fun j => Missing A j u) :=
  endpoint_neighbor_escape_all_c ori tri (Nat.cast_nonneg q) hw eq proper u out

theorem endpoint_surplus_missing_all_q {A : V → V → Prop} {q : ℕ}
    (ori : ∀ u v, A u v → ¬ A v u) (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    {w r : V → ℝ} (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, 0 ≤ r j)
    (eq : ∀ j, w j + (q : ℝ) * weight w (A j) = 1 + r j)
    (proper : ProperEndpointRows A (q : ℝ) w) (u : V) (out : ∃ v, A u v) :
    ((q : ℝ) - 1) + w u - r u ≤ (q : ℝ) ^ 2 * weight w (fun j => Missing A j u) :=
  endpoint_surplus_missing_all_c ori tri (Nat.cast_nonneg q) hw hr eq proper u out

theorem endpoint_surplus_moment_all_q {A : V → V → Prop} {q : ℕ}
    (ori : ∀ u v, A u v → ¬ A v u) (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    {w r : V → ℝ} (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, 0 ≤ r j)
    (eq : ∀ j, w j + (q : ℝ) * weight w (A j) = 1 + r j)
    (proper : ProperEndpointRows A (q : ℝ) w) (out : ∀ u, ∃ v, A u v) :
    (3 * (q : ℝ) - 1) * (∑ i, w i) + ((q : ℝ) - 1) ^ 2 * (∑ i, w i ^ 2) +
        (2 * (q : ℝ) - 1) * (∑ i, w i * r i) ≤
      (q : ℝ) ^ 2 * (∑ i, w i) ^ 2 :=
  endpoint_surplus_moment_all_c ori tri (Nat.cast_nonneg q) hw hr eq proper out

theorem endpoint_shared_neighbor_all_q {I : Type*} {A : V → V → Prop} {q : ℕ}
    (ori : ∀ u v, A u v → ¬ A v u) (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    (u : V) {W : I → V → ℝ} {b : I → ℝ} {r : I → V → ℝ}
    (nn : ∀ i j, 0 ≤ W i j) (load : ∀ i v, W i v + (q : ℝ) * weight (W i) (A v) = b i + r i v) :
    let S := Finset.univ.filter (A u)
    (∃ p : S → ℝ, p ∈ simplex ∧ ∀ v : S, p v + (q : ℝ) * weight p (fun j : S => A j v) ≤ 1) →
    ∃ p : S → ℝ, p ∈ simplex ∧ ∀ i,
      ((q : ℝ) - 1) * b i + W i u - r i u + (q : ℝ) * ∑ v : S, p v * r i v ≤
        (q : ℝ) ^ 2 * weight (W i) (fun j => Missing A j u) :=
  endpoint_shared_neighbor_all_c (Nat.cast_nonneg q) ori tri u nn load

theorem endpoint_missing_cut_all_q_univ {A : V → V → Prop} {q : ℕ}
    (ori : ∀ u v, A u v → ¬ A v u) (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (eq : ∀ i, w i + (q : ℝ) * weight w (A i) = 1)
    (proper : ProperEndpointRows A (q : ℝ) w) (out : ∀ u, ∃ v, A u v) :
    ∀ u : V, ((q : ℝ) - 1) + w u ≤ (q : ℝ) ^ 2 * weight w (fun j => Missing A j u) :=
  fun u => endpoint_missing_cut_all_q ori tri hw eq proper u (out u)

theorem endpoint_neighbor_escape_all_q_univ {A : V → V → Prop} {q : ℕ}
    (ori : ∀ u v, A u v → ¬ A v u) (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    {w : V → ℝ} (hw : ∀ j, 0 ≤ w j) (eq : ∀ j, w j + (q : ℝ) * weight w (A j) = 1)
    (proper : ProperEndpointRows A (q : ℝ) w) (out : ∀ u, ∃ v, A u v) :
    ∀ u : V, ∃ v, A u v ∧
      (q : ℝ) ^ 2 * weight w (fun j => A u j ∧ A v j) + w u + (q : ℝ) * w v ≤ 1 ∧
      ((q : ℝ) - 1) + w u ≤ (q : ℝ) ^ 2 * weight w (fun j => A v j ∧ ¬ A u j) ∧
      weight w (fun j => A v j ∧ ¬ A u j) ≤ weight w (fun j => Missing A j u) := by
  intro u
  have h := endpoint_neighbor_escape_all_q (r := fun _ => 0) ori tri hw
    (fun j => by simpa using eq j) proper u (out u)
  simpa using h

theorem endpoint_qth_layer_all_q_univ {A : V → V → Prop} {q : ℕ} (hq : 2 ≤ q)
    (free : ShortFree A q) {w : V → ℝ}
    (eq : ∀ j, w j + (q : ℝ) * weight w (A j) = 1)
    (proper : ProperEndpointRows A (q : ℝ) w) (out : ∀ u, ∃ v, A u v) :
    ∀ u : V, let S := ball A (q - 2) (image A {u})
      u ∉ S ∧ u ∉ image A S ∧ ∃ v ∈ S,
        1 ≤ mass w S + (q : ℝ) * mass w ((Finset.univ.filter (A v)) \ S) := by
  intro u
  have h := endpoint_qth_layer_all_q (r := fun _ => 0) hq free
    (fun j => by simpa using eq j) proper u (out u)
  simpa using h

end
end CatalogNatEndpointWrappers

/-! ### Section 4 — Pass 5 `CHGraphFamilies` Catalog Registrations & Axiom Audits -/

-- Parametric Fisher Endpoint rules (catalog-native `q : ℕ` cast — ZERO unanchored `0 ≤ c` slots!)
ch_catalog_forward endpoint_missing_cut_all_q [ori, tri, hw, eq, proper, out]
ch_catalog_forward endpoint_missing_cut_all_q_univ [ori, tri, hw, eq, proper, out]
ch_catalog_forward endpoint_cut_moment_all_q [ori, tri, hw, eq, proper, out]
ch_catalog_forward endpoint_neighbor_escape_all_q [ori, tri, hw, eq, proper, out]
ch_catalog_forward endpoint_neighbor_escape_all_q_univ [ori, tri, hw, eq, proper, out]
ch_catalog_forward endpoint_surplus_missing_all_q [ori, tri, hw, hr, eq, proper, out]
ch_catalog_forward endpoint_surplus_moment_all_q [ori, tri, hw, hr, eq, proper, out]
ch_catalog_forward endpoint_qth_layer_all_q [hq, free, eq, proper, out]
ch_catalog_forward endpoint_qth_layer_all_q_univ [hq, free, eq, proper, out]
ch_catalog_forward endpoint_shared_neighbor_all_q [ori, tri, nn, load]
ch_catalog_forward endpoint_mixture_cuts_all_q [hq, ori, tri, hx, hy, xp, yp, sums, low, child, ha]

-- Zero-split all-`3 ≤ q` tight-regular & combinatorial lifts (NO redundant `qfree_ge_three_degree_vertex`)
ch_catalog_forward carrier_all_q_in_O_head_cap [hq, free, reg, order, hs, none]
ch_catalog_forward carrier_all_q_him_cap [hq, free, reg, order, hs, none]
ch_catalog_forward carrier_all_q_biclique_cap [hq, free, reg, order, hs, lower]
ch_catalog_forward carrier_shortest_cycle_nonadj_savings_all_q [hq, free]
ch_catalog_forward carrier_all_q_stable_blocks_cap [hq, free, degree]
ch_catalog_forward outFork_exists_sink_all_q [hq, hf, fork, hu, hne]
ch_catalog_forward law_of_noOutFork_one_all_q [hq, hV, hf, fork]
ch_catalog_forward ch_all_q_counterexample_low_indegree [hq, hW, free, outD, bad]
ch_catalog_forward singleton_closes_of_smaller_all_q [hq, free, smaller, order, lower, attained, singleton]

-- Axiom audits for every public theorem
ch_catalog_axioms endpoint_missing_cut_all_c
ch_catalog_axioms endpoint_cut_moment_all_c
ch_catalog_axioms endpoint_neighbor_escape_all_c
ch_catalog_axioms endpoint_surplus_missing_all_c
ch_catalog_axioms endpoint_surplus_moment_all_c
ch_catalog_axioms endpoint_third_layer_all_c
ch_catalog_axioms endpoint_qth_layer_all_q
ch_catalog_axioms endpoint_shared_neighbor_all_c
ch_catalog_axioms endpoint_mixture_cuts_all_q
ch_catalog_axioms endpoint_missing_cut_all_q
ch_catalog_axioms endpoint_cut_moment_all_q
ch_catalog_axioms endpoint_neighbor_escape_all_q
ch_catalog_axioms endpoint_surplus_missing_all_q
ch_catalog_axioms endpoint_surplus_moment_all_q
ch_catalog_axioms endpoint_shared_neighbor_all_q
ch_catalog_axioms endpoint_missing_cut_all_q_univ
ch_catalog_axioms endpoint_neighbor_escape_all_q_univ
ch_catalog_axioms endpoint_qth_layer_all_q_univ
ch_catalog_axioms all_q_in_O_head_cap
ch_catalog_axioms all_q_him_cap
ch_catalog_axioms k_fold_all_q_biclique_cap
ch_catalog_axioms carrier_all_q_in_O_head_cap
ch_catalog_axioms carrier_all_q_him_cap
ch_catalog_axioms carrier_all_q_biclique_cap
ch_catalog_axioms shortest_cycle_nonadj_savings_all_q
ch_catalog_axioms carrier_shortest_cycle_nonadj_savings_all_q
ch_catalog_axioms carrier_all_q_stable_blocks_cap
ch_catalog_axioms qfree_ge_three_degree_vertex
ch_catalog_axioms outFork_exists_sink_all_q
ch_catalog_axioms law_of_noOutFork_all_q
ch_catalog_axioms law_of_noOutFork_one_all_q
ch_catalog_axioms ch_all_q_counterexample_low_indegree
ch_catalog_axioms singleton_closes_of_smaller_all_q

end LeanCH.BR.Closure.AllQEndpointAndQ3Lifts
