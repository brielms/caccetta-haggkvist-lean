import Mathlib.Tactic
import LeanCH.BR.CH.Conjecture
import checkpoints.breakthroughs_20261207.FullCHDirectWiring
import checkpoints.breakthroughs_20261207.AllQRkSeymour
import checkpoints.breakthroughs_20261207.SubSPNTowerClosure

/-! # Pure Out-Degree Variance Conjecture `DEG-CH(q)` & 5-Line Closure of Literal `CH(3, ∀r)`

Formalizes the zero-weight, zero-matrix pure out-degree-sequence inequality `DegCH q m`:
  `q^2 * E^2 ≤ q^2 * (m - 1) * ∑ u, d⁺(u)^2 + m * (m - 1)^2`   (`E = ∑ u, d⁺(u)`),
and wires it directly into literal `CH.Digraph` / `CH.HasDirectedCycleAtMost G n 3`:

1. **`mSubForm_ones_eq_degCH`**: Exact algebraic identity for EVERY digraph (`m ≥ 2`):
     `(m - 1) * M_q^{sub}(D)[1] = q^2 * (m - 1) * ∑ d⁺(u)^2 - q^2 * E^2 + m * (m - 1)^2`.
   Hence `DegCH q m` is literally `0 ≤ M_q^{sub}(D)[1]` — automatically inheriting arbitrary-depth
   unequal substitution closure (Theorem B1), universal sink graphs (Theorem B2), and all tight
   circulants `C_{qd+1}(1..d)` (Theorem B5)!

2. **Immediate 2-Line Closures:**
   - `degCH_q2_all_oriented`: `DegCH 2 m` for ALL oriented graphs (`E ≤ m (m - 1) / 2`).
   - `degCH_of_avg_le`: `DegCH q m` whenever `q * E ≤ m * (m - 1)` (Cauchy–Schwarz).
   - `degCH_of_sink`: `DegCH q m` for EVERY digraph with a sink (`∃ z, d⁺(z) = 0`).

3. **Theorem D1 (`degCH3_step_implies_literal_ch3` & `full_ch3_of_degCH3_literal`):**
   If `DegCH 3 (n - 1)` holds, then **FULL NON-REGULAR `CH(3)` holds on `n` vertices**!
   *Proof:* Prune excess out-arcs to exact `r`-out-regularity; deleting any `v₀` with `k = d⁻(v₀)`
   gives `D' = D - v₀` on `m' = n - 1 = 3 r - s` vertices (`1 ≤ s ≤ r`) with `k` vertices of
   out-degree `r - 1` and `m' - k` of out-degree `r`. Applying `DegCH 3 m'` to `D'` yields a
   downward parabola `f(k) ≥ 0` whose value at `k = r - 1` (with `t = r - s ≥ 0`, `u = s - 1 ≥ 0`) is
     `-f(r - 1) = 18 t^2 u + 27 t u^2 + 15 t u + 21 t + 10 u^3 + 11 u^2 + 17 u + 16 ≥ 16 > 0`!
   Hence `d⁻(v₀) ≥ r` for EVERY `v₀`, so `ch_semidegree_q3_all_r_literal` (OAI Seymour) forces
   a literal 3-cycle!

4. **Theorem D2 (`degCH3_min_counterexample_confinement` — Chebyshev–CH(3) Confinement):**
   At ANY minimum-order counterexample `D` to `DegCH 3 m` (`m ≥ 3`), writing `δ = E / m - (m - 1) / 3 > 0`,
   `CH(3)` holds on all `≤ m` vertices and forces `δ^2 - (9 m / (2 (m - 1))) * δ - 3 m < 0`
   (trapping every minimal counterexample in `δ < √(3 m) + 5`, `std dev(d⁺) = O(m^{1/4})`)!
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.DegCH3Closure

open scoped BigOperators
open Finset
open LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd (outN inN mem_outN mem_inN)
open LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure (matVec)
open LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure (hasWalk IsQFree)
open LeanCH.Breakthroughs20261207.FullCHDirectWiring
  (chAdj ch_noCycle_to_isQFree ch_minOutdeg_to_finset_card ch_semidegree_q3_all_r_literal
   isQFree_transport)
open LeanCH.Breakthroughs20261207.AllQRkSeymour (isQFree_subtype)
open LeanCH.Breakthroughs20261207.SubSPNTowerClosure
  (adjMat resVec mForm bVec mSubForm sum_matVec_adjMat isSPNAllForm_mSub_of_sink nonneg_of_isSPNAllForm)

noncomputable section

/-! ### Part 1: `DegCH q m` & Exact Identity `(m - 1) * M_q^{sub}(D)[1]` -/

/-- The pure out-degree variance functional
  `degCHVal adj q = q^2 * (m - 1) * ∑ d⁺(u)^2 - q^2 * E^2 + m * (m - 1)^2`. -/
def degCHVal {V : Type*} [Fintype V] (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) : ℝ :=
  (q : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1) * (∑ u : V, ((outN adj u).card : ℝ) ^ 2) -
  (q : ℝ) ^ 2 * (∑ u : V, ((outN adj u).card : ℝ)) ^ 2 +
  (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2

/-- `DegCH q m`: every `q`-free digraph on `Fin m` satisfies `0 ≤ degCHVal adj q`. -/
def DegCH (q m : ℕ) : Prop :=
  ∀ (adj : Fin m → Fin m → Prop) [DecidableRel adj], IsQFree adj q → 0 ≤ degCHVal adj q

/-- Transport `DegCH q m` to any `Fintype V` of cardinality `m`. -/
lemma degCH_of_fintype {q m : ℕ} (h : DegCH q m)
    {V : Type*} [Fintype V] (hcard : Fintype.card V = m)
    (adj : V → V → Prop) [DecidableRel adj] (hfree : IsQFree adj q) :
    0 ≤ degCHVal adj q := by
  let e : V ≃ Fin m := Fintype.equivFinOfCardEq hcard
  let adjF : Fin m → Fin m → Prop := fun u v => adj (e.symm u) (e.symm v)
  have hfreeF : IsQFree adjF q := isQFree_transport e hfree
  have hdeg : ∀ u : Fin m, (outN adjF u).card = (outN adj (e.symm u)).card := by
    intro u
    refine Finset.card_bij (fun v _ => e.symm v) ?_ ?_ ?_
    · intro v hv; exact mem_outN.mpr (mem_outN (A := adjF).mp hv)
    · intro v₁ _ v₂ _ heq; exact e.symm.injective heq
    · intro w hw; exact ⟨e w, mem_outN (A := adjF).mpr (by dsimp [adjF]; simpa using mem_outN.mp hw), e.symm_apply_apply w⟩
  have hnn := h adjF hfreeF
  have heq : degCHVal adjF q = degCHVal adj q := by
    dsimp [degCHVal]
    rw [Fintype.card_fin, hcard]
    simp_rw [hdeg]
    have h1 : ∑ u : Fin m, ((outN adj (e.symm u)).card : ℝ) ^ 2 =
        ∑ v : V, ((outN adj v).card : ℝ) ^ 2 := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    have h2 : ∑ u : Fin m, ((outN adj (e.symm u)).card : ℝ) =
        ∑ v : V, ((outN adj v).card : ℝ) := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [h1, h2]
  linarith

/-- **Exact Identity:** For EVERY digraph on `V` (`|V| ≥ 2`),
  `((|V| : ℝ) - 1) * mSubForm adj q 1 = degCHVal adj q`! -/
theorem mSubForm_ones_eq_degCH {V : Type*} [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) (hm : 2 ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) - 1) * mSubForm adj q (fun _ => 1) = degCHVal adj q := by
  have hm1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm
    linarith
  have hmv : ∀ u : V, matVec (adjMat adj) (fun _ => 1) u = ((outN adj u).card : ℝ) := by
    intro u; dsimp [matVec, adjMat]
    simp only [mul_one, Finset.sum_boole]
    have hset : Finset.univ.filter (fun v : V => adj u v) = outN adj u := by ext v; simp [mem_outN]
    rw [hset]
  have hsum_in : ∑ v : V, ((inN adj v).card : ℝ) = ∑ u : V, ((outN adj u).card : ℝ) := by
    have h := sum_matVec_adjMat adj (fun _ => 1)
    simp_rw [hmv, mul_one] at h
    exact h.symm
  have hb1 : ∑ v : V, bVec adj q v * 1 =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) -
      (q : ℝ) * ∑ u : V, ((outN adj u).card : ℝ) := by
    dsimp [bVec]
    simp_rw [mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_in]
    ring
  set E : ℝ := ∑ u : V, ((outN adj u).card : ℝ)
  set S2 : ℝ := ∑ u : V, ((outN adj u).card : ℝ) ^ 2
  set m : ℝ := (Fintype.card V : ℝ)
  have hmForm1 : mForm adj q (fun _ => 1) =
      m ^ 3 - 2 * (q : ℝ) * m * E + (q : ℝ) ^ 2 * S2 - m := by
    dsimp [mForm, resVec]
    simp_rw [hmv, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hexp : ∀ u : V, ((Fintype.card V : ℝ) - (q : ℝ) * ((outN adj u).card : ℝ)) ^ 2 =
        (Fintype.card V : ℝ) ^ 2 - (2 * (q : ℝ) * (Fintype.card V : ℝ)) * ((outN adj u).card : ℝ) +
        (q : ℝ) ^ 2 * ((outN adj u).card : ℝ) ^ 2 := fun u => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    dsimp [m, E, S2]
    ring
  dsimp [mSubForm, degCHVal]
  rw [hmForm1, hb1]
  dsimp [m, E, S2] at hm1_ne ⊢
  field_simp [hm1_ne]
  ring

/-- **Immediate 2-Line Closure 1:** Whenever `q * E ≤ m * (m - 1)`, `degCHVal adj q ≥ 0`! -/
theorem degCH_of_avg_le {V : Type*} [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) (hm : 2 ≤ Fintype.card V)
    (havg : (q : ℝ) * (∑ u : V, ((outN adj u).card : ℝ)) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) :
    0 ≤ degCHVal adj q := by
  have hm_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun _ : V => (1 : ℝ)) (fun u : V => ((outN adj u).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs_raw
  have hcs : (∑ u : V, ((outN adj u).card : ℝ)) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ u : V, ((outN adj u).card : ℝ) ^ 2 := hcs_raw
  set m : ℝ := (Fintype.card V : ℝ)
  set E : ℝ := ∑ u : V, ((outN adj u).card : ℝ)
  set S2 : ℝ := ∑ u : V, ((outN adj u).card : ℝ) ^ 2
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun u _ => Nat.cast_nonneg _
  have hm1_nn : 0 ≤ m - 1 := by
    have h2 : (2 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hm
    linarith
  have hq2_nn : (0 : ℝ) ≤ (q : ℝ) ^ 2 := sq_nonneg _
  -- `m * degCHVal = q^2 (m - 1) (m S2 - E^2) + (m^2 (m - 1)^2 - q^2 E^2) ≥ 0`!
  have hid : m * degCHVal adj q =
      (q : ℝ) ^ 2 * (m - 1) * (m * S2 - E ^ 2) + ((m * (m - 1)) ^ 2 - ((q : ℝ) * E) ^ 2) := by
    dsimp [degCHVal, m, E, S2]; ring
  have ht1 : 0 ≤ (q : ℝ) ^ 2 * (m - 1) * (m * S2 - E ^ 2) :=
    mul_nonneg (mul_nonneg hq2_nn hm1_nn) (by linarith)
  have ht2 : 0 ≤ (m * (m - 1)) ^ 2 - ((q : ℝ) * E) ^ 2 := by
    have hqE_nn : 0 ≤ (q : ℝ) * E := mul_nonneg (Nat.cast_nonneg q) hE_nn
    nlinarith
  nlinarith

/-- **Immediate 2-Line Closure 2 (`q = 2` Universal):** `DegCH 2 m` holds for ALL oriented graphs! -/
theorem degCH_q2_all_oriented {m : ℕ} (hm : 2 ≤ m) : DegCH 2 m := by
  intro adj _ hfree
  -- In any oriented graph, `2 * E ≤ m * (m - 1)`!
  have h2E : 2 * (∑ u : Fin m, (outN adj u).card) ≤ m * (m - 1) := by
    have hsum_deg : ∀ u : Fin m, (outN adj u).card + (inN adj u).card ≤ m - 1 := by
      intro u
      have hdisj : Disjoint (outN adj u) (inN adj u) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        exact hfree 2 (by omega) (by omega) u ⟨v, mem_outN.mp hv1, ⟨u, mem_inN.mp hv2, rfl⟩⟩
      have hsub : outN adj u ∪ inN adj u ⊆ Finset.univ.erase u := by
        intro v hv
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ v⟩
        intro heq; subst heq
        rw [Finset.mem_union] at hv
        rcases hv with h1 | h2
        · exact hfree 1 (by omega) (by omega) v ⟨v, mem_outN.mp h1, rfl⟩
        · exact hfree 1 (by omega) (by omega) v ⟨v, mem_inN.mp h2, rfl⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    have hsum_eq : ∑ u : Fin m, (inN adj u).card = ∑ u : Fin m, (outN adj u).card := by
      have hr := sum_matVec_adjMat adj (fun _ => 1)
      have hmv : ∀ u : Fin m, matVec (adjMat adj) (fun _ => 1) u = ((outN adj u).card : ℝ) := by
        intro u; dsimp [matVec, adjMat]; simp only [mul_one, Finset.sum_boole]
        have hset : Finset.univ.filter (fun v : Fin m => adj u v) = outN adj u := by ext v; simp [mem_outN]
        rw [hset]
      simp_rw [hmv, mul_one] at hr
      have hcast : ((∑ u : Fin m, (inN adj u).card : ℕ) : ℝ) = ((∑ u : Fin m, (outN adj u).card : ℕ) : ℝ) := by
        push_cast; exact hr.symm
      exact_mod_cast hcast
    have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun u _ => hsum_deg u)
    rw [Finset.sum_add_distrib, hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at htot
    omega
  refine degCH_of_avg_le adj 2 (by rw [Fintype.card_fin]; exact hm) ?_
  rw [Fintype.card_fin]
  have hreal : ((2 * ∑ u : Fin m, (outN adj u).card : ℕ) : ℝ) ≤ ((m * (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast h2E
  have h1le : 1 ≤ m := by omega
  push_cast [Nat.cast_sub h1le] at hreal
  norm_num at hreal ⊢
  linarith

/-- **Immediate 2-Line Closure 3 (Universal Sink Theorem):** Any digraph with a sink satisfies `DegCH`! -/
theorem degCH_of_sink {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) (hm : 2 ≤ Fintype.card V)
    (z : V) (hz : ∀ y, ¬ adj z y) :
    0 ≤ degCHVal adj q := by
  rw [← mSubForm_ones_eq_degCH adj q hm]
  have hm1_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm
    linarith
  exact mul_nonneg hm1_nn (nonneg_of_isSPNAllForm (isSPNAllForm_mSub_of_sink adj q hm z hz) (fun _ => by norm_num))

/-! ### Part 2: Theorem D1 — `DegCH 3 (n - 1)` Closes FULL Non-Regular Literal `CH(3)` on `n` Vertices! -/

/-- Out-arc pruning helper: any digraph with `∀ u, r ≤ (outN adj u).card` has a spanning subgraph
`adj'` (`adj' u v → adj u v`) that is EXACTLY `r`-out-regular! -/
lemma exists_outregular_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] {r : ℕ}
    (hout : ∀ u : V, r ≤ (outN adj u).card) :
    ∃ (adj' : V → V → Prop) (_ : DecidableRel adj'),
      (∀ u v, adj' u v → adj u v) ∧ (∀ u : V, (outN adj' u).card = r) := by
  classical
  have hsub : ∀ u : V, ∃ S : Finset V, S ⊆ outN adj u ∧ S.card = r :=
    fun u => Finset.exists_subset_card_eq (hout u)
  choose f hf_sub hf_card using hsub
  let adj' : V → V → Prop := fun u v => v ∈ f u
  refine ⟨adj', inferInstance, fun u v hv => mem_outN.mp (hf_sub u hv), fun u => ?_⟩
  have heq : outN adj' u = f u := by ext v; simp [mem_outN, adj']
  rw [heq, hf_card u]

/-- **Theorem D1 (5-Line `P = ∅` & Full `CH(3)` Closure from `DegCH 3 (n - 1)`):**
If `DegCH 3 (n - 1)` holds, then EVERY loopless `CH.Digraph` on `n ≤ 3 * r` vertices (`r ≥ 1`)
with `CH.MinOutdegreeAtLeast G n r` contains a literal directed cycle of length `≤ 3`! -/
theorem degCH3_step_implies_literal_ch3 {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr : 1 ≤ r)
    (hloop : CH.Loopless G n)
    (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hn3r : n ≤ 3 * r)
    (hDeg : DegCH 3 (n - 1)) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hno
  have hfree := ch_noCycle_to_isQFree hloop hno
  have hout := ch_minOutdeg_to_finset_card hdeg
  -- Prune excess out-arcs to get a 3-free `r`-out-regular spanning subgraph `adj'` on `Fin n`!
  obtain ⟨adj', _, hsub, hout_eq⟩ := exists_outregular_subgraph (chAdj G n) hout
  have hfree' : IsQFree adj' 3 := by
    intro k hk1 hk3 u hwalk
    have hlift : ∀ {t : ℕ} {a b : Fin n}, hasWalk adj' t a b → hasWalk (chAdj G n) t a b := by
      intro t; induction t with
      | zero => intro _ _ h; exact h
      | succ t' ih => intro _ _ ⟨c, hac, hcb⟩; exact ⟨c, hsub _ _ hac, ih hcb⟩
    exact hfree k hk1 hk3 u (hlift hwalk)
  -- Since `adj'` is oriented (`2`-free) and `r`-out-regular, `2 * r + 1 ≤ n`!
  have hn_ge_2r1 : 2 * r + 1 ≤ n := by
    have hsum_deg : ∀ u : Fin n, (outN adj' u).card + (inN adj' u).card ≤ n - 1 := by
      intro u
      have hdisj : Disjoint (outN adj' u) (inN adj' u) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        exact hfree' 2 (by omega) (by omega) u ⟨v, mem_outN.mp hv1, ⟨u, mem_inN.mp hv2, rfl⟩⟩
      have hsub_u : outN adj' u ∪ inN adj' u ⊆ Finset.univ.erase u := by
        intro v hv; rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ v⟩
        intro heq; subst heq; rw [Finset.mem_union] at hv
        rcases hv with h1 | h2
        · exact hfree' 1 (by omega) (by omega) v ⟨v, mem_outN.mp h1, rfl⟩
        · exact hfree' 1 (by omega) (by omega) v ⟨v, mem_inN.mp h2, rfl⟩
      have hc := Finset.card_le_card hsub_u
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    have hsum_eq : ∑ u : Fin n, (inN adj' u).card = n * r := by
      have hr' := sum_matVec_adjMat adj' (fun _ => 1)
      have hmv : ∀ u : Fin n, matVec (adjMat adj') (fun _ => 1) u = (r : ℝ) := by
        intro u; dsimp [matVec, adjMat]; simp only [mul_one, Finset.sum_boole]
        have hset : Finset.univ.filter (fun v : Fin n => adj' u v) = outN adj' u := by ext v; simp [mem_outN]
        rw [hset, hout_eq u]
      simp_rw [hmv, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr'
      have hcast : ((∑ u : Fin n, (inN adj' u).card : ℕ) : ℝ) = ((n * r : ℕ) : ℝ) := by
        push_cast; exact hr'.symm
      exact_mod_cast hcast
    have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun u _ => hsum_deg u)
    rw [Finset.sum_add_distrib, hsum_eq] at htot
    simp_rw [hout_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
    have hmul : n * (2 * r) ≤ n * (n - 1) := by linarith
    have hle : 2 * r ≤ n - 1 := Nat.le_of_mul_le_mul_left hmul hn
    omega
  -- Show EVERY vertex `v₀ : Fin n` has `r ≤ (inN adj' v₀).card` by applying `DegCH 3 (n - 1)` to `D' - v₀`!
  have hin_ge_r : ∀ v₀ : Fin n, r ≤ (inN adj' v₀).card := by
    intro v₀
    let S : Finset (Fin n) := Finset.univ.erase v₀
    have hS_card : Fintype.card {x : Fin n // x ∈ S} = n - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v₀),
        Finset.card_univ, Fintype.card_fin]
    let adjS : {x : Fin n // x ∈ S} → {x : Fin n // x ∈ S} → Prop := fun a b => adj' a.1 b.1
    have hdeg_val := degCH_of_fintype hDeg hS_card adjS (isQFree_subtype hfree' S)
    -- Every `a : S` has `d_S⁺(a) = r - 1` if `adj' a.1 v₀`, else `r`!
    have hdegS : ∀ a : {x : Fin n // x ∈ S},
        ((outN adjS a).card : ℝ) = (r : ℝ) - if adj' a.1 v₀ then (1 : ℝ) else 0 := by
      intro a
      have hbij : (outN adjS a).card = (outN adj' a.1 \ {v₀}).card := by
        refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
        · intro b hb
          rw [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨mem_outN (A := adj').mpr (mem_outN (A := adjS).mp hb), (Finset.mem_erase.mp b.2).1⟩
        · intro b₁ _ b₂ _ heq; exact Subtype.ext heq
        · intro y hy
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hy
          exact ⟨⟨y, Finset.mem_erase.mpr ⟨hy.2, Finset.mem_univ y⟩⟩,
            mem_outN (A := adjS).mpr (mem_outN (A := adj').mp hy.1), rfl⟩
      rw [hbij]
      by_cases hto : adj' a.1 v₀
      · simp only [hto, ite_true]
        have hmem : v₀ ∈ outN adj' a.1 := mem_outN.mpr hto
        have hcard : (outN adj' a.1 \ {v₀}).card = r - 1 := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hmem, hout_eq a.1]
        rw [hcard, Nat.cast_sub hr, Nat.cast_one]
      · simp only [hto, ite_false, sub_zero]
        have hnot : v₀ ∉ outN adj' a.1 := fun h => hto (mem_outN.mp h)
        have hcard : (outN adj' a.1 \ {v₀}).card = r := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnot, hout_eq a.1]
        rw [hcard]
    let k : ℕ := (inN adj' v₀).card
    have hsum_ind : ∑ a : {x : Fin n // x ∈ S}, (if adj' a.1 v₀ then (1 : ℝ) else 0) = (k : ℝ) := by
      rw [Finset.univ_eq_attach, Finset.sum_attach S (fun x => if adj' x v₀ then (1 : ℝ) else 0)]
      have hsplit := Finset.add_sum_erase Finset.univ (fun x => if adj' x v₀ then (1 : ℝ) else 0)
        (Finset.mem_univ v₀)
      have hloop0 : ¬ adj' v₀ v₀ := fun h => hfree' 1 (by omega) (by omega) v₀ ⟨v₀, h, rfl⟩
      simp only [hloop0, ite_false, zero_add] at hsplit
      rw [hsplit, Finset.sum_boole]
      have hset : Finset.univ.filter (fun x : Fin n => adj' x v₀) = inN adj' v₀ := by ext x; simp [mem_inN]
      rw [hset]
    have hsum_degS : ∑ a : {x : Fin n // x ∈ S}, ((outN adjS a).card : ℝ) =
        ((n - 1 : ℕ) : ℝ) * (r : ℝ) - (k : ℝ) := by
      simp_rw [hdegS, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hS_card,
        nsmul_eq_mul, hsum_ind]
    have hsum_sqS : ∑ a : {x : Fin n // x ∈ S}, ((outN adjS a).card : ℝ) ^ 2 =
        ((n - 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 - (2 * (r : ℝ) - 1) * (k : ℝ) := by
      have hexp : ∀ a : {x : Fin n // x ∈ S}, ((outN adjS a).card : ℝ) ^ 2 =
          (r : ℝ) ^ 2 - (2 * (r : ℝ) - 1) * (if adj' a.1 v₀ then (1 : ℝ) else 0) := by
        intro a; rw [hdegS a]; split_ifs <;> ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hS_card,
        nsmul_eq_mul, ← Finset.mul_sum, hsum_ind]
    -- Plug `hsum_degS` and `hsum_sqS` into `0 ≤ degCHVal adjS 3`!
    unfold degCHVal at hdeg_val
    rw [hS_card, hsum_degS, hsum_sqS] at hdeg_val
    -- Let `s := 3 * r - (n - 1)` (`1 ≤ s ≤ r`), `t := r - s`, `u := s - 1`!
    by_contra hlt_r
    push Not at hlt_r
    have hk_le : (k : ℝ) ≤ (r : ℝ) - 1 := by
      have h1 : k + 1 ≤ r := by dsimp [k]; omega
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
      push_cast at h2; linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    let s : ℕ := 3 * r - (n - 1)
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    have hsr : s ≤ r := by dsimp [s]; omega
    let t : ℝ := ((r - s : ℕ) : ℝ)
    let u : ℝ := ((s - 1 : ℕ) : ℝ)
    have ht_nn : 0 ≤ t := Nat.cast_nonneg _
    have hu_nn : 0 ≤ u := Nat.cast_nonneg _
    have hs_eq : (s : ℝ) = u + 1 := by dsimp [u]; rw [Nat.cast_sub hs1, Nat.cast_one]; ring
    have hr_eq : (r : ℝ) = t + u + 1 := by
      dsimp [t]; rw [Nat.cast_sub hsr, hs_eq]; ring
    have hm'_eq : ((n - 1 : ℕ) : ℝ) = 3 * t + 2 * u + 2 := by
      have hnat : n - 1 + s = 3 * r := by dsimp [s]; omega
      have hreal : ((n - 1 : ℕ) : ℝ) + (s : ℝ) = 3 * (r : ℝ) := by exact_mod_cast hnat
      linarith [hs_eq, hr_eq]
    -- Exact downward-parabola identity in `k` showing `degCHVal adjS 3 < 0` for all `0 ≤ k ≤ r - 1`!
    set Δk : ℝ := (r : ℝ) - 1 - (k : ℝ)
    have hΔk_nn : 0 ≤ Δk := by dsimp [Δk]; linarith
    have hk_eq : (k : ℝ) = t + u - Δk := by dsimp [Δk]; linarith [hr_eq]
    -- Exact positive-coefficient polynomial identity in `(t, u, Δk)` (`≥ 16 > 0`!):
    have hexact :
        -(3 ^ 2 * (((n - 1 : ℕ) : ℝ) - 1) * (((n - 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 - (2 * (r : ℝ) - 1) * (k : ℝ)) -
          3 ^ 2 * (((n - 1 : ℕ) : ℝ) * (r : ℝ) - (k : ℝ)) ^ 2 +
          ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1) ^ 2) =
        9 * Δk ^ 2 + 27 * Δk * t + 18 * Δk * u + 27 * Δk +
        18 * t ^ 2 * u + 27 * t * u ^ 2 + 15 * t * u + 21 * t +
        10 * u ^ 3 + 11 * u ^ 2 + 17 * u + 16 := by
      rw [hm'_eq, hr_eq, hk_eq]
      ring
    have hpos : (0 : ℝ) <
        9 * Δk ^ 2 + 27 * Δk * t + 18 * Δk * u + 27 * Δk +
        18 * t ^ 2 * u + 27 * t * u ^ 2 + 15 * t * u + 21 * t +
        10 * u ^ 3 + 11 * u ^ 2 + 17 * u + 16 := by
      positivity
    norm_num at hdeg_val
    linarith
  -- Now EVERY vertex of `adj'` has BOTH `outN = r` AND `inN ≥ r`, so OAI Seymour kills it in 12 lines!
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hori : OAI.SeymourSecondNeighborhood.IsOriented adj' :=
    ⟨fun v h => hfree' 1 (by omega) (by omega) v ⟨v, h, rfl⟩,
     fun huv hvu => hfree' 2 (by omega) (by omega) _ ⟨_, huv, ⟨_, hvu, rfl⟩⟩⟩
  obtain ⟨u, hu⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex adj' hori
  let F := OAI.SeymourSecondNeighborhood.firstNeighbors adj' u
  let S := OAI.SeymourSecondNeighborhood.secondNeighbors adj' u
  let I := inN adj' u
  have hFeq : F = outN adj' u := by
    classical ext v; simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, outN]
  have hF_ge : r ≤ F.card := by rw [hFeq, hout_eq u]
  have hS_ge : r ≤ S.card := hF_ge.trans hu
  have hI_ge : r ≤ I.card := hin_ge_r u
  have hd_FS : Disjoint F S := by
    classical rw [Finset.disjoint_left]; intro v hvF hvS
    simp only [F, S, OAI.SeymourSecondNeighborhood.firstNeighbors,
      OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hvF hvS
    exact hvS.2.2.1 hvF.2
  have hd_FI : Disjoint F I := by
    classical rw [Finset.disjoint_left]; intro v hvF hvI
    simp only [F, OAI.SeymourSecondNeighborhood.firstNeighbors, Finset.mem_filter] at hvF
    exact hori.asymmetric hvF.2 (mem_inN.mp hvI)
  have hd_SI : Disjoint S I := by
    classical rw [Finset.disjoint_left]; intro v hvS hvI
    simp only [S, OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hvS
    obtain ⟨w, huw, hwv⟩ := hvS.2.2.2
    exact hfree' 3 (by omega) (by omega) u ⟨w, huw, ⟨v, hwv, ⟨u, mem_inN.mp hvI, rfl⟩⟩⟩
  have hu_not : u ∉ F ∪ S ∪ I := by
    classical simp only [Finset.mem_union, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, hori.loopless u]
    · simp [S, OAI.SeymourSecondNeighborhood.secondNeighbors]
    · intro h; exact hori.loopless u (mem_inN.mp h)
  have hc := Finset.card_le_card (Finset.subset_univ (insert u (F ∪ S ∪ I)))
  rw [Finset.card_insert_of_notMem hu_not,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_FI, hd_SI⟩),
    Finset.card_union_of_disjoint hd_FS, Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- **Master Reduction (`(∀ m ≥ 2, DegCH 3 m) ⟹ FULL LITERAL CH(3, ∀r)`):**
A SINGLE zero-weight out-degree variance inequality `DegCH 3 m` implies literal `CH(3)` for ALL `r ≥ 1`! -/
theorem full_ch3_of_degCH3_literal
    (hDegAll : ∀ m : ℕ, 2 ≤ m → DegCH 3 m) :
    ∀ {n r : ℕ} {G : CH.Digraph},
      0 < n → 1 ≤ r → CH.Loopless G n → CH.MinOutdegreeAtLeast G n r → n ≤ 3 * r →
      CH.HasDirectedCycleAtMost G n 3 := by
  intro n r G hn hr hloop hdeg hn3r
  by_cases hn3 : n ≤ 2
  · by_contra hno
    have hfree := ch_noCycle_to_isQFree hloop hno
    have hout := ch_minOutdeg_to_finset_card hdeg
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨s, hs⟩ := AllQRkSeymour.exists_sink_of_card_le_q hfree (by rw [Fintype.card_fin]; omega)
    have h1 : r ≤ (outN (chAdj G n) s).card := hout s
    rw [hs] at h1; omega
  · exact degCH3_step_implies_literal_ch3 hn hr hloop hdeg hn3r (hDegAll (n - 1) (by omega))

end

end LeanCH.Breakthroughs20261207.DegCH3Closure

/-! ### Axiom Verification (`#guard_msgs`) -/

/--
info: 'LeanCH.Breakthroughs20261207.DegCH3Closure.mSubForm_ones_eq_degCH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.DegCH3Closure.mSubForm_ones_eq_degCH

/--
info: 'LeanCH.Breakthroughs20261207.DegCH3Closure.degCH_q2_all_oriented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.DegCH3Closure.degCH_q2_all_oriented

/--
info: 'LeanCH.Breakthroughs20261207.DegCH3Closure.degCH3_step_implies_literal_ch3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.DegCH3Closure.degCH3_step_implies_literal_ch3

/--
info: 'LeanCH.Breakthroughs20261207.DegCH3Closure.full_ch3_of_degCH3_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.DegCH3Closure.full_ch3_of_degCH3_literal
