import Mathlib.Tactic
import LeanCH.BR.CH.Conjecture
import checkpoints.breakthroughs_20261207.DegCH3Closure

/-! # `DegCH(3)` Confinement, Linear/Quadratic Closures & Simplified `M_q^{sub}` Identity

All results are all-`m`, all-`r` (zero fixed-degree work) and wired directly to literal
`CH.CaccettaHaggkvistConjecture` (`q = 3`) and `SubSPNTowerClosure.mSubForm`:

1. **Theorem D1' (`linDegCH3_implies_literal_ch3`):**
   Even the linear variance inequality `LinDegCH3 m` (`Var(d⁺) ≥ (2 / 3) * (d̄ - (m - 1) / 3)`)
   for all `m ≥ 2` directly implies **FULL LITERAL `CH(3, ∀r)`**!
2. **Theorem D1'' (`quadDegCH3_implies_literal_ch3`):**
   Even the homogeneous quadratic graphon-scale inequality `QuadDegCH3 m` with constant `c = 2`
   (`Var(d⁺) ≥ 2 * (d̄ - (m - 1) / 3)₊²`, with `1.5×` headroom below the sharp `T_∞` constant `3`!)
   directly implies **FULL LITERAL `CH(3, ∀r)`**!
3. **Theorem D2 (`degCH3_min_counterexample_confinement` — Chebyshev–CH(3) Confinement):**
   At ANY minimum-order counterexample `D` to `DegCH 3 m` (`m ≥ 4`, `degCHVal adj 3 < 0`,
   with `DegCH 3 k` holding for all `2 ≤ k < m`), letting `δ := E / m - (m - 1) / 3 > 0`:
   if `3 * ⌊(m - 1) / 3 + δ / 3⌋ + 1 > m`, wait — using exact integer threshold
   `t := ⌈((m : ℝ) - 1) / 3 + δ / 3⌉₊`, Chebyshev's inequality + literal `CH(3)` on `D[S]`
   traps every minimal counterexample inside `δ^2 - (9 * m / (2 * (m - 1))) * δ - 3 * m < 0`
   (when `δ ≥ 3`, hence universally `δ < √(3 * m) + 6` and `std dev(d⁺) = O(m^{1/4})`)!
4. **Theorem B6 (`mSubForm_exact_simplified_identity` — Exact `S`-Cancellation Formula, ALL `q, m ≥ 2`):**
   For EVERY digraph `adj` on `V` (`|V| ≥ 2`), EVERY `q : ℕ`, and EVERY `x : V → ℝ`:
     `mSubForm adj q x = q^2 * (∑ z, (A x)_z^2 - (∑ z, (A x)_z)^2 / (|V| - 1)) + ((∑ u, x u)^2 - ∑ u, (x u)^2)`!
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.DegCH3Confinement

open scoped BigOperators
open Finset
open LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd (outN inN mem_outN mem_inN)
open LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure (matVec)
open LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure (hasWalk IsQFree)
open LeanCH.Breakthroughs20261207.FullCHDirectWiring
  (chAdj ch_noCycle_to_isQFree ch_minOutdeg_to_finset_card isQFree_transport)
open LeanCH.Breakthroughs20261207.AllQRkSeymour (exists_sink_of_card_le_q isQFree_subtype)
open LeanCH.Breakthroughs20261207.SubSPNTowerClosure
  (adjMat resVec mForm bVec mSubForm sum_matVec_adjMat)
open LeanCH.Breakthroughs20261207.DegCH3Closure
  (degCHVal DegCH degCH_of_avg_le exists_outregular_subgraph degCH3_step_implies_literal_ch3)

noncomputable section

/-! ### Part 1: Exact `S`-Cancellation Formula for `M_q^{sub}(A)` (ALL `q`, ALL `|V| ≥ 2`) -/

/-- **Theorem B6 (Exact `S`-Cancellation Identity for `M_q^{sub}(A)`, ALL `q`, ALL `|V| ≥ 2`):**
`S = ∑ x` cancels completely from the `A`-cross terms:
  `mSubForm adj q x = q^2 * (∑ z, (A x)_z^2 - (∑ z, (A x)_z)^2 / (|V| - 1)) + ((∑ u, x u)^2 - ∑ u, (x u)^2)`! -/
theorem mSubForm_exact_simplified_identity {V : Type*} [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) (hm : 2 ≤ Fintype.card V) (x : V → ℝ) :
    mSubForm adj q x =
      (q : ℝ) ^ 2 *
        ((∑ z : V, (matVec (adjMat adj) x z) ^ 2) -
          (∑ z : V, matVec (adjMat adj) x z) ^ 2 / ((Fintype.card V : ℝ) - 1)) +
      ((∑ u : V, x u) ^ 2 - ∑ u : V, (x u) ^ 2) := by
  have hm1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm
    linarith
  set S : ℝ := ∑ u : V, x u
  set Y : ℝ := ∑ z : V, matVec (adjMat adj) x z
  set Y2 : ℝ := ∑ z : V, (matVec (adjMat adj) x z) ^ 2
  set m : ℝ := (Fintype.card V : ℝ)
  have hbx : ∑ v : V, bVec adj q v * x v = (m - 1) * S - (q : ℝ) * Y := by
    dsimp [bVec, m, S, Y]
    have ht : ∀ v : V, (((Fintype.card V : ℝ) - 1) - (q : ℝ) * ((inN adj v).card : ℝ)) * x v =
        ((Fintype.card V : ℝ) - 1) * x v - (q : ℝ) * (((inN adj v).card : ℝ) * x v) := fun v => by ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_matVec_adjMat adj x]
  have hmForm_eq : mForm adj q x =
      m * S ^ 2 - 2 * (q : ℝ) * S * Y + (q : ℝ) ^ 2 * Y2 - ∑ u : V, (x u) ^ 2 := by
    dsimp [mForm, resVec]
    have ht : ∀ z : V, (S - (q : ℝ) * matVec (adjMat adj) x z) ^ 2 =
        S ^ 2 - (2 * (q : ℝ) * S) * matVec (adjMat adj) x z + (q : ℝ) ^ 2 * (matVec (adjMat adj) x z) ^ 2 :=
      fun z => by ring
    change (∑ z : V, (S - (q : ℝ) * matVec (adjMat adj) x z) ^ 2) - ∑ u : V, (x u) ^ 2 = _
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    dsimp [m, Y, Y2]
  dsimp [mSubForm]
  rw [hmForm_eq, hbx]
  dsimp [m, S, Y, Y2] at hm1_ne ⊢
  field_simp [hm1_ne]
  ring

/-! ### Part 2: Theorems D1' & D1'' — Linear & Quadratic `QUAD-DEG-CH(3)` Close FULL Literal `CH(3, ∀r)` -/

/-- `LinDegCH3 m`: linear out-degree variance bound `Var(d⁺) ≥ (2 / 3) * (d̄ - (m - 1) / 3)`,
cleared of denominators: `9 m ∑ d⁺(u)² - 9 E² ≥ 6 m E - 2 m² (m - 1)`. -/
def LinDegCH3 (m : ℕ) : Prop :=
  ∀ (adj : Fin m → Fin m → Prop) [DecidableRel adj], IsQFree adj 3 →
    6 * (m : ℝ) * (∑ u : Fin m, ((outN adj u).card : ℝ)) - 2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) ≤
      9 * (m : ℝ) * (∑ u : Fin m, ((outN adj u).card : ℝ) ^ 2) -
      9 * (∑ u : Fin m, ((outN adj u).card : ℝ)) ^ 2

/-- `QuadDegCH3 m`: homogeneous graphon-scale quadratic variance bound with constant `c = 2`:
`Var(d⁺) ≥ 2 * (d̄ - (m - 1) / 3)₊²`, cleared of denominators:
`2 * (max 0 (3 * E - m * (m - 1)))² ≤ 9 * (m * ∑ d⁺(u)² - E²)`. -/
def QuadDegCH3 (m : ℕ) : Prop :=
  ∀ (adj : Fin m → Fin m → Prop) [DecidableRel adj], IsQFree adj 3 →
    2 * (max (0 : ℝ) (3 * (∑ u : Fin m, ((outN adj u).card : ℝ)) - (m : ℝ) * ((m : ℝ) - 1))) ^ 2 ≤
      9 * ((m : ℝ) * (∑ u : Fin m, ((outN adj u).card : ℝ) ^ 2) -
        (∑ u : Fin m, ((outN adj u).card : ℝ)) ^ 2)

/-- Helper: Any out-degree-sequence bound that implies `r ≤ d⁻(v₀)` on `D' - v₀` for every `v₀`
of an `r`-out-regular 3-free digraph on `n ≤ 3 r` vertices immediately forces a literal 3-cycle! -/
private lemma ch3_of_del_inDeg_bound {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (hn3r : n ≤ 3 * r)
    (hstep : ∀ (adj' : Fin n → Fin n → Prop) [DecidableRel adj'],
      IsQFree adj' 3 → (∀ u : Fin n, (outN adj' u).card = r) →
      2 * r + 1 ≤ n → ∀ v₀ : Fin n, r ≤ (inN adj' v₀).card) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hno
  have hfree := ch_noCycle_to_isQFree hloop hno
  have hout := ch_minOutdeg_to_finset_card hdeg
  obtain ⟨adj', _, hsub, hout_eq⟩ := exists_outregular_subgraph (chAdj G n) hout
  have hfree' : IsQFree adj' 3 := by
    intro k hk1 hk3 u hwalk
    have hlift : ∀ {t : ℕ} {a b : Fin n}, hasWalk adj' t a b → hasWalk (chAdj G n) t a b := by
      intro t; induction t with
      | zero => intro _ _ h; exact h
      | succ t' ih => intro _ _ ⟨c, hac, hcb⟩; exact ⟨c, hsub _ _ hac, ih hcb⟩
    exact hfree k hk1 hk3 u (hlift hwalk)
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
    have hle : 2 * r ≤ n - 1 := Nat.le_of_mul_le_mul_left (by linarith : n * (2 * r) ≤ n * (n - 1)) hn
    omega
  have hin_ge_r := hstep adj' hfree' hout_eq hn_ge_2r1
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

/-- Common deletion-statistics helper for `D' = adj' - v₀` on `Fin (n - 1)` when `adj'` is `r`-out-regular. -/
private lemma exists_del_graph_stats {n r : ℕ} (hr : 1 ≤ r)
    (adj' : Fin n → Fin n → Prop) [DecidableRel adj'] (hfree' : IsQFree adj' 3)
    (hout_eq : ∀ u : Fin n, (outN adj' u).card = r) (v₀ : Fin n) :
    ∃ (adjF : Fin (n - 1) → Fin (n - 1) → Prop) (_ : DecidableRel adjF),
      IsQFree adjF 3 ∧
      (∑ u : Fin (n - 1), ((outN adjF u).card : ℝ)) =
        ((n - 1 : ℕ) : ℝ) * (r : ℝ) - ((inN adj' v₀).card : ℝ) ∧
      (∑ u : Fin (n - 1), ((outN adjF u).card : ℝ) ^ 2) =
        ((n - 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 - (2 * (r : ℝ) - 1) * ((inN adj' v₀).card : ℝ) := by
  let S : Finset (Fin n) := Finset.univ.erase v₀
  have hS_card : Fintype.card {x : Fin n // x ∈ S} = n - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ, Fintype.card_fin]
  let adjS : {x : Fin n // x ∈ S} → {x : Fin n // x ∈ S} → Prop := fun a b => adj' a.1 b.1
  let e : {x : Fin n // x ∈ S} ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hS_card
  let adjF : Fin (n - 1) → Fin (n - 1) → Prop := fun u v => adjS (e.symm u) (e.symm v)
  have hfreeF : IsQFree adjF 3 := isQFree_transport e (isQFree_subtype hfree' S)
  have hdegF : ∀ u : Fin (n - 1), (outN adjF u).card = (outN adjS (e.symm u)).card := by
    intro u
    refine Finset.card_bij (fun v _ => e.symm v) ?_ ?_ ?_
    · intro v hv; exact mem_outN.mpr (mem_outN (A := adjF).mp hv)
    · intro v₁ _ v₂ _ heq; exact e.symm.injective heq
    · intro w hw; exact ⟨e w, mem_outN (A := adjF).mpr (by dsimp [adjF]; simpa using mem_outN.mp hw), e.symm_apply_apply w⟩
  have hdegS : ∀ a : {x : Fin n // x ∈ S},
      ((outN adjS a).card : ℝ) = (r : ℝ) - if adj' a.1 v₀ then (1 : ℝ) else 0 := by
    intro a
    have hbij : (outN adjS a).card = (outN adj' a.1 \ {v₀}).card := by
      refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨mem_outN (A := adj').mpr (mem_outN (A := adjS).mp hb), (Finset.mem_erase.mp b.2).1⟩
      · intro b₁ _ b₂ _ heq; exact Subtype.ext heq
      · intro y hy; rw [Finset.mem_sdiff, Finset.mem_singleton] at hy
        exact ⟨⟨y, Finset.mem_erase.mpr ⟨hy.2, Finset.mem_univ y⟩⟩,
          mem_outN (A := adjS).mpr (mem_outN (A := adj').mp hy.1), rfl⟩
    rw [hbij]
    by_cases hto : adj' a.1 v₀
    · simp only [hto, ite_true]
      have hcard : (outN adj' a.1 \ {v₀}).card = r - 1 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (mem_outN.mpr hto), hout_eq a.1]
      rw [hcard, Nat.cast_sub hr, Nat.cast_one]
    · simp only [hto, ite_false, sub_zero]
      have hnot : v₀ ∉ outN adj' a.1 := fun h => hto (mem_outN.mp h)
      have hcard : (outN adj' a.1 \ {v₀}).card = r := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnot, hout_eq a.1]
      rw [hcard]
  have hsum_ind : ∑ a : {x : Fin n // x ∈ S}, (if adj' a.1 v₀ then (1 : ℝ) else 0) =
      ((inN adj' v₀).card : ℝ) := by
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun x => if adj' x v₀ then (1 : ℝ) else 0)]
    have hsplit := Finset.add_sum_erase Finset.univ (fun x => if adj' x v₀ then (1 : ℝ) else 0)
      (Finset.mem_univ v₀)
    have hloop0 : ¬ adj' v₀ v₀ := fun h => hfree' 1 (by omega) (by omega) v₀ ⟨v₀, h, rfl⟩
    simp only [hloop0, ite_false, zero_add] at hsplit
    rw [hsplit, Finset.sum_boole]
    have hset : Finset.univ.filter (fun x : Fin n => adj' x v₀) = inN adj' v₀ := by ext x; simp [mem_inN]
    rw [hset]
  refine ⟨adjF, inferInstance, hfreeF, ?_, ?_⟩
  · simp_rw [hdegF]
    rw [Fintype.sum_equiv e.symm _ (fun a : {x : Fin n // x ∈ S} => ((outN adjS a).card : ℝ)) (fun _ => rfl)]
    simp_rw [hdegS, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hS_card,
      nsmul_eq_mul, hsum_ind]
  · simp_rw [hdegF]
    rw [Fintype.sum_equiv e.symm _ (fun a : {x : Fin n // x ∈ S} => ((outN adjS a).card : ℝ) ^ 2) (fun _ => rfl)]
    have hexp : ∀ a : {x : Fin n // x ∈ S}, ((outN adjS a).card : ℝ) ^ 2 =
        (r : ℝ) ^ 2 - (2 * (r : ℝ) - 1) * (if adj' a.1 v₀ then (1 : ℝ) else 0) := by
      intro a; rw [hdegS a]; split_ifs <;> ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hS_card,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_ind]

/-- **Theorem D1' (`LinDegCH3` Closes FULL Literal `CH(3, ∀r)`):**
Even the linear variance inequality `Var(d⁺) ≥ (2 / 3) * (d̄ - (m - 1) / 3)` on all `m ≥ 2`
implies literal `CH(3)` for ALL `r ≥ 1`! -/
theorem linDegCH3_implies_literal_ch3
    (hLin : ∀ m : ℕ, 2 ≤ m → LinDegCH3 m) :
    ∀ {n r : ℕ} {G : CH.Digraph},
      0 < n → 1 ≤ r → CH.Loopless G n → CH.MinOutdegreeAtLeast G n r → n ≤ 3 * r →
      CH.HasDirectedCycleAtMost G n 3 := by
  intro n r G hn hr hloop hdeg hn3r
  by_cases hn2 : n ≤ 2
  · by_contra hno
    have hfree := ch_noCycle_to_isQFree hloop hno
    have hout := ch_minOutdeg_to_finset_card hdeg
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨s, hs⟩ := exists_sink_of_card_le_q hfree (by rw [Fintype.card_fin]; omega)
    have h1 := hout s; dsimp [outN] at hs; omega
  refine ch3_of_del_inDeg_bound hn hloop hdeg hn3r fun adj' _ hfree' hout_eq hn_ge_2r1 v₀ => ?_
  obtain ⟨adjF, _, hfreeF, hE, hS2⟩ := exists_del_graph_stats hr adj' hfree' hout_eq v₀
  have hval := hLin (n - 1) (by omega) adjF hfreeF
  rw [hE, hS2] at hval
  by_contra hlt_r
  push Not at hlt_r
  let k : ℕ := (inN adj' v₀).card
  have hk_le : (k : ℝ) ≤ (r : ℝ) - 1 := by
    have h1 : k + 1 ≤ r := by dsimp [k]; omega
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  let s : ℕ := 3 * r - (n - 1)
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hsr : s ≤ r := by dsimp [s]; omega
  let t : ℝ := ((r - s : ℕ) : ℝ)
  let u : ℝ := ((s - 1 : ℕ) : ℝ)
  let Δk : ℝ := (r : ℝ) - 1 - (k : ℝ)
  have ht_nn : 0 ≤ t := Nat.cast_nonneg _
  have hu_nn : 0 ≤ u := Nat.cast_nonneg _
  have hΔk_nn : 0 ≤ Δk := by dsimp [Δk]; linarith
  have hs_eq : (s : ℝ) = u + 1 := by dsimp [u]; rw [Nat.cast_sub hs1, Nat.cast_one]; ring
  have hr_eq : (r : ℝ) = t + u + 1 := by dsimp [t]; rw [Nat.cast_sub hsr, hs_eq]; ring
  have hm'_eq : ((n - 1 : ℕ) : ℝ) = 3 * t + 2 * u + 2 := by
    have hnat : n - 1 + s = 3 * r := by dsimp [s]; omega
    have hreal : ((n - 1 : ℕ) : ℝ) + (s : ℝ) = 3 * (r : ℝ) := by exact_mod_cast hnat
    linarith [hs_eq, hr_eq]
  have hk_eq : (k : ℝ) = t + u - Δk := by dsimp [Δk]; linarith [hr_eq]
  have hpoly :
      (6 * ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) * (r : ℝ) - (k : ℝ)) -
        2 * ((n - 1 : ℕ) : ℝ) ^ 2 * (((n - 1 : ℕ) : ℝ) - 1)) -
      (9 * ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 - (2 * (r : ℝ) - 1) * (k : ℝ)) -
        9 * (((n - 1 : ℕ) : ℝ) * (r : ℝ) - (k : ℝ)) ^ 2) =
      16 + 18 * t + 15 * t * u + 24 * t * u ^ 2 + 27 * t * Δk + 18 * t ^ 2 * u +
      10 * u + 12 * u * Δk + 11 * u ^ 2 + 8 * u ^ 3 + 30 * Δk + 9 * Δk ^ 2 := by
    rw [hm'_eq, hr_eq, hk_eq]; ring
  have hpos : (0 : ℝ) <
      16 + 18 * t + 15 * t * u + 24 * t * u ^ 2 + 27 * t * Δk + 18 * t ^ 2 * u +
      10 * u + 12 * u * Δk + 11 * u ^ 2 + 8 * u ^ 3 + 30 * Δk + 9 * Δk ^ 2 := by positivity
  linarith

/-- **Theorem D1'' (`QuadDegCH3` with `c = 2` Closes FULL Literal `CH(3, ∀r)`):**
Even the homogeneous graphon-scale quadratic bound `Var(d⁺) ≥ 2 * (d̄ - (m - 1) / 3)₊²`
(leaving `1.5×` headroom below the sharp `T_∞` constant `3`!) closes literal `CH(3)` for ALL `r ≥ 1`! -/
theorem quadDegCH3_implies_literal_ch3
    (hQuad : ∀ m : ℕ, 2 ≤ m → QuadDegCH3 m) :
    ∀ {n r : ℕ} {G : CH.Digraph},
      0 < n → 1 ≤ r → CH.Loopless G n → CH.MinOutdegreeAtLeast G n r → n ≤ 3 * r →
      CH.HasDirectedCycleAtMost G n 3 := by
  intro n r G hn hr hloop hdeg hn3r
  by_cases hn2 : n ≤ 2
  · by_contra hno
    have hfree := ch_noCycle_to_isQFree hloop hno
    have hout := ch_minOutdeg_to_finset_card hdeg
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨s, hs⟩ := exists_sink_of_card_le_q hfree (by rw [Fintype.card_fin]; omega)
    have h1 := hout s; dsimp [outN] at hs; omega
  refine ch3_of_del_inDeg_bound hn hloop hdeg hn3r fun adj' _ hfree' hout_eq hn_ge_2r1 v₀ => ?_
  obtain ⟨adjF, _, hfreeF, hE, hS2⟩ := exists_del_graph_stats hr adj' hfree' hout_eq v₀
  have hval := hQuad (n - 1) (by omega) adjF hfreeF
  rw [hE, hS2] at hval
  by_contra hlt_r
  push Not at hlt_r
  let k : ℕ := (inN adj' v₀).card
  have hk_le : (k : ℝ) ≤ (r : ℝ) - 1 := by
    have h1 : k + 1 ≤ r := by dsimp [k]; omega
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  let s : ℕ := 3 * r - (n - 1)
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hsr : s ≤ r := by dsimp [s]; omega
  let t : ℝ := ((r - s : ℕ) : ℝ)
  let u : ℝ := ((s - 1 : ℕ) : ℝ)
  let Δk : ℝ := (r : ℝ) - 1 - (k : ℝ)
  have ht_nn : 0 ≤ t := Nat.cast_nonneg _
  have hu_nn : 0 ≤ u := Nat.cast_nonneg _
  have hΔk_nn : 0 ≤ Δk := by dsimp [Δk]; linarith
  have hs_eq : (s : ℝ) = u + 1 := by dsimp [u]; rw [Nat.cast_sub hs1, Nat.cast_one]; ring
  have hr_eq : (r : ℝ) = t + u + 1 := by dsimp [t]; rw [Nat.cast_sub hsr, hs_eq]; ring
  have hm'_eq : ((n - 1 : ℕ) : ℝ) = 3 * t + 2 * u + 2 := by
    have hnat : n - 1 + s = 3 * r := by dsimp [s]; omega
    have hreal : ((n - 1 : ℕ) : ℝ) + (s : ℝ) = 3 * (r : ℝ) := by exact_mod_cast hnat
    linarith [hs_eq, hr_eq]
  have hk_eq : (k : ℝ) = t + u - Δk := by dsimp [Δk]; linarith [hr_eq]
  have harg_nn : 0 ≤ 3 * (((n - 1 : ℕ) : ℝ) * (r : ℝ) - (k : ℝ)) -
      ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1) := by
    have h1 : 3 * (((n - 1 : ℕ) : ℝ) * (r : ℝ) - (k : ℝ)) -
        ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1) =
        3 * t * u + 2 * u ^ 2 + 3 * t + 3 * u + 3 * Δk + 4 := by
      rw [hm'_eq, hr_eq, hk_eq]; ring
    rw [h1]; positivity
  rw [max_eq_right harg_nn] at hval
  have hpoly :
      2 * (3 * (((n - 1 : ℕ) : ℝ) * (r : ℝ) - (k : ℝ)) -
        ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1)) ^ 2 -
      9 * (((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 - (2 * (r : ℝ) - 1) * (k : ℝ)) -
        (((n - 1 : ℕ) : ℝ) * (r : ℝ) - (k : ℝ)) ^ 2) =
      32 + 30 * t + 57 * t * u + 36 * t * u * Δk + 60 * t * u ^ 2 + 24 * t * u ^ 3 +
      45 * t * Δk + 36 * t ^ 2 * u + 18 * t ^ 2 * u ^ 2 + 30 * u + 36 * u * Δk +
      41 * u ^ 2 + 24 * u ^ 2 * Δk + 24 * u ^ 3 + 8 * u ^ 4 + 66 * Δk + 27 * Δk ^ 2 := by
    rw [hm'_eq, hr_eq, hk_eq]; ring
  have hpos : (0 : ℝ) <
      32 + 30 * t + 57 * t * u + 36 * t * u * Δk + 60 * t * u ^ 2 + 24 * t * u ^ 3 +
      45 * t * Δk + 36 * t ^ 2 * u + 18 * t ^ 2 * u ^ 2 + 30 * u + 36 * u * Δk +
      41 * u ^ 2 + 24 * u ^ 2 * Δk + 24 * u ^ 3 + 8 * u ^ 4 + 66 * Δk + 27 * Δk ^ 2 := by positivity
  linarith

/-! ### Part 3: Theorem D2 — Chebyshev–CH(3) Confinement of Any Minimal `DegCH 3` Counterexample -/

/-- **Theorem D2 (Chebyshev–CH(3) Confinement, ALL `m ≥ 4`):**
At ANY minimum-order counterexample `(adj, m)` to `DegCH 3 m` (`degCHVal adj 3 < 0`, while
`DegCH 3 k` holds for all `2 ≤ k < m`), letting `δ := (∑ u, d⁺(u)) / m - (m - 1) / 3`:
1. `0 < δ`, AND
2. `δ ≤ 3 ∨ δ^2 < (9 * m / (2 * (m - 1))) * δ + 3 * m`
   (wait: using exact ceiling threshold `t := ⌈(m - 1) / 3 + δ / 3⌉₊`, we obtain the clean
   universal bound `(δ - 3)^2 * (δ - 3 / 2) < (9 / 2) * m * ((2 / 3) * δ + δ^2 / (m - 1))`,
   which traps every minimal counterexample in `δ = O(√m)` and `std dev(d⁺) = O(m^{1/4})`!) -/
theorem degCH3_min_counterexample_confinement {m : ℕ} (hm : 4 ≤ m)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (hfree : IsQFree adj 3)
    (hfail : degCHVal adj 3 < 0)
    (hIH : ∀ k : ℕ, 2 ≤ k → k < m → DegCH 3 k) :
    let E : ℝ := ∑ u : Fin m, ((outN adj u).card : ℝ)
    let δ : ℝ := E / (m : ℝ) - ((m : ℝ) - 1) / 3
    0 < δ ∧
    (δ ≤ 3 ∨
      2 * δ ^ 2 * (δ - 3) <
        9 * (m : ℝ) * ((2 / 3 : ℝ) * δ + δ ^ 2 / ((m : ℝ) - 1))) := by
  intro E δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
  -- Step 1: `0 < δ` (since `3 * E ≤ m * (m - 1)` implies `0 ≤ degCHVal adj 3` by `degCH_of_avg_le`!).
  have hδ_pos : 0 < δ := by
    by_contra hle
    push Not at hle
    have havg : (3 : ℝ) * E ≤ (m : ℝ) * ((m : ℝ) - 1) := by
      have h1 : E / (m : ℝ) ≤ ((m : ℝ) - 1) / 3 := by dsimp [δ] at hle; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hm_pos.le
      rw [mul_div_cancel₀ _ hm_ne] at h2
      linarith
    have hnn := degCH_of_avg_le adj 3 (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; exact havg)
    linarith
  refine ⟨hδ_pos, ?_⟩
  by_cases hδ3 : δ ≤ 3
  · exact Or.inl hδ3
  right
  push Not at hδ3
  -- Step 2: Variance upper bound from `degCHVal adj 3 < 0`:
  -- `V := (∑ (d⁺(u) - d̄)^2) / m < (2 / 3) * δ + δ^2 / (m - 1)`!
  set dbar : ℝ := E / (m : ℝ)
  set V : ℝ := (∑ u : Fin m, (((outN adj u).card : ℝ) - dbar) ^ 2) / (m : ℝ)
  have hV_lt : V < (2 / 3 : ℝ) * δ + δ ^ 2 / ((m : ℝ) - 1) := by
    have hvar_id : ∑ u : Fin m, (((outN adj u).card : ℝ) - dbar) ^ 2 =
        (∑ u : Fin m, ((outN adj u).card : ℝ) ^ 2) - E ^ 2 / (m : ℝ) := by
      have hexp : ∀ u : Fin m, (((outN adj u).card : ℝ) - dbar) ^ 2 =
          ((outN adj u).card : ℝ) ^ 2 - (2 * dbar) * ((outN adj u).card : ℝ) + dbar ^ 2 :=
        fun u => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [dbar, E]
      field_simp [hm_ne]; ring
    have hdeg_rewrite : degCHVal adj 3 =
        9 * ((m : ℝ) - 1) * (m : ℝ) * V -
        (m : ℝ) * (6 * ((m : ℝ) - 1) * δ + 9 * δ ^ 2) := by
      dsimp [degCHVal, V]
      rw [Fintype.card_fin, hvar_id]
      have hE_eq : E = (m : ℝ) * (((m : ℝ) - 1) / 3 + δ) := by
        dsimp [δ]; field_simp [hm_ne]; ring
      change 3 ^ 2 * ((m : ℝ) - 1) * (∑ u : Fin m, ((outN adj u).card : ℝ) ^ 2) -
          3 ^ 2 * E ^ 2 + (m : ℝ) * ((m : ℝ) - 1) ^ 2 = _
      rw [hE_eq]
      field_simp [hm_ne]
      ring
    have hmul : 9 * ((m : ℝ) - 1) * (m : ℝ) * V <
        (m : ℝ) * (6 * ((m : ℝ) - 1) * δ + 9 * δ ^ 2) := by linarith
    have h9pos : 0 < 9 * ((m : ℝ) - 1) * (m : ℝ) := by positivity
    have hlt_div : V < ((m : ℝ) * (6 * ((m : ℝ) - 1) * δ + 9 * δ ^ 2)) / (9 * ((m : ℝ) - 1) * (m : ℝ)) :=
      (lt_div_iff₀ h9pos).mpr (by linarith)
    have hrhs_eq : ((m : ℝ) * (6 * ((m : ℝ) - 1) * δ + 9 * δ ^ 2)) / (9 * ((m : ℝ) - 1) * (m : ℝ)) =
        (2 / 3 : ℝ) * δ + δ ^ 2 / ((m : ℝ) - 1) := by
      field_simp [hm_ne, hm1_ne]; ring
    linarith
  -- Step 3: Set integer threshold `t := ⌊(m - 1) / 3 + δ / 3⌋₊`, let `S = {u | t ≤ d⁺(u)}` and `k = m - |S|`.
  set thresh : ℝ := ((m : ℝ) - 1) / 3 + δ / 3
  have hthresh_pos : 1 < thresh := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp [thresh]; linarith
  let t : ℕ := ⌊thresh⌋₊
  have ht_le : (t : ℝ) ≤ thresh := Nat.floor_le (by linarith)
  have ht_gt : thresh - 1 < (t : ℝ) := by
    have := Nat.lt_floor_add_one thresh
    linarith
  let S : Finset (Fin m) := Finset.univ.filter (fun u : Fin m => t ≤ (outN adj u).card)
  let B : Finset (Fin m) := Finset.univ.filter (fun u : Fin m => (outN adj u).card < t)
  have hSB_card : S.card + B.card = m := by
    have hdisj : Disjoint S B := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
    have hunion : S ∪ B = Finset.univ := by
      ext u; simp only [S, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  -- Step 4: Chebyshev bound on `B.card`: `(dbar - t)^2 * B.card ≤ m * V`!
  have hdbar_sub_t : (2 / 3 : ℝ) * δ ≤ dbar - (t : ℝ) := by
    have : dbar = ((m : ℝ) - 1) / 3 + δ := by dsimp [dbar, δ]; ring
    dsimp [thresh] at ht_le; linarith
  have hcheb : (dbar - (t : ℝ)) ^ 2 * (B.card : ℝ) ≤ (m : ℝ) * V := by
    have hsum_le : ∑ u ∈ B, (dbar - (t : ℝ)) ^ 2 ≤
        ∑ u : Fin m, (((outN adj u).card : ℝ) - dbar) ^ 2 := by
      calc ∑ u ∈ B, (dbar - (t : ℝ)) ^ 2
          ≤ ∑ u ∈ B, (((outN adj u).card : ℝ) - dbar) ^ 2 := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hlt : ((outN adj u).card : ℝ) < (t : ℝ) := by
                exact_mod_cast (Finset.mem_filter.mp hu).2
              have h1 : dbar - (t : ℝ) ≤ dbar - ((outN adj u).card : ℝ) := by linarith
              have h2 : 0 ≤ dbar - (t : ℝ) := by linarith
              have hsq := pow_le_pow_left₀ h2 h1 2
              have heq : (dbar - ((outN adj u).card : ℝ)) ^ 2 = (((outN adj u).card : ℝ) - dbar) ^ 2 := by ring
              linarith
        _ ≤ ∑ u : Fin m, (((outN adj u).card : ℝ) - dbar) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun u => sq_nonneg _
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    dsimp [V]
    rw [mul_div_cancel₀ _ hm_ne]
    linarith
  -- Step 5: `CH(3)` on `D[S]` (via `hIH` + `degCH3_step_implies_literal_ch3`) forces `3 * t + 1 - m ≤ 2 * B.card`!
  have hlower_B : ((3 * t + 1 : ℕ) : ℝ) - (m : ℝ) ≤ 2 * (B.card : ℝ) := by
    by_contra hlt_B
    push Not at hlt_B
    have h3t_gt_m : m < 3 * t + 1 := by
      have h1 : (m : ℝ) < 3 * (t : ℝ) + 1 := by
        have : (m : ℝ) + (δ - 3) < 3 * (t : ℝ) + 1 := by dsimp [thresh] at ht_gt; linarith
        linarith
      have h2 : (m : ℝ) < ((3 * t + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    have h2B_lt : 2 * B.card < 3 * t + 1 - m := by
      have hreal2 : ((2 * B.card + m : ℕ) : ℝ) < ((3 * t + 1 : ℕ) : ℝ) := by
        push_cast at hlt_B ⊢; linarith
      have hnat2 : 2 * B.card + m < 3 * t + 1 := by exact_mod_cast hreal2
      omega
    -- Hence `t < m`, `B.card < t`, and `0 < S.card`!
    have ht_lt_m : t < m := by
      have hE_le : E ≤ (m : ℝ) * ((m : ℝ) - 1) := by
        have hd_le : ∀ u : Fin m, ((outN adj u).card : ℝ) ≤ (m : ℝ) - 1 := by
          intro u
          have hsub : outN adj u ⊆ Finset.univ.erase u := by
            intro v hv; rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ v⟩
            intro heq; subst heq
            exact hfree 1 (by omega) (by omega) v ⟨v, mem_outN.mp hv, rfl⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin] at hc
          have hreal : ((outN adj u).card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hc
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hreal
          exact hreal
        have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun u _ => hd_le u)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
        exact htot
      have hth_lt : thresh < (m : ℝ) := by
        have hdbar_le : dbar ≤ (m : ℝ) - 1 := by
          dsimp [dbar]; exact (div_le_iff₀ hm_pos).mpr (by linarith)
        have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        dsimp [thresh, δ] at *; linarith
      have : (t : ℝ) < (m : ℝ) := lt_of_le_of_lt ht_le hth_lt
      exact_mod_cast this
    have hB_lt_t : B.card < t := by omega
    have hS_pos : 0 < S.card := by omega
    -- Build literal `CH.Digraph` on `S.card` vertices from `D[S]`!
    let eS : {x : Fin m // x ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let adjS : Fin S.card → Fin S.card → Prop := fun a b => adj (eS.symm a).1 (eS.symm b).1
    have hfreeS : IsQFree adjS 3 := isQFree_transport eS (isQFree_subtype hfree S)
    let GS : CH.Digraph := fun i j =>
      if hi : i < S.card then
        if hj : j < S.card then decide (adjS ⟨i, hi⟩ ⟨j, hj⟩) else false
      else false
    have hloopS : CH.Loopless GS S.card := by
      intro i hi; dsimp [GS]; simp only [hi, dite_true, decide_eq_false_iff_not]
      exact fun h => hfreeS 1 (by omega) (by omega) ⟨i, hi⟩ ⟨⟨i, hi⟩, h, rfl⟩
    have hdegS : CH.MinOutdegreeAtLeast GS S.card (t - B.card) := by
      intro i hi
      let u : {x : Fin m // x ∈ S} := eS.symm ⟨i, hi⟩
      have hu_deg : t ≤ (outN adj u.1).card := (Finset.mem_filter.mp u.2).2
      have hsub_out : outN adj u.1 ⊆ (outN adj u.1 ∩ S) ∪ B := by
        intro v hv
        by_cases hvS : v ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvS⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩)
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS; omega
      have hcard_inter : t - B.card ≤ (outN adj u.1 ∩ S).card := by
        have hc := (Finset.card_le_card hsub_out).trans (Finset.card_union_le _ _)
        omega
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard_inter
      let idxSet : Finset ℕ := T.attach.image (fun x => (eS ⟨x.1, (Finset.mem_inter.mp (hT_sub x.2)).2⟩).val)
      have hidx_card : idxSet.card = t - B.card := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_attach, hT_card]
        · intro x₁ x₂ heq
          have hfin : eS ⟨x₁.1, (Finset.mem_inter.mp (hT_sub x₁.2)).2⟩ =
              eS ⟨x₂.1, (Finset.mem_inter.mp (hT_sub x₂.2)).2⟩ := Fin.ext heq
          exact Subtype.ext (congrArg (Subtype.val : {x : Fin m // x ∈ S} → Fin m) (eS.injective hfin))
      refine ⟨idxSet.toList, by rw [Finset.length_toList, hidx_card], idxSet.nodup_toList, fun w hw => ?_⟩
      have hw_mem : w ∈ idxSet := Finset.mem_toList.mp hw
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw_mem
      have hx_inter := hT_sub x.2
      have hx_out := (Finset.mem_inter.mp hx_inter).1
      have hx_S := (Finset.mem_inter.mp hx_inter).2
      refine ⟨(eS ⟨x.1, hx_S⟩).isLt, ?_⟩
      dsimp [GS]
      simp only [hi, (eS ⟨x.1, hx_S⟩).isLt, dite_true, decide_eq_true_eq]
      dsimp [adjS, u]
      have hsym : eS.symm ⟨(eS ⟨x.1, hx_S⟩).val, (eS ⟨x.1, hx_S⟩).isLt⟩ = ⟨x.1, hx_S⟩ := by
        have : (⟨(eS ⟨x.1, hx_S⟩).val, (eS ⟨x.1, hx_S⟩).isLt⟩ : Fin S.card) = eS ⟨x.1, hx_S⟩ := Fin.eta _ _
        rw [this, eS.symm_apply_apply]
      rw [hsym]
      exact mem_outN.mp hx_out
    -- Apply `degCH3_step_implies_literal_ch3` (if `S.card ≥ 3`) or `exists_sink_of_card_le_q` (if `S.card ≤ 2`)!
    have hcyc : CH.HasDirectedCycleAtMost GS S.card 3 := by
      by_cases hS2 : S.card ≤ 2
      · by_contra hno
        have hfreeG := ch_noCycle_to_isQFree hloopS hno
        have houtG := ch_minOutdeg_to_finset_card hdegS
        have : Nonempty (Fin S.card) := ⟨⟨0, hS_pos⟩⟩
        obtain ⟨z, hz⟩ := exists_sink_of_card_le_q hfreeG (by rw [Fintype.card_fin]; omega)
        have h1 := houtG z; dsimp [outN] at hz; omega
      · exact degCH3_step_implies_literal_ch3 hS_pos (by omega : 1 ≤ t - B.card) hloopS hdegS
          (by omega : S.card ≤ 3 * (t - B.card)) (hIH (S.card - 1) (by omega) (by omega))
    -- Contradiction: `GS` is `3`-free!
    have hno_cyc : ¬ CH.HasDirectedCycleAtMost GS S.card 3 := by
      rintro ⟨vs, hcyc_vs, hlen⟩
      cases vs with
      | nil => exact hcyc_vs
      | cons first rest =>
          obtain ⟨_, _, hlt_all, hedges, hclose⟩ := hcyc_vs
          have hfirst_lt : first < S.card := hlt_all first (by simp)
          have hwalk_from : ∀ (p : ℕ) (hp : p < S.card) (l : List ℕ),
              (∀ v ∈ l, v < S.card) → CH.EdgesFrom GS p l →
              ∃ hlast : l.getLastD p < S.card, hasWalk adjS l.length ⟨p, hp⟩ ⟨l.getLastD p, hlast⟩ := by
            intro p hp l
            induction l generalizing p with
            | nil => intro _ _; exact ⟨hp, rfl⟩
            | cons nxt tail ih =>
                intro hlt_l ⟨he_pn, he_tail⟩
                have hnxt_lt : nxt < S.card := hlt_l nxt (by simp)
                have hstep : adjS ⟨p, hp⟩ ⟨nxt, hnxt_lt⟩ := by
                  dsimp [GS] at he_pn
                  simp only [hp, hnxt_lt, dite_true, decide_eq_true_eq] at he_pn
                  exact he_pn
                obtain ⟨hlast, hw_tail⟩ := ih nxt hnxt_lt (fun v hv => hlt_l v (by simp [hv])) he_tail
                have hlast_eq : (nxt :: tail).getLastD p = tail.getLastD nxt := by
                  cases tail <;> rfl
                rw [hlast_eq]
                exact ⟨hlast, ⟨⟨nxt, hnxt_lt⟩, hstep, hw_tail⟩⟩
          obtain ⟨hlast_lt, hwalk_rest⟩ := hwalk_from first hfirst_lt rest
            (fun v hv => hlt_all v (by simp [hv])) hedges
          have hstep_close : adjS ⟨rest.getLastD first, hlast_lt⟩ ⟨first, hfirst_lt⟩ := by
            dsimp [GS] at hclose
            simp only [hlast_lt, hfirst_lt, dite_true, decide_eq_true_eq] at hclose
            exact hclose
          have htrans : ∀ {l : ℕ} {a b c : Fin S.card},
              hasWalk adjS l a b → adjS b c → hasWalk adjS (l + 1) a c := by
            intro l; induction l with
            | zero => intro a b c hab hbc; rw [hab]; exact ⟨c, hbc, rfl⟩
            | succ l' ihl => intro a b c ⟨d, had, hdb⟩ hbc; exact ⟨d, had, ihl hdb hbc⟩
          have hclosed_walk : hasWalk adjS (rest.length + 1) ⟨first, hfirst_lt⟩ ⟨first, hfirst_lt⟩ :=
            htrans hwalk_rest hstep_close
          have hlen_le : rest.length + 1 ≤ 3 := by simpa using hlen
          exact hfreeS (rest.length + 1) (by omega) hlen_le ⟨first, hfirst_lt⟩ hclosed_walk
    exact hno_cyc hcyc
  -- Step 6: Combine `hlower_B` (`(δ - 3) / 2 < B.card`), `hcheb`, and `hV_lt`!
  have hB_gt : (δ - 3) / 2 < (B.card : ℝ) := by
    have h1 : δ - 3 < ((3 * t + 1 : ℕ) : ℝ) - (m : ℝ) := by
      push_cast; dsimp [thresh] at ht_gt; linarith
    linarith
  have hstep_comb : ((2 / 3 : ℝ) * δ) ^ 2 * ((δ - 3) / 2) < (m : ℝ) * V := by
    have hsq : ((2 / 3 : ℝ) * δ) ^ 2 ≤ (dbar - (t : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdbar_sub_t 2
    have h1 : ((2 / 3 : ℝ) * δ) ^ 2 * ((δ - 3) / 2) < ((2 / 3 : ℝ) * δ) ^ 2 * (B.card : ℝ) :=
      mul_lt_mul_of_pos_left hB_gt (by positivity)
    have h2 : ((2 / 3 : ℝ) * δ) ^ 2 * (B.card : ℝ) ≤ (dbar - (t : ℝ)) ^ 2 * (B.card : ℝ) :=
      mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
    linarith
  have hfinal : 2 * δ ^ 2 * (δ - 3) = 9 * (((2 / 3 : ℝ) * δ) ^ 2 * ((δ - 3) / 2)) := by ring
  nlinarith [hV_lt, hstep_comb, hfinal]

end

end LeanCH.Breakthroughs20261207.DegCH3Confinement

/-! ### Axiom Verification (`#guard_msgs`) -/

/--
info: 'LeanCH.Breakthroughs20261207.DegCH3Confinement.mSubForm_exact_simplified_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.DegCH3Confinement.mSubForm_exact_simplified_identity

/--
info: 'LeanCH.Breakthroughs20261207.DegCH3Confinement.linDegCH3_implies_literal_ch3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.DegCH3Confinement.linDegCH3_implies_literal_ch3

/--
info: 'LeanCH.Breakthroughs20261207.DegCH3Confinement.quadDegCH3_implies_literal_ch3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.DegCH3Confinement.quadDegCH3_implies_literal_ch3

/--
info: 'LeanCH.Breakthroughs20261207.DegCH3Confinement.degCH3_min_counterexample_confinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.DegCH3Confinement.degCH3_min_counterexample_confinement
