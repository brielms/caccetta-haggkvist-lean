import checkpoints.direct_capstone.DirectCH.CH3SmallR
import checkpoints.direct_capstone.DirectCH.MultiResidualBCCT

/-! # `CH3Capstone` — Unified `CH(q = 3)` Capstone: Minimal Anatomy, `SNC` Tail, Razborov Theorem 3.1, Universal Cycle Identity, and `Psi2Arc` / Automaton-Dual Single-Leaf Closure

Directly targets `CaccettaHaggkvistFixedQ 3` (literal Caccetta–Häggkvist at cutoff `q = 3`)
with zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Minimal `CH(3)` Counterexample Extraction & Anatomy:**
   - `literal_CH3_of_no_least3`: refuting `LeastLiteralCHCounterexample 3 r n` (with `9 ≤ r`,
     `25 ≤ n` from `CH3SmallR`) closes full literal `CaccettaHaggkvistFixedQ 3`.
   - `literal_CH3_of_fourFree` & `LeastLiteralCHCounterexample.exists_fourCycle`: every `CH(3)`
     counterexample contains a directed 4-cycle (direct from `MultiResidualBCCT` `k = 3`).
   - `weighted_snc_threeFree_direct`, `snc_deletion_tail_bound`, &
     `LeastLiteralCHCounterexample.low_indegree_tail_card`: unconditional weighted `SNC`-deletion
     stochastic dominance (`t < w(S_t)` whenever `S_t ≠ V`), forcing
     `k + 1 ≤ |{v : |I_v| + 2 * r ≤ n + k - 1}|` for every `k < r` (and strict non-Eulerianity
     `∃ v, |I_v| < |O_v|` at `k = 0`).

2. **Exact Universal 2-Path & Cycle `CH(3)` Identity (`universal_twoPath_ch3_identity`,
   `universal_cycle_ch3_identity`):**
   For every 3-free digraph `D`, every weight `w : V → ℝ`, and every directed cycle
   `c : Fin l → V` (`l ≥ 1`):
   `∑ i, (3 * outLoad D w (c i) - W) = ∑ i, (psi2Weight D w (c i) (c (i+1)) - w (c i)
     + w(O_{c_i} ∩ Z_{c_{i+1}} ∩ O_{c_{i+2}}) - w(Z_{c_{i+1}} \ (O_{c_i} ∪ O_{c_{i+2}})))`.

3. **Unconditional Razborov Theorem 3.1 (`arXiv:1107.2247`) Inside the `CH(3)` Capstone:**
   - `LeastLiteralCHCounterexample.exists_razborov_forbidden`: every minimal `CH(3)` counterexample
     must contain an induced `Twisted Circle`, `In-Pendant`, or `Out-Pendant` (exact integer
     proof via critical arcs `argmin_{v ∈ O_u} |O_u ∩ O_v|` with zero density rescaling!).
   - `literal_CH3_of_razborov_forbidden_free`: full literal `CH(3)` for every 3-free digraph
     avoiding those three 4-vertex induced subgraphs.

4. **Sharpest Single-Leaf `CH(q = 3)` Closure Target (`Psi2Arc` & `Psi2AutomatonDual`):**
   - `literal_CH3_of_psi2Arc_unweighted`: 4-line `C_4[H]` blowup proving that unweighted
     `∃ u → v, 2 * |O_u ∩ O_v| ≤ |I_v \ (O_u ∪ {u})|` on all 3-free digraphs implies full
     literal `CaccettaHaggkvistFixedQ 3`.
   - `psi2Arc_of_automatonDual` & `literal_CH3_of_automatonDual`: direct sufficiency of the
     3-free 4-state automaton dual `2 * μ(I_x → I_x) ≤ μ(O_x → O_x) + μ(Z_x → O_x)` for all `x`,
     closing full literal `CaccettaHaggkvistFixedQ 3`.
   - Proved frontier of the leaf: `psi2Arc_of_eulerian` (all weighted-Eulerian 3-free digraphs),
     `psi2Arc_of_sink_in_outN` (whenever some `O_u` has a sink), and `psi1Arc_unconditional`
     (exact factor-1 bound `∃ u → v, w(O_u ∩ O_v) ≤ w(I_v \ (O_u ∪ {u}))` for all oriented graphs).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LeanCH.DirectCapstone.CH3Capstone

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 1: Minimal `CH(3)` Extraction, 4-Cycle Existence, & `SNC`-Deletion Tail Bound -/

/-- Weighted in-neighborhood load `∑_{u ∈ inN D v} w u`. -/
def inLoadW {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (v : V) : ℝ :=
  ∑ u ∈ inN D v, w u

/-- Non-neighborhood of `v` in `D`: `{x | x ≠ v ∧ ¬ D v x ∧ ¬ D x v}`. -/
def nonN {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (v : V) : Finset V :=
  Finset.univ.filter (fun x => x ≠ v ∧ ¬ D v x ∧ ¬ D x v)

lemma mem_nonN {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {v x : V} :
    x ∈ nonN D v ↔ x ≠ v ∧ ¬ D v x ∧ ¬ D x v := by
  simp [nonN]

/-- Pairwise non-adjacency predicate `x ≠ y ∧ ¬ D x y ∧ ¬ D y x`. -/
def NonAdj {V : Type*} (D : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ ¬ D x y ∧ ¬ D y x

lemma NonAdj.symm {V : Type*} {D : V → V → Prop} {x y : V} (h : NonAdj D x y) :
    NonAdj D y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- **Minimal `CH(3)` Counterexample Extraction:**
    Refuting `LeastLiteralCHCounterexample 3 r n` (for `9 ≤ r`, `25 ≤ n`) proves full
    literal `CaccettaHaggkvistFixedQ 3`. -/
theorem literal_CH3_of_no_least3
    (hno : ∀ r n : ℕ, 9 ≤ r → 25 ≤ n → ¬ Nonempty (LeastLiteralCHCounterexample 3 r n)) :
    CaccettaHaggkvistFixedQ 3 := by
  classical
  by_contra hnot
  let badOrder : ℕ → Prop := fun n =>
    ∃ r : ℕ, ∃ G : CH.Digraph,
      0 < n ∧ 0 < r ∧ n ≤ 3 * r ∧ CH.Loopless G n ∧ CH.MinOutdegreeAtLeast G n r ∧
      ¬ CH.HasDirectedCycleAtMost G n 3
  have hex : ∃ n, badOrder n := by
    unfold CaccettaHaggkvistFixedQ at hnot
    push Not at hnot
    obtain ⟨n, r, G, hn, hr, hnr, hloop, hmin, hnocyc⟩ := hnot
    exact ⟨n, r, G, hn, hr, hnr, hloop, hmin, hnocyc⟩
  let n : ℕ := Nat.find hex
  have hn_spec : badOrder n := Nat.find_spec hex
  have hn_min : ∀ m < n, ¬ badOrder m := fun m hm => Nat.find_min hex hm
  obtain ⟨r, G, hn, hr, hnr, hloop, hmin, hnocyc⟩ := hn_spec
  have hgt2r : 2 * r < n := by
    by_contra hle
    have hle2 : n ≤ 2 * r := by omega
    have hcyc2 := ch_q_le_two hn hr hloop hmin hle2
    have hceil : CH.ceilDiv n r ≤ 3 := by
      dsimp [CH.ceilDiv]
      have hmul_eq : 4 * r = 3 * r + r := by ring
      have hlt : n + r - 1 < 4 * r := by omega
      have hdiv_lt : (n + r - 1) / r < 4 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      omega
    rcases hcyc2 with ⟨verts, hcyc, hlen⟩
    exact hnocyc ⟨verts, hcyc, hlen.trans hceil⟩
  have hf0 : IsQFree (chAdj G n) 3 := ch_noCycle_to_isQFree hloop hnocyc
  have hdeg0 : ∀ v : Fin n, r ≤ (outN (chAdj G n) v).card := ch_minOutdeg_to_finset_card hmin
  let trimOut : Fin n → Finset (Fin n) :=
    fun v => Classical.choose (Finset.exists_subset_card_eq (hdeg0 v))
  have htrim_spec : ∀ v : Fin n, trimOut v ⊆ outN (chAdj G n) v ∧ (trimOut v).card = r :=
    fun v => Classical.choose_spec (Finset.exists_subset_card_eq (hdeg0 v))
  let adjTrim : Fin n → Fin n → Prop := fun u v => v ∈ trimOut u
  have hsub0 : ∀ u v, adjTrim u v → chAdj G n u v :=
    fun u v h => mem_outN.mp ((htrim_spec u).1 h)
  have hfTrim : IsQFree adjTrim 3 := isQFree_mono hsub0 hf0
  have hreg_trim : ∀ v : Fin n, (outN adjTrim v).card = r := by
    intro v
    have heq : outN adjTrim v = trimOut v := by ext u; simp [outN, adjTrim]
    rw [heq]; exact (htrim_spec v).2
  obtain ⟨adj, hsub, hfree, hcomplete⟩ := exists_shortReturnComplete adjTrim hfTrim
  have hdeg : ∀ v : Fin n, r ≤ (outN adj v).card := by
    intro v
    rw [← hreg_trim v]
    exact Finset.card_le_card fun u hu => mem_outN.mpr (hsub v u (mem_outN.mp hu))
  have hindep : HasIndepTriple adj := by
    by_contra hnot_tri
    have hsum1 : 0 < ∑ _ : Fin n, (1 : ℕ) := by simpa using hn
    obtain ⟨i, _, hi⟩ :=
      oneSided_integer_of_not_indepTriple (le_rfl : 3 ≤ 3) adj hfree hnot_tri (fun _ => 1) hsum1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hi
    have hqmul := Nat.mul_le_mul_left 3 (hdeg i)
    omega
  have hchild_fwd : ∀ (E : Fin n → Fin n → Prop) [DecidableRel E], IsQFree E 3 →
      ∀ S : Finset (Fin n), S.Nonempty → S.card < n →
        ∃ x ∈ S, 3 * (outN E x ∩ S).card < S.card := by
    intro E _ hfE S hSne hSlt
    by_contra hbad
    push Not at hbad
    let m : ℕ := S.card
    have hm_pos : 0 < m := Finset.card_pos.mpr hSne
    obtain ⟨x0, hx0S, hx0min⟩ :=
      Finset.exists_min_image S (fun x => (outN E x ∩ S).card) hSne
    let r' : ℕ := (outN E x0 ∩ S).card
    have hmr' : m ≤ 3 * r' := hbad x0 hx0S
    have hr'_pos : 0 < r' := by
      by_contra hz
      have h0 : r' = 0 := by omega
      rw [h0, Nat.mul_zero] at hmr'
      omega
    let e : Fin m ≃ {x : Fin n // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let E' : Fin m → Fin m → Prop := fun a b => E (e a).1 (e b).1
    have hfE' : IsQFree E' 3 := by
      simpa [E'] using isQFree_transport e.symm (isQFree_subtype hfE (· ∈ S))
    let G' : CH.Digraph := fun a b =>
      if ha : a < m then if hb : b < m then decide (E' ⟨a, ha⟩ ⟨b, hb⟩) else false else false
    obtain ⟨hloop', hnocyc'⟩ := noDirectedCycle_of_isQFree (by omega : 1 ≤ 3) E' hfE'
    have hmin' : CH.MinOutdegreeAtLeast G' m r' := by
      intro v hv
      let a : Fin m := ⟨v, hv⟩
      have hcard_eq : (outN E' a).card = (outN E (e a).1 ∩ S).card := by
        have himg : (outN E' a).image (fun b : Fin m => (e b).1) = outN E (e a).1 ∩ S := by
          ext y
          simp only [Finset.mem_image, mem_outN, Finset.mem_inter]
          constructor
          · rintro ⟨b, hab, rfl⟩; exact ⟨hab, (e b).2⟩
          · rintro ⟨hay, hyS⟩
            exact ⟨e.symm ⟨y, hyS⟩, by simpa [E'] using hay, by simp⟩
        rw [← himg, Finset.card_image_of_injective _ (fun b1 b2 h => e.injective (Subtype.ext h))]
      have hge : r' ≤ (outN E' a).card := by rw [hcard_eq]; exact hx0min (e a).1 (e a).2
      obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hge
      refine ⟨T'.toList.map Fin.val, ?_, ?_, ?_⟩
      · rw [List.length_map, Finset.length_toList, hT'card]
      · exact (Finset.nodup_toList T').map Fin.val_injective
      · intro w hw
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
        have hb' : b ∈ outN E' a := hT'sub (Finset.mem_toList.mp hb)
        refine ⟨b.isLt, ?_⟩
        simp only [G', hv, b.isLt, ↓reduceDIte, decide_eq_true_eq]
        exact mem_outN.mp hb'
    exact hn_min m hSlt ⟨r', G', hm_pos, hr'_pos, hmr', hloop', hmin', hnocyc'⟩
  have hchild_rev : ∀ (E : Fin n → Fin n → Prop) [DecidableRel E], IsQFree E 3 →
      ∀ S : Finset (Fin n), S.Nonempty → S.card < n →
        ∃ x ∈ S, 3 * (inN E x ∩ S).card < S.card := by
    intro E _ hfE S hSne hSlt
    obtain ⟨x, hxS, hlt⟩ := hchild_fwd (revAdj E) (isQFree_revAdj hfE) S hSne hSlt
    have heq : outN (revAdj E) x = inN E x := by ext y; simp [mem_outN, mem_inN, revAdj]
    rw [heq] at hlt
    exact ⟨x, hxS, hlt⟩
  let O : LeastLiteralCHCounterexample 3 r n := {
    hq := le_rfl
    hr := hr
    hn := hn
    hnq := hnr
    hn_gt := hgt2r
    adjTrim := adjTrim
    decTrim := inferInstance
    adj := adj
    decAdj := inferInstance
    hsub := hsub
    hfree := hfree
    hcomplete := hcomplete
    hreg_trim := hreg_trim
    hdeg := hdeg
    hindep := hindep
    hchild_fwd := hchild_fwd
    hchild_rev := hchild_rev
  }
  have ⟨hr9, hn25⟩ := O.r_ge_nine_q3
  exact hno r n hr9 hn25 ⟨O⟩

/-- **Unconditional 4-Free `CH(3)`** (direct 1-line corollary of `MultiResidualBCCT` `k = 3`). -/
theorem literal_CH3_of_fourFree {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (_hr : 0 < r) (hnr : n ≤ 3 * r)
    (_hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r)
    (hfour : IsQFree (chAdj G n) 4) :
    CH.HasDirectedCycleAtMost G n 3 := by
  exfalso
  have hdeg : ∀ v : Fin n, r ≤ (outImage (chAdj G n) {v}).card := by
    intro v
    rw [outImage_singleton_eq_outN]
    exact ch_minOutdeg_to_finset_card hmin v
  have hord := order_ge_of_twoKSubTwoFree (k := 3) (by decide) hn hfour hdeg
  omega

/-- Every `LeastLiteralCHCounterexample 3 r n` must contain a directed 4-cycle. -/
theorem exists_fourCycle_of_least3 {r n : ℕ} (O : LeastLiteralCHCounterexample 3 r n) :
    ∃ a b c d : Fin n, O.adj a b ∧ O.adj b c ∧ O.adj c d ∧ O.adj d a := by
  by_contra hno4
  have hfour : IsQFree O.adj 4 := by
    intro l hl1 hl4 v hw
    by_cases hl3 : l ≤ 3
    · exact O.hfree l hl1 hl3 v hw
    · have hl_eq : l = 4 := by omega
      subst hl_eq
      rcases hw with ⟨b, hab, c, hbc, d, hcd, a', hda, ha'⟩
      rw [ha'] at hda
      exact hno4 ⟨v, b, c, d, hab, hbc, hcd, hda⟩
  have hdeg : ∀ v : Fin n, r ≤ (outImage O.adj {v}).card := by
    intro v
    rw [outImage_singleton_eq_outN]
    exact O.hdeg v
  have hord := order_ge_of_twoKSubTwoFree (k := 3) (by decide) O.hn hfour hdeg
  have := O.hnq
  omega

/-- Weighted `SNC` bound (`2 * outLoad + inLoad + w v ≤ ∑ w`) on any 3-free digraph on `Fin m`,
    proved directly from `MultiResidualBCCT` (`k = 2`). -/
theorem weighted_snc_threeFree_direct {m : ℕ} (hm : 1 ≤ m)
    {D : Fin m → Fin m → Prop} [DecidableRel D] (free : IsQFree D 3)
    (w : Fin m → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ v : Fin m, 2 * outLoad D w v + inLoadW D w v + w v ≤ ∑ x : Fin m, w x := by
  have free2 : IsQFree D (2 * 2 - 2) := fun l hl1 hl2 v hw' => free l hl1 (by omega) v hw'
  obtain ⟨v, hv⟩ := kFoldSeymour_realWeighted_of_twoKSubTwoFree (k := 2) le_rfl hm free2 w hw
  let R := reachLe D 2 v
  let I := inN D v
  have hR_not_v : v ∉ R := by
    intro hmem
    simp only [R, reachLe, mem_filter, mem_univ, true_and] at hmem
    obtain ⟨l, hl1, hl2, hwalk⟩ := hmem
    exact free l hl1 (by omega) v hwalk
  have hI_not_v : v ∉ I := by
    intro hmem
    exact free 1 le_rfl (by omega) v ⟨v, mem_inN.mp hmem, rfl⟩
  have hRI_disj : Disjoint R I := by
    rw [Finset.disjoint_left]
    intro u huR huI
    simp only [R, reachLe, mem_filter, mem_univ, true_and] at huR
    obtain ⟨l, hl1, hl2, hwalk⟩ := huR
    exact free (l + 1) (by omega) (by omega) v (hasWalk_trans hwalk ⟨v, mem_inN.mp huI, rfl⟩)
  have hdisj_v : Disjoint (R ∪ I) {v} := by
    rw [Finset.disjoint_singleton_right, mem_union]
    exact not_or.mpr ⟨hR_not_v, hI_not_v⟩
  have hsum : ∑ x ∈ (R ∪ I) ∪ {v}, w x = reachLeLoad D 2 w v + inLoadW D w v + w v := by
    rw [sum_union hdisj_v, sum_union hRI_disj, sum_singleton]
    rfl
  have hle := sum_le_sum_of_subset_of_nonneg (subset_univ ((R ∪ I) ∪ {v})) (fun x _ _ => hw x)
  rw [hsum] at hle
  refine ⟨v, ?_⟩
  norm_num at hv
  linarith

/-- **4-Line Global `SNC`-Deletion Stochastic Dominance / Tail Bound:**
    In every 3-free digraph `(D, w)` (`w > 0`) with `∀ v, d * W ≤ w(O_v)` (where `W = ∑ w`),
    for every threshold `t ∈ ℝ`, letting `S_t := {v | w(I_v) ≤ (1 - 2 * d) * W + t}`,
    whenever `S_t ≠ univ` we have the strict mass lower bound `t < ∑_{v ∈ S_t} w v`. -/
theorem snc_deletion_tail_bound {m : ℕ}
    {D : Fin m → Fin m → Prop} [DecidableRel D] (free : IsQFree D 3)
    {w : Fin m → ℝ} (hw : ∀ x, 0 < w x) {d t : ℝ}
    (hdeg : ∀ v : Fin m, d * (∑ x : Fin m, w x) ≤ outLoad D w v) :
    let W := ∑ x : Fin m, w x
    let S := Finset.univ.filter (fun v : Fin m => inLoadW D w v ≤ (1 - 2 * d) * W + t)
    S ≠ Finset.univ → t < ∑ v ∈ S, w v := by
  intro W S hne
  have hcompl_ne : Sᶜ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
    exact hne hemp
  let e : Fin Sᶜ.card ≃ {x : Fin m // x ∈ Sᶜ} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
  let D' : Fin Sᶜ.card → Fin Sᶜ.card → Prop := fun a b => D (e a).1 (e b).1
  have hfree' : IsQFree D' 3 := by
    simpa [D'] using isQFree_transport e.symm (isQFree_subtype free (· ∈ Sᶜ))
  let w' : Fin Sᶜ.card → ℝ := fun a => w (e a).1
  have hw'_pos : ∀ a, 0 < w' a := fun a => hw (e a).1
  obtain ⟨a, ha⟩ := weighted_snc_threeFree_direct hcompl_ne.card_pos hfree' w'
    (fun a => (hw'_pos a).le)
  let v : Fin m := (e a).1
  have hv_mem : v ∈ Sᶜ := (e a).2
  have hv_notS : v ∉ S := Finset.mem_compl.mp hv_mem
  have hv_in_gt : (1 - 2 * d) * W + t < inLoadW D w v := by
    have : ¬ inLoadW D w v ≤ (1 - 2 * d) * W + t := fun h =>
      hv_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    linarith
  have hsum_compl : ∑ b : Fin Sᶜ.card, w' b = ∑ x ∈ Sᶜ, w x := by
    rw [← Finset.sum_attach Sᶜ w]
    exact Equiv.sum_comp e (fun x : {y : Fin m // y ∈ Sᶜ} => w x.1)
  have hout_eq : outLoad D' w' a = ∑ u ∈ outN D v ∩ Sᶜ, w u := by
    unfold outLoad
    have hbij : ∑ b ∈ outN D' a, w' b = ∑ u ∈ (outN D' a).image (fun b => (e b).1), w u := by
      rw [Finset.sum_image (fun b1 _ b2 _ h => e.injective (Subtype.ext h))]
    rw [hbij]
    congr 1
    ext u
    simp only [Finset.mem_image, mem_outN, Finset.mem_inter]
    constructor
    · rintro ⟨b, hab, rfl⟩; exact ⟨hab, (e b).2⟩
    · rintro ⟨hvu, hu⟩; exact ⟨e.symm ⟨u, hu⟩, by simpa [D', v] using hvu, by simp⟩
  have hin_eq : inLoadW D' w' a = ∑ u ∈ inN D v ∩ Sᶜ, w u := by
    unfold inLoadW
    have hbij : ∑ b ∈ inN D' a, w' b = ∑ u ∈ (inN D' a).image (fun b => (e b).1), w u := by
      rw [Finset.sum_image (fun b1 _ b2 _ h => e.injective (Subtype.ext h))]
    rw [hbij]
    congr 1
    ext u
    simp only [Finset.mem_image, mem_inN, Finset.mem_inter]
    constructor
    · rintro ⟨b, hab, rfl⟩; exact ⟨hab, (e b).2⟩
    · rintro ⟨huv, hu⟩; exact ⟨e.symm ⟨u, hu⟩, by simpa [D', v] using huv, by simp⟩
  -- Since `outN D v` and `inN D v` are disjoint, `(outN D v ∩ S) ⊔ (inN D v ∩ S) ⊆ S`!
  have hO_split : outLoad D w v = (∑ u ∈ outN D v ∩ Sᶜ, w u) + (∑ u ∈ outN D v ∩ S, w u) := by
    unfold outLoad
    have hdisj : Disjoint (outN D v ∩ Sᶜ) (outN D v ∩ S) :=
      Finset.disjoint_left.mpr fun u h1 h2 =>
        Finset.mem_compl.mp (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    rw [← Finset.sum_union hdisj]
    congr 1; ext u; simp [Finset.mem_compl]; tauto
  have hI_split : inLoadW D w v = (∑ u ∈ inN D v ∩ Sᶜ, w u) + (∑ u ∈ inN D v ∩ S, w u) := by
    unfold inLoadW
    have hdisj : Disjoint (inN D v ∩ Sᶜ) (inN D v ∩ S) :=
      Finset.disjoint_left.mpr fun u h1 h2 =>
        Finset.mem_compl.mp (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    rw [← Finset.sum_union hdisj]
    congr 1; ext u; simp [Finset.mem_compl]; tauto
  have hOI_disj : Disjoint (outN D v ∩ S) (inN D v ∩ S) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact isQFree_asym (by decide) free
      (mem_outN.mp (Finset.mem_inter.mp hu1).1) (mem_inN.mp (Finset.mem_inter.mp hu2).1)
  have hOI_sub : (outN D v ∩ S) ∪ (inN D v ∩ S) ⊆ S :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hOI_sum : (∑ u ∈ outN D v ∩ S, w u) + (∑ u ∈ inN D v ∩ S, w u) ≤ ∑ u ∈ S, w u := by
    rw [← Finset.sum_union hOI_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hOI_sub (fun x _ _ => (hw x).le)
  have hO_inS_le : ∑ u ∈ outN D v ∩ S, w u ≤ ∑ u ∈ S, w u :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun x _ _ => (hw x).le)
  have hW_split : (∑ u ∈ S, w u) + (∑ u ∈ Sᶜ, w u) = W := Finset.sum_add_sum_compl S w
  have hdeg_v : d * W ≤ outLoad D w v := hdeg v
  have hwa : 0 < w' a := hw'_pos a
  rw [hout_eq, hin_eq, hsum_compl] at ha
  linarith

/-- **Unconditional Cardinality Low-Indegree Tail on Every Minimal `CH(3)` Counterexample:**
    For every `k : ℕ`, if the set `S_k := {v | (inN O.adj v).card + 2 * r ≤ n + k}` is not all
    of `Fin n`, then `k + 1 ≤ S_k.card`. In particular (`k = 0`), every `CH(3)` counterexample
    is strictly non-Eulerian (`∃ v, (inN O.adj v).card < (outN O.adj v).card`). -/
theorem low_indegree_tail_card {r n : ℕ} (O : LeastLiteralCHCounterexample 3 r n) (k : ℕ) :
    let S := Finset.univ.filter (fun v : Fin n => (inN O.adj v).card + 2 * r ≤ n + k)
    S ≠ Finset.univ → k + 1 ≤ S.card := by
  intro S hne
  have htail := snc_deletion_tail_bound O.hfree (w := fun _ => (1 : ℝ)) (fun _ => one_pos)
    (d := (r : ℝ) / (n : ℝ)) (t := (k : ℝ)) (fun v => by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast O.hn
      simp only [outLoad, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, div_mul_cancel₀ _ hn_pos.ne']
      exact_mod_cast O.hdeg v)
  have hS_eq : Finset.univ.filter (fun v : Fin n =>
      inLoadW O.adj (fun _ => (1 : ℝ)) v ≤
        (1 - 2 * ((r : ℝ) / (n : ℝ))) * (∑ _ : Fin n, (1 : ℝ)) + (k : ℝ)) = S := by
    ext v
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast O.hn
    simp only [S, inLoadW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsimp : (1 - 2 * ((r : ℝ) / (n : ℝ))) * (n : ℝ) + (k : ℝ) =
        (n : ℝ) - 2 * (r : ℝ) + (k : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hsimp]
    constructor <;> intro h
    · exact_mod_cast (show ((inN O.adj v).card : ℝ) + 2 * (r : ℝ) ≤ (n : ℝ) + (k : ℝ) by linarith)
    · have h' : ((inN O.adj v).card : ℝ) + 2 * (r : ℝ) ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast h
      linarith
  dsimp only at htail
  rw [hS_eq] at htail
  have hlt := htail hne
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
  have hlt_nat : k < S.card := by exact_mod_cast hlt
  omega

/-- Direct 3-line proof that every `LeastLiteralCHCounterexample 3 r n` is strictly non-Eulerian:
    some vertex satisfies `(inN O.adj v).card < r ≤ (outN O.adj v).card`. -/
theorem exists_inDeg_lt_r_of_least3 {r n : ℕ} (O : LeastLiteralCHCounterexample 3 r n) :
    ∃ v : Fin n, (inN O.adj v).card < r := by
  obtain ⟨x, hx⟩ := weighted_snc_threeFree_direct O.hn O.hfree (fun _ => (1 : ℝ))
    (fun _ => zero_le_one)
  simp only [outLoad, inLoadW, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hx
  have hx_nat : 2 * (outN O.adj x).card + (inN O.adj x).card + 1 ≤ n := by exact_mod_cast hx
  have hox : r ≤ (outN O.adj x).card := O.hdeg x
  have hnr := O.hnq
  exact ⟨x, by omega⟩

/-! ### Part 2: Exact Universal 2-Path & Cycle `CH(3)` Identity -/

/-- The single-arc quantity `ψ₂(u, v) = 2 * w(O_u ∩ O_v) - w(I_v \ (O_u ∪ {u}))`. -/
def psi2Weight {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (u v : V) : ℝ :=
  2 * (∑ x ∈ outN D u ∩ outN D v, w x) - ∑ x ∈ inN D v \ (outN D u ∪ {u}), w x

/-- Equivalent expansion `ψ₂(u, v) = 2 * w(O_u ∩ O_v) + w(O_u ∩ I_v) + w u - w(I_v)` for `u → v`. -/
lemma psi2Weight_eq_expanded {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf : IsQFree D 3) (w : V → ℝ)
    {u v : V} (huv : D u v) :
    psi2Weight D w u v =
      2 * (∑ x ∈ outN D u ∩ outN D v, w x) + (∑ x ∈ outN D u ∩ inN D v, w x) + w u -
        inLoadW D w v := by
  unfold psi2Weight inLoadW
  have hsub : (outN D u ∩ inN D v) ∪ {u} ⊆ inN D v := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact (Finset.mem_inter.mp hx1).2
    · rw [Finset.mem_singleton.mp hx2]; exact mem_inN.mpr huv
  have hdisj : Disjoint (outN D u ∩ inN D v) {u} := by
    rw [Finset.disjoint_singleton_right]
    intro hu
    exact isQFree_irrefl (by decide) hf u (mem_outN.mp (Finset.mem_inter.mp hu).1)
  have hsdiff_eq : inN D v \ (outN D u ∪ {u}) = inN D v \ ((outN D u ∩ inN D v) ∪ {u}) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
    tauto
  rw [hsdiff_eq, Finset.sum_sdiff_eq_sub hsub, Finset.sum_union hdisj, Finset.sum_singleton]
  ring

/-- **Exact Universal 2-Path `CH(3)` Identity** (zero forbidden subgraphs, arbitrary 3-free `D`,
    arbitrary `w : V → ℝ`, arbitrary 2-path `u → v → z`):
    `(w(O_u) + w(O_v) + w(O_z) - W) + (w(O_u ∩ O_v) - w(O_v ∩ O_z)) =
      ψ₂(u, v) - w u + w(O_u ∩ Z_v ∩ O_z) - w(Z_v \ (O_u ∪ O_z))`. -/
theorem universal_twoPath_ch3_identity {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf : IsQFree D 3) (w : V → ℝ)
    {u v z : V} (huv : D u v) (hvz : D v z) :
    (outLoad D w u + outLoad D w v + outLoad D w z - ∑ x : V, w x) +
      ((∑ x ∈ outN D u ∩ outN D v, w x) - (∑ x ∈ outN D v ∩ outN D z, w x)) =
      psi2Weight D w u v - w u +
        (∑ x ∈ outN D u ∩ nonN D v ∩ outN D z, w x) -
        (∑ x ∈ nonN D v \ (outN D u ∪ outN D z), w x) := by
  rw [psi2Weight_eq_expanded hf w huv]
  -- Pointwise indicator identity over every `x : V`!
  have hind : ∀ S : Finset V, ∑ x ∈ S, w x = ∑ x : V, if x ∈ S then w x else 0 := fun S => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  unfold outLoad inLoadW
  simp_rw [hind]
  have hcombine : ∀ (f g : V → ℝ), (∑ x : V, f x) + (∑ x : V, g x) = ∑ x : V, (f x + g x) :=
    fun f g => (Finset.sum_add_distrib).symm
  have hsub_sum : ∀ (f g : V → ℝ), (∑ x : V, f x) - (∑ x : V, g x) = ∑ x : V, (f x - g x) :=
    fun f g => by rw [Finset.sum_sub_distrib]
  have hmul_sum : ∀ (c : ℝ) (f : V → ℝ), c * (∑ x : V, f x) = ∑ x : V, (c * f x) :=
    fun c f => Finset.mul_sum _ _ _
  have hw_u : w u = ∑ x : V, if x = u then w x else 0 := by simp
  have hwu_cancel : ∀ a b : ℝ, a + b - b = a := fun _ _ => by ring
  rw [show (2 * ∑ x : V, if x ∈ outN D u ∩ outN D v then w x else 0) +
      (∑ x : V, if x ∈ outN D u ∩ inN D v then w x else 0) + w u -
      (∑ x : V, if x ∈ inN D v then w x else 0) - w u =
      (2 * ∑ x : V, if x ∈ outN D u ∩ outN D v then w x else 0) +
      (∑ x : V, if x ∈ outN D u ∩ inN D v then w x else 0) -
      (∑ x : V, if x ∈ inN D v then w x else 0) by ring]
  simp only [hcombine, hsub_sum, hmul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hnot_both : ¬ (D v x ∧ D x v) := fun h => isQFree_asym (by decide) hf h.1 h.2
  have hno_c3 : ¬ (D x v ∧ D z x) := fun h =>
    hf 3 (by decide) le_rfl v ⟨z, hvz, ⟨x, h.2, ⟨v, h.1, rfl⟩⟩⟩
  have hnot_v_v : ¬ D v v := isQFree_irrefl (by decide) hf v
  have hnot_z_v : ¬ D z v := fun h => isQFree_asym (by decide) hf hvz h
  simp only [mem_outN, mem_inN, mem_nonN, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
  by_cases hxv : x = v
  · subst hxv
    simp [huv, hnot_v_v, hnot_z_v]
  · by_cases hvx : D v x
    · have hnvx : ¬ D x v := fun h => hnot_both ⟨hvx, h⟩
      by_cases hux : D u x <;> by_cases hzx : D z x <;> simp [hxv, hvx, hnvx, hux, hzx] <;> ring
    · by_cases hxv_arc : D x v
      · have hnzx : ¬ D z x := fun h => hno_c3 ⟨hxv_arc, h⟩
        by_cases hux : D u x <;> simp [hxv, hvx, hxv_arc, hnzx, hux]
      · by_cases hux : D u x <;> by_cases hzx : D z x <;>
          simp [hxv, hvx, hxv_arc, hux, hzx]

lemma fin_add_one_add_one {l : ℕ} [NeZero l] (i : Fin l) :
    i + 1 + 1 = i + 2 := by
  apply Fin.ext
  have h1 : (1 : Fin l).val = 1 % l := Fin.val_one' l
  have h2 : (2 : Fin l).val = 2 % l := rfl
  simp only [Fin.val_add, h1, h2]
  by_cases hl : l = 1
  · subst hl; simp
  · have h1lt : 1 < l := by have := NeZero.pos l; omega
    rw [Nat.mod_eq_of_lt h1lt, Nat.mod_add_mod, Nat.add_assoc,
      show (1 : ℕ) + 1 = 2 from rfl, Nat.add_mod, Nat.mod_eq_of_lt i.isLt]

/-- **Exact Universal Cycle `CH(3)` Identity:**
    For every 3-free digraph `D`, every weight `w : V → ℝ`, and every directed cycle
    `c : Fin l → V` (`l ≥ 1`, `∀ i, D (c i) (c (i + 1))`), summing `universal_twoPath_ch3_identity`
    cancels the telescoping `O_u ∩ O_v` term identically. -/
theorem universal_cycle_ch3_identity {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf : IsQFree D 3) (w : V → ℝ)
    {l : ℕ} [NeZero l] (c : Fin l → V) (hc : ∀ i : Fin l, D (c i) (c (i + 1))) :
    ∑ i : Fin l, (3 * outLoad D w (c i) - ∑ x : V, w x) =
      ∑ i : Fin l,
        (psi2Weight D w (c i) (c (i + 1)) - w (c i) +
          (∑ x ∈ outN D (c i) ∩ nonN D (c (i + 1)) ∩ outN D (c (i + 2)), w x) -
          (∑ x ∈ nonN D (c (i + 1)) \ (outN D (c i) ∪ outN D (c (i + 2))), w x)) := by
  have hshift : ∀ f : Fin l → ℝ, ∑ i : Fin l, f (i + 1) = ∑ i : Fin l, f i := fun f =>
    Equiv.sum_comp (Equiv.addRight (1 : Fin l)) f
  have hshift2 : ∀ f : Fin l → ℝ, ∑ i : Fin l, f (i + 2) = ∑ i : Fin l, f i := fun f =>
    Equiv.sum_comp (Equiv.addRight (2 : Fin l)) f
  have hstep : ∀ i : Fin l,
      (outLoad D w (c i) + outLoad D w (c (i + 1)) + outLoad D w (c (i + 2)) - ∑ x : V, w x) +
        ((∑ x ∈ outN D (c i) ∩ outN D (c (i + 1)), w x) -
          (∑ x ∈ outN D (c (i + 1)) ∩ outN D (c (i + 2)), w x)) =
      psi2Weight D w (c i) (c (i + 1)) - w (c i) +
        (∑ x ∈ outN D (c i) ∩ nonN D (c (i + 1)) ∩ outN D (c (i + 2)), w x) -
        (∑ x ∈ nonN D (c (i + 1)) \ (outN D (c i) ∪ outN D (c (i + 2))), w x) := fun i => by
    have h1 := hc i
    have h2 := hc (i + 1)
    rw [fin_add_one_add_one] at h2
    exact universal_twoPath_ch3_identity hf w h1 h2
  rw [← Finset.sum_congr rfl (fun i _ => hstep i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 := hshift (fun i => outLoad D w (c i))
  have h2 := hshift2 (fun i => outLoad D w (c i))
  have h3 := hshift (fun i => ∑ x ∈ outN D (c i) ∩ outN D (c (i + 1)), w x)
  have h3' : ∑ i : Fin l, ∑ x ∈ outN D (c (i + 1)) ∩ outN D (c (i + 2)), w x =
      ∑ i : Fin l, ∑ x ∈ outN D (c i) ∩ outN D (c (i + 1)), w x := by
    convert h3 using 2 with i
    rw [fin_add_one_add_one]
  have hmul3 : ∑ i : Fin l, 3 * outLoad D w (c i) = 3 * ∑ i : Fin l, outLoad D w (c i) := by
    rw [Finset.mul_sum]
  rw [hmul3, h1, h2, h3']
  ring

/-! ### Part 3: Unconditional Razborov Theorem 3.1 (`arXiv:1107.2247`) Inside `CH(q = 3)` Capstone -/

/-- Induced `Twisted Circle` (Razborov Fig. 1): `u → v → w`, `u → x`, `w → x`, `u ⊥ w`, `v ⊥ x`. -/
def HasInducedTwistedCircle {V : Type*} (D : V → V → Prop) : Prop :=
  ∃ u v w x : V, D u v ∧ D v w ∧ D u x ∧ D w x ∧ NonAdj D u w ∧ NonAdj D v x

/-- Induced `In-Pendant` (Razborov Fig. 1): transitive triangle `a → b → c, a → c`,
    pendant `y → b` with `y ⊥ a` and `y ⊥ c`. -/
def HasInducedInPendant {V : Type*} (D : V → V → Prop) : Prop :=
  ∃ a b c y : V, D a b ∧ D b c ∧ D a c ∧ D y b ∧ NonAdj D y a ∧ NonAdj D y c

/-- Induced `Out-Pendant` (Razborov Fig. 1): transitive triangle `a → b → c, a → c`,
    pendant `b → y` with `y ⊥ a` and `y ⊥ c`. -/
def HasInducedOutPendant {V : Type*} (D : V → V → Prop) : Prop :=
  ∃ a b c y : V, D a b ∧ D b c ∧ D a c ∧ D b y ∧ NonAdj D y a ∧ NonAdj D y c

/-- Union of Razborov's three 4-vertex forbidden induced subgraphs (`arXiv:1107.2247`, Fig. 1). -/
def HasRazborovForbidden {V : Type*} (D : V → V → Prop) : Prop :=
  HasInducedTwistedCircle D ∨ HasInducedInPendant D ∨ HasInducedOutPendant D

/-- A critical edge `u → v` minimizes `|outN D u ∩ outN D v|` over all `v ∈ outN D u`. -/
def IsCriticalArc {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (u v : V) : Prop :=
  D u v ∧ ∀ v' ∈ outN D u, (outN D u ∩ outN D v).card ≤ (outN D u ∩ outN D v').card

/-- Every vertex in a `LeastLiteralCHCounterexample 3 r n` has an outgoing critical arc. -/
lemma exists_criticalArc_of_least3 {r n : ℕ} (O : LeastLiteralCHCounterexample 3 r n) (u : Fin n) :
    ∃ v : Fin n, IsCriticalArc O.adj u v := by
  have hne : (outN O.adj u).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le O.hr (O.hdeg u))
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (outN O.adj u)
    (fun v => (outN O.adj u ∩ outN O.adj v).card) hne
  exact ⟨v, mem_outN.mp hv, hmin⟩

/-- **Razborov Claim 5.1:** On a critical arc `v → w` avoiding `In-Pendant` and `Twisted Circle`,
    there is no pair `x, y` with `v → x`, `w → x`, `w → y`, `y → x`, `v ⊥ y`. -/
lemma razborov_claim_5_1 {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf : IsQFree D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hnoIn : ¬ HasInducedInPendant D)
    {v w : V} (hcrit : IsCriticalArc D v w) :
    ∀ x y : V, ¬ (D v x ∧ D w x ∧ D w y ∧ D y x ∧ NonAdj D v y) := by
  intro x y ⟨hvx, hwx, hwy, hyx, hvy⟩
  have hsub : outN D v ∩ outN D x ⊆ (outN D v ∩ outN D w).erase x := by
    intro z hz
    have hvz : D v z := mem_outN.mp (Finset.mem_inter.mp hz).1
    have hxz : D x z := mem_outN.mp (Finset.mem_inter.mp hz).2
    have hzx_ne : z ≠ x := fun h => isQFree_irrefl (by decide) hf x (h ▸ hxz)
    -- `y` and `z` cannot be independent (else `(v, x, z, y)` is an induced In-Pendant).
    have hyz : D y z := by
      have hzy : ¬ D z y := fun h => hf 3 (by decide) le_rfl x ⟨z, hxz, ⟨y, h, ⟨x, hyx, rfl⟩⟩⟩
      have hne_yz : y ≠ z := fun h => hvy.2.1 (h ▸ hvz)
      by_contra hnyz
      exact hnoIn ⟨v, x, z, y, hvx, hxz, hvz, hyx, hvy.symm, ⟨hne_yz, hnyz, hzy⟩⟩
    -- `w` and `z` cannot be independent (else `(v, w, y, z)` is an induced Twisted Circle).
    have hwz : D w z := by
      have hzw : ¬ D z w := fun h => hf 3 (by decide) le_rfl w ⟨y, hwy, ⟨z, hyz, ⟨w, h, rfl⟩⟩⟩
      have hne_wz : w ≠ z := fun h => isQFree_asym (by decide) hf hwx (h ▸ hxz)
      by_contra hnwz
      exact hnoTC ⟨v, w, y, z, hcrit.1, hwy, hvz, hyz, hvy, ⟨hne_wz, hnwz, hzw⟩⟩
    exact Finset.mem_erase.mpr ⟨hzx_ne, Finset.mem_inter.mpr ⟨mem_outN.mpr hvz, mem_outN.mpr hwz⟩⟩
  have hx_mem : x ∈ outN D v ∩ outN D w := Finset.mem_inter.mpr ⟨mem_outN.mpr hvx, mem_outN.mpr hwx⟩
  have hlt : (outN D v ∩ outN D x).card < (outN D v ∩ outN D w).card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_of_mem hx_mem
    have hpos : 0 < (outN D v ∩ outN D w).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
    omega
  have hge := hcrit.2 x (mem_outN.mpr hvx)
  omega

/-- **Razborov Claim 5.2:** On a `LeastLiteralCHCounterexample 3 r n`, every critical arc `v → w`
    has a vertex `x ∈ outN O.adj w` independent of `v`. -/
lemma razborov_claim_5_2 {r n : ℕ} (O : LeastLiteralCHCounterexample 3 r n)
    {v w : Fin n} (hcrit : IsCriticalArc O.adj v w) :
    ∃ x : Fin n, O.adj w x ∧ NonAdj O.adj v x := by
  have hne : (outN O.adj v).Nonempty := ⟨w, mem_outN.mpr hcrit.1⟩
  have hlt_n : (outN O.adj v).card < n := by
    have hsub : outN O.adj v ⊆ Finset.univ.erase v := by
      intro y hy
      exact Finset.mem_erase.mpr
        ⟨fun h => isQFree_irrefl (by decide) O.hfree v (by subst h; exact mem_outN.mp hy),
          Finset.mem_univ y⟩
    have h1 := Finset.card_le_card hsub
    have h2 : (Finset.univ.erase v : Finset (Fin n)).card = n - 1 := by simp
    have := O.hn
    omega
  obtain ⟨w', hw'O, hw'_lt⟩ := O.hchild_fwd O.adj O.hfree (outN O.adj v) hne hlt_n
  have hle_min := hcrit.2 w' hw'O
  have hcomm_eq : (outN O.adj w' ∩ outN O.adj v).card = (outN O.adj v ∩ outN O.adj w').card := by
    rw [Finset.inter_comm]
  have h3lt : 3 * (outN O.adj v ∩ outN O.adj w).card < n := by
    omega
  have hw_deg : n ≤ 3 * (outN O.adj w).card := by
    have := O.hnq; have := O.hdeg w; omega
  have hlt_w : (outN O.adj v ∩ outN O.adj w).card < (outN O.adj w).card := by omega
  have hsdiff_ne : (outN O.adj w \ outN O.adj v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : outN O.adj w ⊆ outN O.adj v ∩ outN O.adj w := by
      intro x hx
      refine Finset.mem_inter.mpr ⟨?_, hx⟩
      by_contra hnot
      have : x ∈ outN O.adj w \ outN O.adj v := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
      rw [hemp] at this; exact Finset.notMem_empty x this
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x, hx⟩ := hsdiff_ne
  have hwx : O.adj w x := mem_outN.mp (Finset.mem_sdiff.mp hx).1
  have hnvx : ¬ O.adj v x := fun h => (Finset.mem_sdiff.mp hx).2 (mem_outN.mpr h)
  have hnxv : ¬ O.adj x v := fun h =>
    O.hfree 3 (by decide) le_rfl v ⟨w, hcrit.1, ⟨x, hwx, ⟨v, h, rfl⟩⟩⟩
  have hne_vx : v ≠ x := fun h => isQFree_asym (by decide) O.hfree hcrit.1 (h ▸ hwx)
  exact ⟨x, hwx, ⟨hne_vx, hnvx, hnxv⟩⟩

/-- **Razborov Claim 5.3:** If `u → v` and `v → w` are critical arcs in a
    `LeastLiteralCHCounterexample 3 r n` avoiding the three forbidden subgraphs, then `u ⊥ w`. -/
lemma razborov_claim_5_3 {r n : ℕ} (O : LeastLiteralCHCounterexample 3 r n)
    (hno : ¬ HasRazborovForbidden O.adj)
    {u v w : Fin n} (huv : IsCriticalArc O.adj u v) (hvw : IsCriticalArc O.adj v w) :
    NonAdj O.adj u w := by
  have hnoTC : ¬ HasInducedTwistedCircle O.adj := fun h => hno (Or.inl h)
  have hnoIn : ¬ HasInducedInPendant O.adj := fun h => hno (Or.inr (Or.inl h))
  have hnoOut : ¬ HasInducedOutPendant O.adj := fun h => hno (Or.inr (Or.inr h))
  have hnwu : ¬ O.adj w u := fun h =>
    O.hfree 3 (by decide) le_rfl u ⟨v, huv.1, ⟨w, hvw.1, ⟨u, h, rfl⟩⟩⟩
  have hne_uw : u ≠ w := fun h => isQFree_asym (by decide) O.hfree huv.1 (h ▸ hvw.1)
  refine ⟨hne_uw, ?_, hnwu⟩
  intro huw
  obtain ⟨x, hvx, hux⟩ := razborov_claim_5_2 O huv
  -- `w` and `x` cannot be independent (else `(u, v, w, x)` is an Out-Pendant), and `¬(x → w)` by 5.1.
  have hwx : O.adj w x := by
    have hxw : ¬ O.adj x w := fun h =>
      razborov_claim_5_1 O.hfree hnoTC hnoIn huv w x ⟨huw, hvw.1, hvx, h, hux⟩
    have hne_wx : w ≠ x := fun h => hux.2.1 (h ▸ huw)
    by_contra hnwx
    exact hnoOut ⟨u, v, w, x, huv.1, hvw.1, huw, hvx, hux.symm, ⟨hne_wx.symm, hxw, hnwx⟩⟩
  -- Show `|O_v ∩ O_x| < |O_v ∩ O_w|`, contradicting criticality of `v → w`!
  have hsub : outN O.adj v ∩ outN O.adj x ⊆ (outN O.adj v ∩ outN O.adj w).erase x := by
    intro z hz
    have hvz : O.adj v z := mem_outN.mp (Finset.mem_inter.mp hz).1
    have hxz : O.adj x z := mem_outN.mp (Finset.mem_inter.mp hz).2
    have hzx_ne : z ≠ x := fun h => isQFree_irrefl (by decide) O.hfree x (h ▸ hxz)
    have hzu : ¬ O.adj z u := fun h =>
      O.hfree 3 (by decide) le_rfl u ⟨v, huv.1, ⟨z, hvz, ⟨u, h, rfl⟩⟩⟩
    have huz : ¬ O.adj u z := fun h =>
      razborov_claim_5_1 O.hfree hnoTC hnoIn huv z x ⟨h, hvz, hvx, hxz, hux⟩
    have hne_uz : u ≠ z := fun h => isQFree_asym (by decide) O.hfree huv.1 (h ▸ hvz)
    have huz_na : NonAdj O.adj u z := ⟨hne_uz, huz, hzu⟩
    have hwz : O.adj w z := by
      have hzw : ¬ O.adj z w := fun h =>
        O.hfree 3 (by decide) le_rfl w ⟨x, hwx, ⟨z, hxz, ⟨w, h, rfl⟩⟩⟩
      have hne_wz : w ≠ z := fun h => huz (h ▸ huw)
      by_contra hnwz
      exact hnoOut ⟨u, v, w, z, huv.1, hvw.1, huw, hvz, huz_na.symm, ⟨hne_wz.symm, hzw, hnwz⟩⟩
    exact Finset.mem_erase.mpr ⟨hzx_ne, Finset.mem_inter.mpr ⟨mem_outN.mpr hvz, mem_outN.mpr hwz⟩⟩
  have hx_mem : x ∈ outN O.adj v ∩ outN O.adj w :=
    Finset.mem_inter.mpr ⟨mem_outN.mpr hvx, mem_outN.mpr hwx⟩
  have hlt : (outN O.adj v ∩ outN O.adj x).card < (outN O.adj v ∩ outN O.adj w).card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_of_mem hx_mem
    have hpos : 0 < (outN O.adj v ∩ outN O.adj w).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
    omega
  have hge := hvw.2 x (mem_outN.mpr hvx)
  omega

/-- **Razborov Claim 5.4:** If `u → v` and `v → w` are critical arcs avoiding the forbidden
    subgraphs, then `outN O.adj u ∩ outN O.adj w = ∅`. -/
lemma razborov_claim_5_4 {r n : ℕ} (O : LeastLiteralCHCounterexample 3 r n)
    (hno : ¬ HasRazborovForbidden O.adj)
    {u v w : Fin n} (huv : IsCriticalArc O.adj u v) (hvw : IsCriticalArc O.adj v w) :
    ∀ x : Fin n, ¬ (O.adj u x ∧ O.adj w x) := by
  have hnoTC : ¬ HasInducedTwistedCircle O.adj := fun h => hno (Or.inl h)
  have hnoIn : ¬ HasInducedInPendant O.adj := fun h => hno (Or.inr (Or.inl h))
  have huw : NonAdj O.adj u w := razborov_claim_5_3 O hno huv hvw
  intro x ⟨hux, hwx⟩
  have hxv : ¬ O.adj x v := fun h =>
    O.hfree 3 (by decide) le_rfl v ⟨w, hvw.1, ⟨x, hwx, ⟨v, h, rfl⟩⟩⟩
  have hvx : ¬ O.adj v x := fun h =>
    razborov_claim_5_1 O.hfree hnoTC hnoIn huv x w ⟨hux, h, hvw.1, hwx, huw⟩
  have hne_vx : v ≠ x := fun h => isQFree_asym (by decide) O.hfree hvw.1 (h ▸ hwx)
  exact hnoTC ⟨u, v, w, x, huv.1, hvw.1, hux, hwx, huw, ⟨hne_vx, hvx, hxv⟩⟩

/-- **Razborov Claim 5.5:** If `u → v` and `v → w` are critical arcs avoiding the forbidden
    subgraphs, then `3 * |O_u ∩ O_v| < |O_u ∩ I_w|`. -/
lemma razborov_claim_5_5 {r n : ℕ} (O : LeastLiteralCHCounterexample 3 r n)
    (hno : ¬ HasRazborovForbidden O.adj)
    {u v w : Fin n} (huv : IsCriticalArc O.adj u v) (hvw : IsCriticalArc O.adj v w) :
    3 * (outN O.adj u ∩ outN O.adj v).card < (outN O.adj u ∩ inN O.adj w).card := by
  have hnoOut : ¬ HasInducedOutPendant O.adj := fun h => hno (Or.inr (Or.inr h))
  have huw : NonAdj O.adj u w := razborov_claim_5_3 O hno huv hvw
  have h54 := razborov_claim_5_4 O hno huv hvw
  let U : Finset (Fin n) := outN O.adj u ∩ inN O.adj w
  have hUne : U.Nonempty := ⟨v, Finset.mem_inter.mpr ⟨mem_outN.mpr huv.1, mem_inN.mpr hvw.1⟩⟩
  have hUlt : U.card < n := by
    have hsub : U ⊆ Finset.univ.erase u := by
      intro x hx
      exact Finset.mem_erase.mpr
        ⟨fun h => isQFree_irrefl (by decide) O.hfree u
            (by subst h; exact mem_outN.mp (Finset.mem_inter.mp hx).1),
          Finset.mem_univ x⟩
    have h1 := Finset.card_le_card hsub
    have h2 : (Finset.univ.erase u : Finset (Fin n)).card = n - 1 := by simp
    have := O.hn
    omega
  obtain ⟨v', hv'U, hv'_lt⟩ := O.hchild_fwd O.adj O.hfree U hUne hUlt
  have hv'u : O.adj u v' := mem_outN.mp (Finset.mem_inter.mp hv'U).1
  have hv'w : O.adj v' w := mem_inN.mp (Finset.mem_inter.mp hv'U).2
  -- Show `outN u ∩ outN v' ⊆ outN v' ∩ U`!
  have hsub : outN O.adj u ∩ outN O.adj v' ⊆ outN O.adj v' ∩ U := by
    intro x hx
    have hux : O.adj u x := mem_outN.mp (Finset.mem_inter.mp hx).1
    have hv'x : O.adj v' x := mem_outN.mp (Finset.mem_inter.mp hx).2
    have hxw : O.adj x w := by
      have hwx : ¬ O.adj w x := fun h => h54 x ⟨hux, h⟩
      have hne_xw : x ≠ w := fun h => huw.2.1 (h ▸ hux)
      by_contra hnxw
      exact hnoOut ⟨u, v', x, w, hv'u, hv'x, hux, hv'w, huw.symm, ⟨hne_xw.symm, hwx, hnxw⟩⟩
    exact Finset.mem_inter.mpr ⟨mem_outN.mpr hv'x,
      Finset.mem_inter.mpr ⟨mem_outN.mpr hux, mem_inN.mpr hxw⟩⟩
  have hle1 : (outN O.adj u ∩ outN O.adj v).card ≤ (outN O.adj u ∩ outN O.adj v').card :=
    huv.2 v' (mem_outN.mpr hv'u)
  have hle2 : (outN O.adj u ∩ outN O.adj v').card ≤ (outN O.adj v' ∩ U).card :=
    Finset.card_le_card hsub
  change 3 * (outN O.adj u ∩ outN O.adj v).card < U.card
  omega

/-- Razborov's telescoping arc potential `Φ(a, b) = |O_a ∩ O_b| + |I_b \ (O_a ∪ {a})|`. -/
def razPhi {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (a b : V) : ℤ :=
  ((outN D a ∩ outN D b).card : ℤ) + ((inN D b \ (outN D a ∪ {a})).card : ℤ)

/-- **Razborov Claim 5.6 Pointwise Core (Exact Integer Form, Zero Density Rescaling!):**
    For any 3-free `D` on `Fin n` avoiding `Twisted Circle` and any 2-path `u → v → w` with
    `u ⊥ w` and `3 * |O_u ∩ O_v| < |O_u ∩ I_w|`, we have
    `|O_u| + |O_v| + |O_w| + Φ(u, v) - Φ(v, w) ≤ n - 1`. -/
lemma razborov_claim_5_6_core {n : ℕ} {D : Fin n → Fin n → Prop} [DecidableRel D]
    (hfree : IsQFree D 3) (hnoTC : ¬ HasInducedTwistedCircle D)
    {u v w : Fin n} (huv : D u v) (hvw : D v w) (huw : NonAdj D u w)
    (h55 : 3 * (outN D u ∩ outN D v).card < (outN D u ∩ inN D w).card) :
    ((outN D u).card : ℤ) + ((outN D v).card : ℤ) + ((outN D w).card : ℤ) +
      razPhi D u v - razPhi D v w ≤ (n : ℤ) - 1 := by
  let ind (S : Finset (Fin n)) (x : Fin n) : ℤ := if x ∈ S then 1 else 0
  let L (x : Fin n) : ℤ :=
    ind (outN D u) x + ind (outN D v) x + ind (outN D w) x +
    ind (inN D v \ (outN D u ∪ {u})) x - 2 * ind (outN D u ∩ outN D v) x -
    ind (outN D v ∩ outN D w) x - ind (inN D w \ (outN D v ∪ {v})) x +
    ind (outN D u ∩ inN D w) x
  have hsum_ind : ∀ S : Finset (Fin n), ∑ x : Fin n, ind S x = (S.card : ℤ) := fun S => by
    simp [ind]
  have hL_sum : ∑ x : Fin n, L x =
      ((outN D u).card : ℤ) + ((outN D v).card : ℤ) + ((outN D w).card : ℤ) +
      razPhi D u v - razPhi D v w +
      (((outN D u ∩ inN D w).card : ℤ) - 3 * ((outN D u ∩ outN D v).card : ℤ)) := by
    unfold L razPhi
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_ind]
    ring
  have hne_uv : u ≠ v := fun h => isQFree_irrefl (by decide) hfree u (h ▸ huv)
  have hne_vw : v ≠ w := fun h => isQFree_irrefl (by decide) hfree v (h ▸ hvw)
  have hne_uw : u ≠ w := huw.1
  have hnot_uu : ¬ D u u := isQFree_irrefl (by decide) hfree u
  have hnot_vv : ¬ D v v := isQFree_irrefl (by decide) hfree v
  have hnot_ww : ¬ D w w := isQFree_irrefl (by decide) hfree w
  have hnot_vu : ¬ D v u := fun h => isQFree_asym (by decide) hfree huv h
  have hnot_wv : ¬ D w v := fun h => isQFree_asym (by decide) hfree hvw h
  have hLu : L u = 0 := by
    simp [L, ind, mem_outN, mem_inN, hnot_uu, hnot_vu, huw.2.2, huw.2.1, huv]
  have hLv : L v = 2 := by
    simp [L, ind, mem_outN, mem_inN, huv, hvw, hnot_vv, hnot_wv]
  have hLw : L w = 1 := by
    simp [L, ind, mem_outN, mem_inN, hvw, hnot_ww, hnot_wv, huw.2.1]
  have hLx : ∀ x : Fin n, x ≠ u → x ≠ v → x ≠ w → L x ≤ 1 := by
    intro x hxu hxv hxw
    -- Clean 4-case split following Razborov p. 14 (no 32-way branch blowup!):
    have hi_le1 : ∀ S : Finset (Fin n), ind S x ≤ 1 := fun S => by dsimp [ind]; split_ifs <;> omega
    have hi_nn : ∀ S : Finset (Fin n), 0 ≤ ind S x := fun S => by dsimp [ind]; split_ifs <;> omega
    by_cases h1 : x ∈ inN D v \ (outN D u ∪ {u})
    · -- `x → v`, `¬(u → x)` ⇒ `x ∉ O_u, x ∉ O_v, x ∉ O_w, x ∉ O_u ∩ I_w`!
      have hxv_a : D x v := mem_inN.mp (Finset.mem_sdiff.mp h1).1
      have hnux : ¬ D u x := fun h => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ (mem_outN.mpr h))
      have hnvx : ¬ D v x := fun h => isQFree_asym (by decide) hfree hxv_a h
      have hnwx : ¬ D w x := fun h => hfree 3 (by decide) le_rfl v ⟨w, hvw, ⟨x, h, ⟨v, hxv_a, rfl⟩⟩⟩
      have h0u : ind (outN D u) x = 0 := by simp [ind, mem_outN, hnux]
      have h0v : ind (outN D v) x = 0 := by simp [ind, mem_outN, hnvx]
      have h0w : ind (outN D w) x = 0 := by simp [ind, mem_outN, hnwx]
      have h0uw : ind (outN D u ∩ inN D w) x = 0 := by simp [ind, mem_outN, hnux]
      dsimp only [L]
      linarith [hi_le1 (inN D v \ (outN D u ∪ {u})), hi_nn (outN D u ∩ outN D v),
        hi_nn (outN D v ∩ outN D w), hi_nn (inN D w \ (outN D v ∪ {v}))]
    · have h0_iv : ind (inN D v \ (outN D u ∪ {u})) x = 0 :=
        ite_eq_right_iff.mpr (fun h => absurd h h1)
      by_cases h2 : x ∈ outN D u ∩ inN D w
      · -- `u → x → w`: so `x ∉ O_w`!
        have hux : D u x := mem_outN.mp (Finset.mem_inter.mp h2).1
        have hxw_a : D x w := mem_inN.mp (Finset.mem_inter.mp h2).2
        have hnwx : ¬ D w x := fun h => isQFree_asym (by decide) hfree hxw_a h
        have h0w : ind (outN D w) x = 0 := by simp [ind, mem_outN, hnwx]
        by_cases hvx : D v x
        · have h1uv : ind (outN D u ∩ outN D v) x = 1 := by simp [ind, mem_outN, hux, hvx]
          dsimp only [L]
          linarith [hi_le1 (outN D u), hi_le1 (outN D v), hi_le1 (outN D u ∩ inN D w),
            hi_nn (outN D v ∩ outN D w), hi_nn (inN D w \ (outN D v ∪ {v}))]
        · have h0v : ind (outN D v) x = 0 := by simp [ind, mem_outN, hvx]
          have h1iw : ind (inN D w \ (outN D v ∪ {v})) x = 1 := by
            simp [ind, mem_inN, mem_outN, hxw_a, hvx, hxv]
          dsimp only [L]
          linarith [hi_le1 (outN D u), hi_le1 (outN D u ∩ inN D w),
            hi_nn (outN D u ∩ outN D v), hi_nn (outN D v ∩ outN D w)]
      · have h0_p3 : ind (outN D u ∩ inN D w) x = 0 := by simp [ind, h2]
        by_cases hux : D u x
        · by_cases hvx : D v x
          · have h1uv : ind (outN D u ∩ outN D v) x = 1 := by simp [ind, mem_outN, hux, hvx]
            dsimp only [L]
            linarith [hi_le1 (outN D u), hi_le1 (outN D v), hi_le1 (outN D w),
              hi_nn (outN D v ∩ outN D w), hi_nn (inN D w \ (outN D v ∪ {v}))]
          · have h0v : ind (outN D v) x = 0 := by simp [ind, mem_outN, hvx]
            by_cases hwx : D w x
            · -- `u → x`, `w → x`, `¬(v → x)`: 3-free gives `¬(x → v)` ⇒ Twisted Circle!
              exfalso
              have hnxv : ¬ D x v := fun h => hfree 3 (by decide) le_rfl v ⟨w, hvw, ⟨x, hwx, ⟨v, h, rfl⟩⟩⟩
              exact hnoTC ⟨u, v, w, x, huv, hvw, hux, hwx, huw, ⟨hxv.symm, hvx, hnxv⟩⟩
            · have h0w : ind (outN D w) x = 0 := by simp [ind, mem_outN, hwx]
              dsimp only [L]
              linarith [hi_le1 (outN D u), hi_nn (outN D u ∩ outN D v),
                hi_nn (outN D v ∩ outN D w), hi_nn (inN D w \ (outN D v ∪ {v}))]
        · have h0u : ind (outN D u) x = 0 := by simp [ind, mem_outN, hux]
          by_cases hvx : D v x
          · by_cases hwx : D w x
            · have h1vw : ind (outN D v ∩ outN D w) x = 1 := by simp [ind, mem_outN, hvx, hwx]
              dsimp only [L]
              linarith [hi_le1 (outN D v), hi_le1 (outN D w),
                hi_nn (outN D u ∩ outN D v), hi_nn (inN D w \ (outN D v ∪ {v}))]
            · have h0w : ind (outN D w) x = 0 := by simp [ind, mem_outN, hwx]
              dsimp only [L]
              linarith [hi_le1 (outN D v), hi_nn (outN D u ∩ outN D v),
                hi_nn (outN D v ∩ outN D w), hi_nn (inN D w \ (outN D v ∪ {v}))]
          · have h0v : ind (outN D v) x = 0 := by simp [ind, mem_outN, hvx]
            dsimp only [L]
            linarith [hi_le1 (outN D w), hi_nn (outN D u ∩ outN D v),
              hi_nn (outN D v ∩ outN D w), hi_nn (inN D w \ (outN D v ∪ {v}))]
  let T : Finset (Fin n) := {u, v, w}
  have h1 : u ∉ ({v, w} : Finset (Fin n)) := by simp [hne_uv, hne_uw]
  have h2 : v ∉ ({w} : Finset (Fin n)) := by simp [hne_vw]
  have hT_sum : ∑ x ∈ T, L x = 3 := by
    simp only [T, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, hLu, hLv, hLw]
    norm_num
  have hT_card : T.card = 3 := by simp [T, h1, h2]
  have hrest_le : ∑ x ∈ Tᶜ, L x ≤ (Tᶜ.card : ℤ) := by
    calc ∑ x ∈ Tᶜ, L x ≤ ∑ _x ∈ Tᶜ, (1 : ℤ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hnotT : x ∉ T := Finset.mem_compl.mp hx
          simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotT
          exact hLx x hnotT.1 hnotT.2.1 hnotT.2.2
      _ = (Tᶜ.card : ℤ) := by simp
  have htot_le : ∑ x : Fin n, L x ≤ (n : ℤ) := by
    rw [← Finset.sum_add_sum_compl T L, hT_sum]
    have hcard_tot : T.card + Tᶜ.card = n := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega
  have h55_int : 3 * ((outN D u ∩ outN D v).card : ℤ) + 1 ≤
      ((outN D u ∩ inN D w).card : ℤ) := by omega
  linarith

/-- **Razborov Claim 5.6 (Exact Integer Form — Zero Density Rescaling!):**
    If `u → v` and `v → w` are critical arcs avoiding the three forbidden subgraphs, then
    `|O_u| + |O_v| + |O_w| + Φ(u, v) - Φ(v, w) ≤ n - 1`. -/
lemma razborov_claim_5_6 {r n : ℕ} (O : LeastLiteralCHCounterexample 3 r n)
    (hno : ¬ HasRazborovForbidden O.adj)
    {u v w : Fin n} (huv : IsCriticalArc O.adj u v) (hvw : IsCriticalArc O.adj v w) :
    ((outN O.adj u).card : ℤ) + ((outN O.adj v).card : ℤ) + ((outN O.adj w).card : ℤ) +
      razPhi O.adj u v - razPhi O.adj v w ≤ (n : ℤ) - 1 :=
  razborov_claim_5_6_core O.hfree (fun h => hno (Or.inl h)) huv.1 hvw.1
    (razborov_claim_5_3 O hno huv hvw) (razborov_claim_5_5 O hno huv hvw)

/-- Helper: every function `f : Fin n → Fin n` on a nonempty `Fin n` admits a directed cycle
    `c : Fin l → Fin n` (`1 ≤ l`) with `∀ i, f (c i) = c (i + 1)`. -/
lemma exists_cycle_of_fn {n : ℕ} (hn : 0 < n) (f : Fin n → Fin n) :
    ∃ l : ℕ, ∃ _ : NeZero l, ∃ c : Fin l → Fin n, ∀ i : Fin l, f (c i) = c (i + 1) := by
  let x0 : Fin n := ⟨0, hn⟩
  let seq : ℕ → Fin n := fun k => f^[k] x0
  have hnotinj : ¬ Function.Injective (fun k : Fin (n + 1) => seq k.1) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
  -- WLOG `a < b`:
  obtain ⟨p, q, hpq_lt, hpq_eq⟩ : ∃ p q : ℕ, p < q ∧ seq p = seq q := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with h | h
    · exact ⟨a.1, b.1, h, hab_eq⟩
    · exact ⟨b.1, a.1, h, hab_eq.symm⟩
  let l : ℕ := q - p
  have hl_pos : 0 < l := by omega
  let _ : NeZero l := ⟨by omega⟩
  let c : Fin l → Fin n := fun i => seq (p + i.1)
  refine ⟨l, ⟨by omega⟩, c, fun i => ?_⟩
  have hstep : f (seq (p + i.1)) = seq (p + i.1 + 1) := by
    dsimp only [seq]
    rw [show p + i.1 + 1 = (p + i.1) + 1 from rfl, Function.iterate_succ_apply']
  have hval_add : (i + 1 : Fin l).1 = (i.1 + 1) % l := by
    rw [Fin.val_add, Fin.val_one']
    simp [Nat.add_mod]
  by_cases hlast : i.1 + 1 < l
  · have hi1 : (i + 1 : Fin l).1 = i.1 + 1 := by
      rw [hval_add, Nat.mod_eq_of_lt hlast]
    dsimp only [c]
    rw [hi1, hstep, add_assoc]
  · have hi_last : i.1 + 1 = l := by omega
    have hi1 : (i + 1 : Fin l).1 = 0 := by
      rw [hval_add, hi_last, Nat.mod_self]
    dsimp only [c]
    rw [hi1, hstep, show p + i.1 + 1 = q by omega, ← hpq_eq, add_zero]

/-- **RAZBOROV THEOREM 3.1 (`arXiv:1107.2247`, UNCONDITIONAL IN `CH(q = 3)` CAPSTONE):**
    Every `LeastLiteralCHCounterexample 3 r n` MUST contain an induced `Twisted Circle`,
    `In-Pendant`, or `Out-Pendant`. -/
theorem exists_razborov_forbidden_of_least3 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 3 r n) :
    HasRazborovForbidden O.adj := by
  by_contra hno
  let next : Fin n → Fin n := fun u => Classical.choose (exists_criticalArc_of_least3 O u)
  have hnext : ∀ u : Fin n, IsCriticalArc O.adj u (next u) :=
    fun u => Classical.choose_spec (exists_criticalArc_of_least3 O u)
  obtain ⟨l, hl_nz, c, hc⟩ := exists_cycle_of_fn O.hn next
  have hcrit_c : ∀ i : Fin l, IsCriticalArc O.adj (c i) (c (i + 1)) := fun i => by
    rw [← hc i]; exact hnext (c i)
  have hstep : ∀ i : Fin l,
      ((outN O.adj (c i)).card : ℤ) + ((outN O.adj (c (i + 1))).card : ℤ) +
      ((outN O.adj (c (i + 2))).card : ℤ) +
      razPhi O.adj (c i) (c (i + 1)) - razPhi O.adj (c (i + 1)) (c (i + 2)) ≤ (n : ℤ) - 1 := by
    intro i
    have h1 := hcrit_c i
    have h2 := hcrit_c (i + 1)
    rw [fin_add_one_add_one] at h2
    exact razborov_claim_5_6 O hno h1 h2
  have hsum_le : ∑ i : Fin l,
      (((outN O.adj (c i)).card : ℤ) + ((outN O.adj (c (i + 1))).card : ℤ) +
      ((outN O.adj (c (i + 2))).card : ℤ) +
      razPhi O.adj (c i) (c (i + 1)) - razPhi O.adj (c (i + 1)) (c (i + 2))) ≤
      ∑ _i : Fin l, ((n : ℤ) - 1) :=
    Finset.sum_le_sum fun i _ => hstep i
  have hshift : ∀ f : Fin l → ℤ, ∑ i : Fin l, f (i + 1) = ∑ i : Fin l, f i := fun f =>
    Equiv.sum_comp (Equiv.addRight (1 : Fin l)) f
  have hshift2 : ∀ f : Fin l → ℤ, ∑ i : Fin l, f (i + 2) = ∑ i : Fin l, f i := fun f =>
    Equiv.sum_comp (Equiv.addRight (2 : Fin l)) f
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have hs1 := hshift (fun i => ((outN O.adj (c i)).card : ℤ))
  have hs2 := hshift2 (fun i => ((outN O.adj (c i)).card : ℤ))
  have hs3 : ∑ i : Fin l, razPhi O.adj (c (i + 1)) (c (i + 2)) =
      ∑ i : Fin l, razPhi O.adj (c i) (c (i + 1)) := by
    convert hshift (fun i => razPhi O.adj (c i) (c (i + 1))) using 2 with i
    rw [fin_add_one_add_one]
  rw [hs1, hs2, hs3] at hsum_le
  have hdeg_sum : (l : ℤ) * (n : ℤ) ≤ 3 * ∑ i : Fin l, ((outN O.adj (c i)).card : ℤ) := by
    rw [Finset.mul_sum]
    calc (l : ℤ) * (n : ℤ) = ∑ _i : Fin l, (n : ℤ) := by simp
      _ ≤ ∑ i : Fin l, 3 * ((outN O.adj (c i)).card : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := O.hnq; have h2 := O.hdeg (c i); omega
  have hl_pos : (0 : ℤ) < (l : ℤ) := by
    have := NeZero.pos l
    exact_mod_cast this
  nlinarith

/-- **Literal `CH(3)` for All Digraphs Avoiding Razborov's Three Forbidden Induced Subgraphs:**
    If a loopless digraph `G` on `n > 0` vertices with minimum outdegree `r > 0`, `n ≤ 3 * r`,
    avoids induced `Twisted Circle`, `In-Pendant`, and `Out-Pendant` on every subgraph of
    `chAdj G n`? More directly: any 3-free digraph avoiding all three induced subgraphs has
    a vertex of outdegree `< n / 3` (`3 * |outN D v| < n`)! -/
theorem ch3_of_not_hasRazborovForbidden :
    ∀ n : ℕ, 0 < n → ∀ (D : Fin n → Fin n → Prop) [DecidableRel D],
      IsQFree D 3 → ¬ HasRazborovForbidden D →
      ∃ v : Fin n, 3 * (outN D v).card < n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn D _ hfree hno
    by_contra hall
    push Not at hall
    have hdeg_all : ∀ v : Fin n, (n + 2) / 3 ≤ (outN D v).card := fun v => by
      have := hall v; omega
    let r : ℕ := (n + 2) / 3
    have hr_pos : 0 < r := by omega
    have hnr : n ≤ 3 * r := by omega
    -- Every proper induced subgraph also avoids `HasRazborovForbidden`, hence obeys `CH(3)` by `ih`!
    have hchild_ind : ∀ S : Finset (Fin n), S.Nonempty → S.card < n →
        ∃ x ∈ S, 3 * (outN D x ∩ S).card < S.card := by
      intro S hSne hSlt
      let m := S.card
      let e : Fin m ≃ {x : Fin n // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let D' : Fin m → Fin m → Prop := fun a b => D (e a).1 (e b).1
      have hfree' : IsQFree D' 3 := by
        simpa [D'] using isQFree_transport e.symm (isQFree_subtype hfree (· ∈ S))
      have hno' : ¬ HasRazborovForbidden D' := by
        intro hforb
        apply hno
        rcases hforb with ⟨u, v, w, x, h1, h2, h3, h4, h5, h6⟩ |
          ⟨a, b, c, y, h1, h2, h3, h4, h5, h6⟩ | ⟨a, b, c, y, h1, h2, h3, h4, h5, h6⟩
        · exact Or.inl ⟨(e u).1, (e v).1, (e w).1, (e x).1, h1, h2, h3, h4,
            ⟨fun h => h5.1 (e.injective (Subtype.ext h)), h5.2.1, h5.2.2⟩,
            ⟨fun h => h6.1 (e.injective (Subtype.ext h)), h6.2.1, h6.2.2⟩⟩
        · exact Or.inr (Or.inl ⟨(e a).1, (e b).1, (e c).1, (e y).1, h1, h2, h3, h4,
            ⟨fun h => h5.1 (e.injective (Subtype.ext h)), h5.2.1, h5.2.2⟩,
            ⟨fun h => h6.1 (e.injective (Subtype.ext h)), h6.2.1, h6.2.2⟩⟩)
        · exact Or.inr (Or.inr ⟨(e a).1, (e b).1, (e c).1, (e y).1, h1, h2, h3, h4,
            ⟨fun h => h5.1 (e.injective (Subtype.ext h)), h5.2.1, h5.2.2⟩,
            ⟨fun h => h6.1 (e.injective (Subtype.ext h)), h6.2.1, h6.2.2⟩⟩)
      obtain ⟨a, ha⟩ := ih m hSlt hSne.card_pos D' hfree' hno'
      have hcard_eq : (outN D' a).card = (outN D (e a).1 ∩ S).card := by
        have himg : (outN D' a).image (fun b : Fin m => (e b).1) = outN D (e a).1 ∩ S := by
          ext y
          simp only [Finset.mem_image, mem_outN, Finset.mem_inter]
          constructor
          · rintro ⟨b, hab, rfl⟩; exact ⟨hab, (e b).2⟩
          · rintro ⟨hay, hyS⟩; exact ⟨e.symm ⟨y, hyS⟩, by simpa [D'] using hay, by simp⟩
        rw [← himg, Finset.card_image_of_injective _ (fun b1 b2 h => e.injective (Subtype.ext h))]
      rw [hcard_eq] at ha
      exact ⟨(e a).1, (e a).2, ha⟩
    -- Run the exact same critical-cycle contradiction directly on `(D, hchild_ind)`!
    have hcrit_ex : ∀ u : Fin n, ∃ v : Fin n, IsCriticalArc D u v := fun u => by
      have hne : (outN D u).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hr_pos (hdeg_all u))
      obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (outN D u)
        (fun v => (outN D u ∩ outN D v).card) hne
      exact ⟨v, mem_outN.mp hv, hmin⟩
    have hnoTC : ¬ HasInducedTwistedCircle D := fun h => hno (Or.inl h)
    have hnoIn : ¬ HasInducedInPendant D := fun h => hno (Or.inr (Or.inl h))
    have hnoOut : ¬ HasInducedOutPendant D := fun h => hno (Or.inr (Or.inr h))
    have hc52 : ∀ {v w : Fin n}, IsCriticalArc D v w → ∃ x, D w x ∧ NonAdj D v x := by
      intro v w hcrit
      have hne : (outN D v).Nonempty := ⟨w, mem_outN.mpr hcrit.1⟩
      have hlt_n : (outN D v).card < n := by
        have hsub : outN D v ⊆ Finset.univ.erase v := fun y hy => Finset.mem_erase.mpr
          ⟨fun h => isQFree_irrefl (by decide) hfree v (by subst h; exact mem_outN.mp hy),
            Finset.mem_univ y⟩
        have h1 := Finset.card_le_card hsub
        have h2 : (Finset.univ.erase v : Finset (Fin n)).card = n - 1 := by simp
        omega
      obtain ⟨w', hw'O, hw'_lt⟩ := hchild_ind (outN D v) hne hlt_n
      have hle_min := hcrit.2 w' hw'O
      rw [Finset.inter_comm] at hw'_lt
      have hlt_w : (outN D v ∩ outN D w).card < (outN D w).card := by
        have := hall w; omega
      have hsdiff_ne : (outN D w \ outN D v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : outN D w ⊆ outN D v ∩ outN D w := fun x hx =>
          Finset.mem_inter.mpr ⟨by
            by_contra hnot
            have : x ∈ outN D w \ outN D v := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
            rw [hemp] at this; exact Finset.notMem_empty x this, hx⟩
        have := Finset.card_le_card hsub; omega
      obtain ⟨x, hx⟩ := hsdiff_ne
      have hwx : D w x := mem_outN.mp (Finset.mem_sdiff.mp hx).1
      have hnvx : ¬ D v x := fun h => (Finset.mem_sdiff.mp hx).2 (mem_outN.mpr h)
      have hnxv : ¬ D x v := fun h => hfree 3 (by decide) le_rfl v ⟨w, hcrit.1, ⟨x, hwx, ⟨v, h, rfl⟩⟩⟩
      have hne_vx : v ≠ x := fun h => isQFree_asym (by decide) hfree hcrit.1 (h ▸ hwx)
      exact ⟨x, hwx, ⟨hne_vx, hnvx, hnxv⟩⟩
    have hc53 : ∀ {u v w : Fin n}, IsCriticalArc D u v → IsCriticalArc D v w → NonAdj D u w := by
      intro u v w huv hvw
      have hnwu : ¬ D w u := fun h => hfree 3 (by decide) le_rfl u ⟨v, huv.1, ⟨w, hvw.1, ⟨u, h, rfl⟩⟩⟩
      have hne_uw : u ≠ w := fun h => isQFree_asym (by decide) hfree huv.1 (h ▸ hvw.1)
      refine ⟨hne_uw, ?_, hnwu⟩
      intro huw
      obtain ⟨x, hvx, hux⟩ := hc52 huv
      have hwx : D w x := by
        have hxw : ¬ D x w := fun h =>
          razborov_claim_5_1 hfree hnoTC hnoIn huv w x ⟨huw, hvw.1, hvx, h, hux⟩
        have hne_wx : w ≠ x := fun h => hux.2.1 (h ▸ huw)
        by_contra hnwx
        exact hnoOut ⟨u, v, w, x, huv.1, hvw.1, huw, hvx, hux.symm, ⟨hne_wx.symm, hxw, hnwx⟩⟩
      have hsub : outN D v ∩ outN D x ⊆ (outN D v ∩ outN D w).erase x := by
        intro z hz
        have hvz : D v z := mem_outN.mp (Finset.mem_inter.mp hz).1
        have hxz : D x z := mem_outN.mp (Finset.mem_inter.mp hz).2
        have hzx_ne : z ≠ x := fun h => isQFree_irrefl (by decide) hfree x (h ▸ hxz)
        have hzu : ¬ D z u := fun h => hfree 3 (by decide) le_rfl u ⟨v, huv.1, ⟨z, hvz, ⟨u, h, rfl⟩⟩⟩
        have huz : ¬ D u z := fun h =>
          razborov_claim_5_1 hfree hnoTC hnoIn huv z x ⟨h, hvz, hvx, hxz, hux⟩
        have hne_uz : u ≠ z := fun h => isQFree_asym (by decide) hfree huv.1 (h ▸ hvz)
        have hwz : D w z := by
          have hzw : ¬ D z w := fun h => hfree 3 (by decide) le_rfl w ⟨x, hwx, ⟨z, hxz, ⟨w, h, rfl⟩⟩⟩
          have hne_wz : w ≠ z := fun h => huz (h ▸ huw)
          by_contra hnwz
          exact hnoOut ⟨u, v, w, z, huv.1, hvw.1, huw, hvz, ⟨hne_uz.symm, hzu, huz⟩,
            ⟨hne_wz.symm, hzw, hnwz⟩⟩
        exact Finset.mem_erase.mpr ⟨hzx_ne, Finset.mem_inter.mpr ⟨mem_outN.mpr hvz, mem_outN.mpr hwz⟩⟩
      have hx_mem : x ∈ outN D v ∩ outN D w := Finset.mem_inter.mpr ⟨mem_outN.mpr hvx, mem_outN.mpr hwx⟩
      have hlt : (outN D v ∩ outN D x).card < (outN D v ∩ outN D w).card := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_of_mem hx_mem
        have hpos : 0 < (outN D v ∩ outN D w).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
        omega
      have hge := hvw.2 x (mem_outN.mpr hvx)
      omega
    have hc54 : ∀ {u v w : Fin n}, IsCriticalArc D u v → IsCriticalArc D v w →
        ∀ x, ¬ (D u x ∧ D w x) := by
      intro u v w huv hvw x ⟨hux, hwx⟩
      have huw := hc53 huv hvw
      have hxv : ¬ D x v := fun h => hfree 3 (by decide) le_rfl v ⟨w, hvw.1, ⟨x, hwx, ⟨v, h, rfl⟩⟩⟩
      have hvx : ¬ D v x := fun h =>
        razborov_claim_5_1 hfree hnoTC hnoIn huv x w ⟨hux, h, hvw.1, hwx, huw⟩
      have hne_vx : v ≠ x := fun h => isQFree_asym (by decide) hfree hvw.1 (h ▸ hwx)
      exact hnoTC ⟨u, v, w, x, huv.1, hvw.1, hux, hwx, huw, ⟨hne_vx, hvx, hxv⟩⟩
    have hc55 : ∀ {u v w : Fin n}, IsCriticalArc D u v → IsCriticalArc D v w →
        3 * (outN D u ∩ outN D v).card < (outN D u ∩ inN D w).card := by
      intro u v w huv hvw
      have huw := hc53 huv hvw
      let U := outN D u ∩ inN D w
      have hUne : U.Nonempty := ⟨v, Finset.mem_inter.mpr ⟨mem_outN.mpr huv.1, mem_inN.mpr hvw.1⟩⟩
      have hUlt : U.card < n := by
        have hsub : U ⊆ Finset.univ.erase u := fun x hx => Finset.mem_erase.mpr
          ⟨fun h => isQFree_irrefl (by decide) hfree u
              (by subst h; exact mem_outN.mp (Finset.mem_inter.mp hx).1),
            Finset.mem_univ x⟩
        have h1 := Finset.card_le_card hsub
        have h2 : (Finset.univ.erase u : Finset (Fin n)).card = n - 1 := by simp
        omega
      obtain ⟨v', hv'U, hv'_lt⟩ := hchild_ind U hUne hUlt
      have hv'u : D u v' := mem_outN.mp (Finset.mem_inter.mp hv'U).1
      have hv'w : D v' w := mem_inN.mp (Finset.mem_inter.mp hv'U).2
      have hsub : outN D u ∩ outN D v' ⊆ outN D v' ∩ U := by
        intro x hx
        have hux : D u x := mem_outN.mp (Finset.mem_inter.mp hx).1
        have hv'x : D v' x := mem_outN.mp (Finset.mem_inter.mp hx).2
        have hxw : D x w := by
          have hwx : ¬ D w x := fun h => hc54 huv hvw x ⟨hux, h⟩
          have hne_xw : x ≠ w := fun h => huw.2.1 (h ▸ hux)
          by_contra hnxw
          exact hnoOut ⟨u, v', x, w, hv'u, hv'x, hux, hv'w, huw.symm, ⟨hne_xw.symm, hwx, hnxw⟩⟩
        exact Finset.mem_inter.mpr ⟨mem_outN.mpr hv'x,
          Finset.mem_inter.mpr ⟨mem_outN.mpr hux, mem_inN.mpr hxw⟩⟩
      have hle1 := huv.2 v' (mem_outN.mpr hv'u)
      have hle2 := Finset.card_le_card hsub
      change 3 * (outN D u ∩ outN D v).card < U.card
      omega
    have hc56 : ∀ {u v w : Fin n}, IsCriticalArc D u v → IsCriticalArc D v w →
        ((outN D u).card : ℤ) + ((outN D v).card : ℤ) + ((outN D w).card : ℤ) +
          razPhi D u v - razPhi D v w ≤ (n : ℤ) - 1 := fun huv hvw =>
      razborov_claim_5_6_core hfree hnoTC huv.1 hvw.1 (hc53 huv hvw) (hc55 huv hvw)
    let next : Fin n → Fin n := fun u => Classical.choose (hcrit_ex u)
    have hnext : ∀ u, IsCriticalArc D u (next u) := fun u => Classical.choose_spec (hcrit_ex u)
    obtain ⟨l, hl_nz, c, hc⟩ := exists_cycle_of_fn hn next
    have hcrit_c : ∀ i : Fin l, IsCriticalArc D (c i) (c (i + 1)) := fun i => by
      rw [← hc i]; exact hnext (c i)
    have hstep : ∀ i : Fin l,
        ((outN D (c i)).card : ℤ) + ((outN D (c (i + 1))).card : ℤ) +
        ((outN D (c (i + 2))).card : ℤ) +
        razPhi D (c i) (c (i + 1)) - razPhi D (c (i + 1)) (c (i + 2)) ≤ (n : ℤ) - 1 := fun i => by
      have h1 := hcrit_c i
      have h2 := hcrit_c (i + 1)
      rw [fin_add_one_add_one] at h2
      exact hc56 h1 h2
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
    have hshift : ∀ f : Fin l → ℤ, ∑ i : Fin l, f (i + 1) = ∑ i : Fin l, f i := fun f =>
      Equiv.sum_comp (Equiv.addRight (1 : Fin l)) f
    have hshift2 : ∀ f : Fin l → ℤ, ∑ i : Fin l, f (i + 2) = ∑ i : Fin l, f i := fun f =>
      Equiv.sum_comp (Equiv.addRight (2 : Fin l)) f
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hs1 := hshift (fun i => ((outN D (c i)).card : ℤ))
    have hs2 := hshift2 (fun i => ((outN D (c i)).card : ℤ))
    have hs3 : ∑ i : Fin l, razPhi D (c (i + 1)) (c (i + 2)) =
        ∑ i : Fin l, razPhi D (c i) (c (i + 1)) := by
      convert hshift (fun i => razPhi D (c i) (c (i + 1))) using 2 with i
      rw [fin_add_one_add_one]
    rw [hs1, hs2, hs3] at hsum_le
    have hdeg_sum : (l : ℤ) * (n : ℤ) ≤ 3 * ∑ i : Fin l, ((outN D (c i)).card : ℤ) := by
      rw [Finset.mul_sum]
      calc (l : ℤ) * (n : ℤ) = ∑ _i : Fin l, (n : ℤ) := by simp
        _ ≤ ∑ i : Fin l, 3 * ((outN D (c i)).card : ℤ) := Finset.sum_le_sum fun i _ => by
            have := hall (c i); omega
    have hl_pos : (0 : ℤ) < (l : ℤ) := by exact_mod_cast NeZero.pos l
    nlinarith

/-- **Literal `CH(3)` Corollary of Razborov Theorem 3.1:**
    Every loopless digraph `G` on `n > 0` vertices with minimum outdegree `r > 0`, `n ≤ 3 * r`,
    avoiding Razborov's three 4-vertex induced subgraphs contains a directed cycle of length `≤ 3`. -/
theorem literal_CH3_of_razborov_forbidden_free {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (_hr : 0 < r) (hnr : n ≤ 3 * r)
    (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r)
    (hno : ¬ HasRazborovForbidden (chAdj G n)) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hnocyc
  have hfree := ch_noCycle_to_isQFree hloop hnocyc
  obtain ⟨v, hv⟩ := ch3_of_not_hasRazborovForbidden n hn (chAdj G n) hfree hno
  have hdeg := ch_minOutdeg_to_finset_card hmin v
  omega

/-- Extract a 2-path `u → z → v` between any non-adjacent pair in a maximal 3-free digraph. -/
lemma exists_twoPath_of_shortReturnComplete_nonAdj {V : Type*} {D : V → V → Prop}
    (hcomplete : ShortReturnComplete D 3) {u v : V} (hna : NonAdj D u v) :
    ∃ z : V, D u z ∧ D z v := by
  rcases hcomplete u v with hvu | ⟨k, hk, hwalk⟩
  · exact absurd hvu hna.2.2
  · match k with
    | 0 => exact absurd hwalk hna.1
    | 1 =>
      rcases hwalk with ⟨z, huz, hzv⟩
      exact absurd (hzv ▸ huz) hna.2.1
    | 2 =>
      rcases hwalk with ⟨z, huz, w, hzw, hwv⟩
      exact ⟨z, huz, hwv ▸ hzw⟩

/-- Transpose invariance of `ShortReturnComplete · 3`. -/
lemma shortReturnComplete_revAdj {V : Type*} {D : V → V → Prop}
    (hcomplete : ShortReturnComplete D 3) :
    ShortReturnComplete (revAdj D) 3 := by
  intro i j
  rcases hcomplete j i with hij | ⟨k, hk, hwalk⟩
  · exact Or.inl hij
  · right
    match k with
    | 0 => exact ⟨0, by omega, hwalk.symm⟩
    | 1 =>
      rcases hwalk with ⟨w, hjw, hwi⟩
      exact ⟨1, by omega, ⟨j, hwi ▸ hjw, rfl⟩⟩
    | 2 =>
      rcases hwalk with ⟨w, hjw, z, hwz, hzi⟩
      exact ⟨2, by omega, ⟨w, hzi ▸ hwz, ⟨j, hjw, rfl⟩⟩⟩

/-- Self-duality of `HasInducedTwistedCircle` under arc reversal. -/
lemma hasInducedTwistedCircle_revAdj_iff {V : Type*} {D : V → V → Prop} :
    HasInducedTwistedCircle (revAdj D) ↔ HasInducedTwistedCircle D := by
  constructor
  · rintro ⟨u, v, w, x, huv, hvw, hux, hwx, huw, hvx⟩
    exact ⟨x, w, v, u, hwx, hvw, hux, huv,
      ⟨hvx.1.symm, hvx.2.1, hvx.2.2⟩, ⟨huw.1.symm, huw.2.1, huw.2.2⟩⟩
  · rintro ⟨u, v, w, x, huv, hvw, hux, hwx, huw, hvx⟩
    exact ⟨x, w, v, u, hwx, hvw, hux, huv,
      ⟨hvx.1.symm, hvx.2.1, hvx.2.2⟩, ⟨huw.1.symm, huw.2.1, huw.2.2⟩⟩

/-- Transpose duality between `HasInducedInPendant` and `HasInducedOutPendant`. -/
lemma hasInducedOutPendant_revAdj_iff {V : Type*} {D : V → V → Prop} :
    HasInducedOutPendant (revAdj D) ↔ HasInducedInPendant D := by
  constructor
  · rintro ⟨a, b, c, y, hab, hbc, hac, hby, hya, hyc⟩
    exact ⟨c, b, a, y, hbc, hab, hac, hby,
      ⟨hyc.1, hyc.2.2, hyc.2.1⟩, ⟨hya.1, hya.2.2, hya.2.1⟩⟩
  · rintro ⟨a, b, c, y, hab, hbc, hac, hyb, hya, hyc⟩
    exact ⟨c, b, a, y, hbc, hab, hac, hyb,
      ⟨hyc.1, hyc.2.2, hyc.2.1⟩, ⟨hya.1, hya.2.2, hya.2.1⟩⟩

/-- **Collapse of Razborov's 3-Subgraph Barrier on Maximal 3-Free Digraphs (`¬{TC, OutPend} ⇒ ¬InPend`):**
    In every maximal 3-free digraph (`IsQFree D 3 ∧ ShortReturnComplete D 3`), avoiding just
    `Twisted Circle` and `Out-Pendant` automatically forbids `In-Pendant` (7-vertex elementary proof). -/
theorem not_inPendant_of_shortReturnComplete_not_tc_outPendant {V : Type*}
    {D : V → V → Prop} (hfree : IsQFree D 3) (hcomplete : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hnoOut : ¬ HasInducedOutPendant D) :
    ¬ HasInducedInPendant D := by
  have hirrefl : ∀ u : V, ¬ D u u := isQFree_irrefl (by decide) hfree
  have hasym : ∀ {u v : V}, D u v → ¬ D v u := fun h => isQFree_asym (by decide) hfree h
  have hno3 : ∀ {p q r : V}, D p q → D q r → ¬ D r p :=
    fun {p q r} hpq hqr hrp => hfree 3 (by decide) le_rfl p ⟨q, hpq, ⟨r, hqr, ⟨p, hrp, rfl⟩⟩⟩
  rintro ⟨a, b, c, y, hab, hbc, hac, hyb, hya, hyc⟩
  -- 1. By maximality on `a ⊥ y`, pick `a → w → y` and `y → x → a`.
  obtain ⟨w, haw, hwy⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomplete hya.symm
  obtain ⟨x, hyx, hxa⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomplete hya
  have hne_wb : w ≠ b := fun h => hasym hyb (h ▸ hwy)
  have hne_wc : w ≠ c := fun h => hyc.2.2 (h ▸ hwy)
  have hne_xb : x ≠ b := fun h => hasym hab (h ▸ hxa)
  have hne_xc : x ≠ c := fun h => hyc.2.1 (h ▸ hyx)
  have hne_xw : x ≠ w := fun h => hasym haw (h ▸ hxa)
  -- 2. `w → b`: `b → w` gives C3(b,w,y); `w ⊥ b` gives TC(a,w,y,b).
  have hwb : D w b := by
    by_contra hnwb
    have hnbw : ¬ D b w := fun h => hno3 h hwy hyb
    exact hnoTC ⟨a, w, y, b, haw, hwy, hab, hyb, hya.symm, ⟨hne_wb, hnwb, hnbw⟩⟩
  -- 3. `w ⊥ c`: `c → w` gives C3(b,c,w); `w → c` gives OutPend(a,w,c,y).
  have hwc : NonAdj D w c := by
    refine ⟨hne_wc, ?_, fun hcw => hno3 hbc hcw hwb⟩
    intro hwc_a
    exact hnoOut ⟨a, w, c, y, haw, hwc_a, hac, hwy, hya, hyc⟩
  -- 4. `x → b`: `b → x` gives C3(a,b,x); `x ⊥ b` gives TC(y,x,a,b).
  have hxb : D x b := by
    by_contra hnxb
    have hnbx : ¬ D b x := fun h => hno3 hab h hxa
    exact hnoTC ⟨y, x, a, b, hyx, hxa, hyb, hab, hya, ⟨hne_xb, hnxb, hnbx⟩⟩
  -- 5. `x ⊥ w`: `x → w` gives C3(y,x,w); `w → x` gives C3(a,w,x).
  have hxw : NonAdj D x w :=
    ⟨hne_xw, fun hxw_a => hno3 hyx hxw_a hwy, fun hwx_a => hno3 haw hwx_a hxa⟩
  -- 6. `x ⊥ c`: `c → x` gives C3(a,c,x); `x → c` gives OutPend(x,a,c,w).
  have hxc : NonAdj D x c := by
    refine ⟨hne_xc, ?_, fun hcx => hno3 hac hcx hxa⟩
    intro hxc_a
    exact hnoOut ⟨x, a, c, w, hxa, hac, hxc_a, haw, hxw.symm, hwc⟩
  -- 7. By maximality on `c ⊥ w`, pick `c → t → w`.
  obtain ⟨t, hct, htw⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomplete hwc.symm
  have hne_ta : t ≠ a := fun h => hasym hac (h ▸ hct)
  have hne_tb : t ≠ b := fun h => hasym hbc (h ▸ hct)
  have hne_tx : t ≠ x := fun h => hxc.2.2 (h ▸ hct)
  -- 8. `t ⊥ b`: `b → t` gives C3(b,t,w); `t → b` gives C3(b,c,t).
  have htb : NonAdj D t b :=
    ⟨hne_tb, fun htb_a => hno3 hbc hct htb_a, fun hbt_a => hno3 hbt_a htw hwb⟩
  -- 9. `a → t`: `t → a` gives C3(a,c,t); `a ⊥ t` gives TC(a,c,t,w).
  have hat : D a t := by
    by_contra hnat
    have hnta : ¬ D t a := fun h => hno3 hac hct h
    exact hnoTC ⟨a, c, t, w, hac, hct, haw, htw, ⟨hne_ta.symm, hnat, hnta⟩, hwc.symm⟩
  -- 10. Final trichotomy on `(x, t)`:
  have hntx : ¬ D t x := fun h => hno3 hxa hat h
  by_cases hxt : D x t
  · -- `x → t` gives TC(x, t, w, b)!
    exact hnoTC ⟨x, t, w, b, hxt, htw, hxb, hwb, hxw, htb⟩
  · -- `x ⊥ t` gives OutPend(x, a, b, t)!
    exact hnoOut ⟨x, a, b, t, hxa, hab, hxb, hat, ⟨hne_tx, hntx, hxt⟩, htb⟩

/-- **Transpose Collapse (`¬{TC, InPend} ⇒ ¬OutPend` on Maximal 3-Free Digraphs):**
    In every maximal 3-free digraph, avoiding `Twisted Circle` and `In-Pendant` automatically
    forbids `Out-Pendant`. -/
theorem not_outPendant_of_shortReturnComplete_not_tc_inPendant {V : Type*}
    {D : V → V → Prop} (hfree : IsQFree D 3) (hcomplete : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hnoIn : ¬ HasInducedInPendant D) :
    ¬ HasInducedOutPendant D := by
  intro hout
  have hfree_rev : IsQFree (revAdj D) 3 := isQFree_revAdj hfree
  have hcomp_rev : ShortReturnComplete (revAdj D) 3 := shortReturnComplete_revAdj hcomplete
  have hnoTC_rev : ¬ HasInducedTwistedCircle (revAdj D) := fun h =>
    hnoTC (hasInducedTwistedCircle_revAdj_iff.mp h)
  have hnoOut_rev : ¬ HasInducedOutPendant (revAdj D) := fun h =>
    hnoIn (hasInducedOutPendant_revAdj_iff.mp h)
  have hnoIn_rev :=
    not_inPendant_of_shortReturnComplete_not_tc_outPendant hfree_rev hcomp_rev hnoTC_rev hnoOut_rev
  -- `OutPend D` is `InPend (revAdj D)`:
  rcases hout with ⟨a, b, c, y, hab, hbc, hac, hby, hya, hyc⟩
  exact hnoIn_rev ⟨c, b, a, y, hbc, hab, hac, hby,
    ⟨hyc.1, hyc.2.2, hyc.2.1⟩, ⟨hya.1, hya.2.2, hya.2.1⟩⟩

/-- **Unconditional `CH(3)` for Maximal 3-Free Digraphs Avoiding Just Two Subgraphs `{TC, OutPend}`:**
    Strictly strengthens Razborov Theorem 3.1 on maximal 3-free digraphs by dropping `In-Pendant`. -/
theorem ch3_of_shortReturnComplete_not_tc_outPendant (n : ℕ) (hn : 0 < n)
    (D : Fin n → Fin n → Prop) [DecidableRel D]
    (hfree : IsQFree D 3) (hcomplete : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hnoOut : ¬ HasInducedOutPendant D) :
    ∃ v : Fin n, 3 * (outN D v).card < n := by
  have hnoIn := not_inPendant_of_shortReturnComplete_not_tc_outPendant hfree hcomplete hnoTC hnoOut
  exact ch3_of_not_hasRazborovForbidden n hn D hfree fun h => by
    rcases h with h1 | h2 | h3
    · exact hnoTC h1
    · exact hnoIn h2
    · exact hnoOut h3

/-- **Unconditional `CH(3)` for Maximal 3-Free Digraphs Avoiding Just Two Subgraphs `{TC, InPend}`:**
    Strictly strengthens Razborov Theorem 3.1 on maximal 3-free digraphs by dropping `Out-Pendant`. -/
theorem ch3_of_shortReturnComplete_not_tc_inPendant (n : ℕ) (hn : 0 < n)
    (D : Fin n → Fin n → Prop) [DecidableRel D]
    (hfree : IsQFree D 3) (hcomplete : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hnoIn : ¬ HasInducedInPendant D) :
    ∃ v : Fin n, 3 * (outN D v).card < n := by
  have hnoOut := not_outPendant_of_shortReturnComplete_not_tc_inPendant hfree hcomplete hnoTC hnoIn
  exact ch3_of_not_hasRazborovForbidden n hn D hfree fun h => by
    rcases h with h1 | h2 | h3
    · exact hnoTC h1
    · exact hnoIn h2
    · exact hnoOut h3

/-- **Literal `CH(3)` for Maximal 3-Free Digraphs Avoiding `{TC, OutPend}`.** -/
theorem literal_CH3_of_shortReturnComplete_not_tc_outPendant {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (_hr : 0 < r) (hnr : n ≤ 3 * r)
    (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r)
    (hcomplete : ShortReturnComplete (chAdj G n) 3)
    (hnoTC : ¬ HasInducedTwistedCircle (chAdj G n))
    (hnoOut : ¬ HasInducedOutPendant (chAdj G n)) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hnocyc
  have hfree := ch_noCycle_to_isQFree hloop hnocyc
  obtain ⟨v, hv⟩ := ch3_of_shortReturnComplete_not_tc_outPendant n hn (chAdj G n)
    hfree hcomplete hnoTC hnoOut
  have hdeg := ch_minOutdeg_to_finset_card hmin v
  omega

/-- **Literal `CH(3)` for Maximal 3-Free Digraphs Avoiding `{TC, InPend}`.** -/
theorem literal_CH3_of_shortReturnComplete_not_tc_inPendant {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (_hr : 0 < r) (hnr : n ≤ 3 * r)
    (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r)
    (hcomplete : ShortReturnComplete (chAdj G n) 3)
    (hnoTC : ¬ HasInducedTwistedCircle (chAdj G n))
    (hnoIn : ¬ HasInducedInPendant (chAdj G n)) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hnocyc
  have hfree := ch_noCycle_to_isQFree hloop hnocyc
  obtain ⟨v, hv⟩ := ch3_of_shortReturnComplete_not_tc_inPendant n hn (chAdj G n)
    hfree hcomplete hnoTC hnoIn
  have hdeg := ch_minOutdeg_to_finset_card hmin v
  omega

/-- **Upgraded Minimal Counterexample Dichotomy (`TC ∨ (InPend ∧ OutPend)`):**
    Every `LeastLiteralCHCounterexample 3 r n` (already maximal 3-free via `O.hcomplete`) MUST
    contain either an induced `Twisted Circle`, OR BOTH an induced `In-Pendant` AND an induced
    `Out-Pendant`. -/
theorem exists_tc_or_both_pendants_of_least3 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 3 r n) :
    HasInducedTwistedCircle O.adj ∨
      (HasInducedInPendant O.adj ∧ HasInducedOutPendant O.adj) := by
  by_cases htc : HasInducedTwistedCircle O.adj
  · exact Or.inl htc
  · right
    have hraz := exists_razborov_forbidden_of_least3 O
    rcases hraz with h1 | hin | hout
    · exact absurd h1 htc
    · refine ⟨hin, ?_⟩
      by_contra hnoOut
      exact not_inPendant_of_shortReturnComplete_not_tc_outPendant O.hfree O.hcomplete htc hnoOut hin
    · refine ⟨?_, hout⟩
      by_contra hnoIn
      exact not_outPendant_of_shortReturnComplete_not_tc_inPendant O.hfree O.hcomplete htc hnoIn hout

/-! ### Part 4: Sharpest Single-Leaf `CH(q = 3)` Closure Target — `Psi2Arc` & `Psi2AutomatonDual` -/

/-- Unweighted single-arc conjecture `Psi2ArcUnweighted`: every 3-free digraph with at least
    one arc has an arc `u → v` with `2 * |O_u ∩ O_v| ≤ |I_v \ (O_u ∪ {u})|`. -/
def Psi2ArcUnweighted {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : Prop :=
  (∃ u v : V, D u v) →
    ∃ u v : V, D u v ∧
      2 * (outN D u ∩ outN D v).card ≤ (inN D v \ (outN D u ∪ {u})).card

/-- Weighted single-arc property `Psi2ArcWeighted D w`: `∃ u → v, psi2Weight D w u v ≤ 0`. -/
def Psi2ArcWeighted {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop :=
  (∃ u v : V, D u v) → ∃ u v : V, D u v ∧ psi2Weight D w u v ≤ 0

/-- **Exact 3-Free 4-State Automaton Dual (`Psi2AutomatonDual D`):**
    There exists a nonzero nonnegative arc measure `μ : V → V → ℝ` supported on `A(D)` such that
    for EVERY vertex `x : V`, `2 * μ(I_x → I_x) ≤ μ(O_x → O_x) + μ(Z_x → O_x)`. -/
def Psi2AutomatonDual {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : Prop :=
  (∃ u v : V, D u v) →
    ∃ μ : V → V → ℝ,
      (∀ u v, 0 ≤ μ u v) ∧
      (∀ u v, ¬ D u v → μ u v = 0) ∧
      (0 < ∑ u : V, ∑ v : V, μ u v) ∧
      ∀ x : V,
        2 * (∑ u ∈ inN D x, ∑ v ∈ inN D x, μ u v) ≤
          (∑ u ∈ outN D x, ∑ v ∈ outN D x, μ u v) +
          (∑ u ∈ nonN D x, ∑ v ∈ outN D x, μ u v)

/-- **Exact Sufficiency of the 4-State Automaton Dual (`Psi2AutomatonDual D ⇒ ∀ w ≥ 0, Psi2ArcWeighted D w`):**
    Double-counting `∑_{u, v} μ(u, v) * psi2Weight D w u v` directly yields `≤ 0` for EVERY
    nonnegative weight vector `w : V → ℝ`. -/
theorem psi2Arc_of_automatonDual {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf : IsQFree D 3)
    (hdual : Psi2AutomatonDual D) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    Psi2ArcWeighted D w := by
  intro harc
  obtain ⟨μ, hμ_nn, hμ_supp, hμ_pos, hμ_auto⟩ := hdual harc
  -- Compute `∑ u, ∑ v, μ u v * psi2Weight D w u v` by swapping sums with `x : V`:
  have hswap : ∑ u : V, ∑ v : V, μ u v * psi2Weight D w u v =
      ∑ x : V, w x * (2 * (∑ u ∈ inN D x, ∑ v ∈ inN D x, μ u v) -
        ((∑ u ∈ outN D x, ∑ v ∈ outN D x, μ u v) +
         (∑ u ∈ nonN D x, ∑ v ∈ outN D x, μ u v))) := by
    have h1 : ∀ u v : V, μ u v * psi2Weight D w u v =
        ∑ x : V, w x * (2 * (if x ∈ outN D u ∩ outN D v then μ u v else 0) -
          (if x ∈ inN D v \ (outN D u ∪ {u}) then μ u v else 0)) := by
      intro u v
      unfold psi2Weight
      have hs1 : ∑ x ∈ outN D u ∩ outN D v, w x =
          ∑ x : V, if x ∈ outN D u ∩ outN D v then w x else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hs2 : ∑ x ∈ inN D v \ (outN D u ∪ {u}), w x =
          ∑ x : V, if x ∈ inN D v \ (outN D u ∪ {u}) then w x else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hs1, hs2, mul_sub, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hcomm2 : ∀ u : V,
        ∑ v : V, ∑ x : V, w x * (2 * (if x ∈ outN D u ∩ outN D v then μ u v else 0) -
          (if x ∈ inN D v \ (outN D u ∪ {u}) then μ u v else 0)) =
        ∑ x : V, ∑ v : V, w x * (2 * (if x ∈ outN D u ∩ outN D v then μ u v else 0) -
          (if x ∈ inN D v \ (outN D u ∪ {u}) then μ u v else 0)) := fun u => Finset.sum_comm
    -- Swap `(u, v)` and `x` directly:
    calc ∑ v : V, ∑ u : V, ∑ x : V, w x *
            (2 * (if x ∈ outN D u ∩ outN D v then μ u v else 0) -
              (if x ∈ inN D v \ (outN D u ∪ {u}) then μ u v else 0))
        = ∑ x : V, ∑ u : V, ∑ v : V, w x *
            (2 * (if x ∈ outN D u ∩ outN D v then μ u v else 0) -
              (if x ∈ inN D v \ (outN D u ∪ {u}) then μ u v else 0)) := by
            rw [Finset.sum_comm]
            simp_rw [hcomm2]
            rw [Finset.sum_comm]
      _ = ∑ x : V, w x * (2 * (∑ u ∈ inN D x, ∑ v ∈ inN D x, μ u v) -
            ((∑ u ∈ outN D x, ∑ v ∈ outN D x, μ u v) +
             (∑ u ∈ nonN D x, ∑ v ∈ outN D x, μ u v))) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp_rw [← Finset.mul_sum]
            congr 1
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
            congr 1
            · congr 1
              have hfilter_eq : Finset.univ.filter (fun u => u ∈ inN D x) = inN D x := by
                ext u; simp
              have hinner : ∀ u : V,
                  (∑ v : V, if x ∈ outN D u ∩ outN D v then μ u v else 0) =
                  if u ∈ inN D x then ∑ v ∈ inN D x, μ u v else 0 := by
                intro u
                by_cases hu : D u x
                · simp only [mem_inN, hu, ↓reduceIte, Finset.mem_inter, mem_outN, true_and]
                  rw [← Finset.sum_filter]
                  rfl
                · simp only [mem_inN, hu, ↓reduceIte, Finset.mem_inter, mem_outN, false_and]
                  simp
              simp_rw [hinner]
              rw [← Finset.sum_filter, hfilter_eq]
            · have hdisj_OZ : Disjoint (outN D x) (nonN D x) := by
                rw [Finset.disjoint_left]
                intro u hu1 hu2
                exact (mem_nonN.mp hu2).2.1 (mem_outN.mp hu1)
              rw [← Finset.sum_union hdisj_OZ]
              have hinner : ∀ u : V,
                  (∑ v : V, if x ∈ inN D v \ (outN D u ∪ {u}) then μ u v else 0) =
                  if u ∈ outN D x ∪ nonN D x then ∑ v ∈ outN D x, μ u v else 0 := by
                intro u
                have hcond : (u ≠ x ∧ ¬ D u x) ↔ u ∈ outN D x ∪ nonN D x := by
                  simp only [Finset.mem_union, mem_outN, mem_nonN]
                  constructor
                  · rintro ⟨hne, hnux⟩
                    by_cases hxu : D x u
                    · exact Or.inl hxu
                    · exact Or.inr ⟨hne, hxu, hnux⟩
                  · rintro (hxu | ⟨hne, _, hnux⟩)
                    · exact ⟨fun h => isQFree_irrefl (by decide) hf x (h ▸ hxu),
                        fun h => isQFree_asym (by decide) hf hxu h⟩
                    · exact ⟨hne, hnux⟩
                by_cases hu : u ∈ outN D x ∪ nonN D x
                · have ⟨hne, hnux⟩ := hcond.mpr hu
                  simp only [hu, ↓reduceIte, Finset.mem_sdiff, Finset.mem_union,
                    Finset.mem_singleton, mem_inN, mem_outN]
                  have hfilt : ∀ v : V, (D x v ∧ ¬ (D u x ∨ x = u)) ↔ D x v := fun v => by
                    constructor
                    · exact fun h => h.1
                    · exact fun h => ⟨h, fun hor => hor.elim hnux (fun heq => hne heq.symm)⟩
                  simp_rw [hfilt]
                  rw [← Finset.sum_filter]
                  rfl
                · simp only [hu, ↓reduceIte]
                  refine Finset.sum_eq_zero fun v _ => ?_
                  rw [ite_eq_right_iff]
                  intro hmem
                  exfalso
                  have h1 := Finset.mem_sdiff.mp hmem
                  have hne : u ≠ x := fun h => h1.2 (Finset.mem_union_right _ (by simp [h]))
                  have hnux : ¬ D u x := fun h => h1.2 (Finset.mem_union_left _ (mem_outN.mpr h))
                  exact hu (hcond.mp ⟨hne, hnux⟩)
              simp_rw [hinner]
              rw [← Finset.sum_filter]
              congr 1; ext u; simp
  have hsum_nonpos : ∑ u : V, ∑ v : V, μ u v * psi2Weight D w u v ≤ 0 := by
    rw [hswap]
    exact Finset.sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (hw x) (by linarith [hμ_auto x])
  by_contra hall
  push Not at hall
  have hstrict : 0 < ∑ u : V, ∑ v : V, μ u v * psi2Weight D w u v := by
    -- Exists `(u0, v0)` with `0 < μ u0 v0` (since `0 < ∑ u, ∑ v, μ u v`), hence `D u0 v0`!
    obtain ⟨u0, v0, hv0_pos⟩ : ∃ u0 v0 : V, 0 < μ u0 v0 := by
      by_contra hno
      push Not at hno
      have hle0 : ∑ u : V, ∑ v : V, μ u v ≤ 0 :=
        Finset.sum_nonpos fun u _ => Finset.sum_nonpos fun v _ => hno u v
      linarith
    have hdu0v0 : D u0 v0 := by
      by_contra hno
      have := hμ_supp u0 v0 hno
      linarith
    have hnn_all : ∀ u v : V, 0 ≤ μ u v * psi2Weight D w u v := fun u v => by
      by_cases huv : D u v
      · exact mul_nonneg (hμ_nn u v) (hall u v huv).le
      · rw [hμ_supp u v huv, zero_mul]
    have hpos_term : 0 < μ u0 v0 * psi2Weight D w u0 v0 := mul_pos hv0_pos (hall u0 v0 hdu0v0)
    have h1 : μ u0 v0 * psi2Weight D w u0 v0 ≤ ∑ v : V, μ u0 v * psi2Weight D w u0 v :=
      Finset.single_le_sum (fun v _ => hnn_all u0 v) (Finset.mem_univ v0)
    have h2 : ∑ v : V, μ u0 v * psi2Weight D w u0 v ≤
        ∑ u : V, ∑ v : V, μ u v * psi2Weight D w u v :=
      Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hnn_all u v) (Finset.mem_univ u0)
    linarith
  linarith

/-- **2-Line Proof of Weighted-Eulerian `Psi2Arc`:**
    If `outLoad D w x = inLoadW D w x` for every `x` (`w > 0`), pick `u* = argmin (w(O_u) + w u)`
    and apply weighted `SNC` on `D[O_{u*}]`! -/
theorem psi2Arc_of_eulerian {m : ℕ}
    {D : Fin m → Fin m → Prop} [DecidableRel D] (hf : IsQFree D 3)
    {w : Fin m → ℝ} (hw : ∀ x, 0 < w x)
    (heul : ∀ x : Fin m, outLoad D w x = inLoadW D w x) :
    Psi2ArcWeighted D w := by
  intro ⟨u0, v0, hu0v0⟩
  let S : Finset (Fin m) := Finset.univ.filter (fun u => (outN D u).Nonempty)
  have hSne : S.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, ⟨v0, mem_outN.mpr hu0v0⟩⟩⟩
  obtain ⟨u, huS, humin⟩ := Finset.exists_min_image S (fun x => outLoad D w x + w x) hSne
  have hOu_ne : (outN D u).Nonempty := (Finset.mem_filter.mp huS).2
  -- Apply weighted `SNC` to `D[outN D u]`!
  let k := (outN D u).card
  let e : Fin k ≃ {x : Fin m // x ∈ outN D u} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (outN D u))).symm
  let D' : Fin k → Fin k → Prop := fun a b => D (e a).1 (e b).1
  have hf' : IsQFree D' 3 := by
    simpa [D'] using isQFree_transport e.symm (isQFree_subtype hf (· ∈ outN D u))
  let w' : Fin k → ℝ := fun a => w (e a).1
  obtain ⟨a, ha⟩ := weighted_snc_threeFree_direct hOu_ne.card_pos hf' w' (fun a => (hw _).le)
  let v : Fin m := (e a).1
  have huv : D u v := mem_outN.mp (e a).2
  have hsum_eq : ∑ b : Fin k, w' b = outLoad D w u := by
    unfold outLoad
    rw [← Finset.sum_attach (outN D u) w]
    exact Equiv.sum_comp e (fun x : outN D u => w x.1)
  have hout_eq : outLoad D' w' a = ∑ x ∈ outN D u ∩ outN D v, w x := by
    unfold outLoad
    have hbij : ∑ b ∈ outN D' a, w' b = ∑ x ∈ (outN D' a).image (fun b => (e b).1), w x := by
      rw [Finset.sum_image (fun b1 _ b2 _ h => e.injective (Subtype.ext h))]
    rw [hbij]; congr 1; ext x
    simp only [Finset.mem_image, Finset.mem_inter, mem_outN]
    constructor
    · rintro ⟨b, hab, rfl⟩; exact ⟨mem_outN.mp (e b).2, hab⟩
    · rintro ⟨hux, hvx⟩; exact ⟨e.symm ⟨x, mem_outN.mpr hux⟩, by simpa [D', v] using hvx, by simp⟩
  have hin_eq : inLoadW D' w' a = ∑ x ∈ outN D u ∩ inN D v, w x := by
    unfold inLoadW
    have hbij : ∑ b ∈ inN D' a, w' b = ∑ x ∈ (inN D' a).image (fun b => (e b).1), w x := by
      rw [Finset.sum_image (fun b1 _ b2 _ h => e.injective (Subtype.ext h))]
    rw [hbij]; congr 1; ext x
    simp only [Finset.mem_image, Finset.mem_inter, mem_outN, mem_inN]
    constructor
    · rintro ⟨b, hab, rfl⟩; exact ⟨mem_outN.mp (e b).2, hab⟩
    · rintro ⟨hux, hxv⟩; exact ⟨e.symm ⟨x, mem_outN.mpr hux⟩, by simpa [D', v] using hxv, by simp⟩
  rw [hout_eq, hin_eq, hsum_eq] at ha
  have hv_mem_S : v ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hO0 : outLoad D w v = 0 := by simp [outLoad, hemp]
    have hIpos : 0 < inLoadW D w v := by
      unfold inLoadW
      exact Finset.sum_pos (fun x _ => hw x) ⟨u, mem_inN.mpr huv⟩
    linarith [heul v]
  have hmin_v : outLoad D w u + w u ≤ outLoad D w v + w v := humin v hv_mem_S
  refine ⟨u, v, huv, ?_⟩
  rw [psi2Weight_eq_expanded hf w huv]
  have hv_w' : w' a = w v := rfl
  linarith [heul v]

/-- **2-Line Closure Whenever Some `O_u` Has a Sink (`O_u ∩ O_v = ∅`):** -/
theorem psi2Arc_of_sink_in_outN {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    {u v : V} (_huv : D u v) (hsink : outN D u ∩ outN D v = ∅) :
    psi2Weight D w u v ≤ 0 := by
  unfold psi2Weight
  rw [hsink, Finset.sum_empty, mul_zero, zero_sub]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun x _ => hw x)

/-- **1-Line Unconditional Factor-1 Theorem (`ψ₁(u, v) ≤ 0`):**
    For EVERY oriented graph `D` with an arc and EVERY `w > 0`, there exists an arc `u → v`
    with `w(O_u ∩ O_v) ≤ w(I_v \ (O_u ∪ {u}))`, via `∑_{u→v} w_u w_v ψ₁ = -K_{2,1,w} ≤ 0`! -/
theorem psi1Arc_unconditional {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf : IsQFree D 2)
    {w : V → ℝ} (hw : ∀ x, 0 < w x) (harc : ∃ u v : V, D u v) :
    ∃ u v : V, D u v ∧
      (∑ x ∈ outN D u ∩ outN D v, w x) ≤ (∑ x ∈ inN D v \ (outN D u ∪ {u}), w x) := by
  -- Double count: `∑_{u→v} w u * w v * w(O_u ∩ O_v) = ∑_{u→v} w u * w v * w(I_u ∩ I_v)`!
  have htri : ∑ u : V, ∑ v ∈ outN D u, w u * w v * (∑ x ∈ outN D u ∩ outN D v, w x) =
      ∑ u : V, ∑ v ∈ outN D u, w u * w v * (∑ x ∈ inN D u ∩ inN D v, w x) := by
    have hL : ∑ u : V, ∑ v ∈ outN D u, w u * w v * (∑ x ∈ outN D u ∩ outN D v, w x) =
        ∑ a : V, ∑ b : V, ∑ c : V,
          if D a b ∧ D b c ∧ D a c then w a * w b * w c else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfilt_a : Finset.univ.filter (fun b => D a b) = outN D a := by ext b; simp [outN]
      rw [← hfilt_a, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : D a b
      · simp only [hab, ↓reduceIte, true_and]
        rw [Finset.mul_sum, hfilt_a]
        have hfilt_c : Finset.univ.filter (fun c => D b c ∧ D a c) = outN D a ∩ outN D b := by
          ext c; simp [mem_outN, and_comm]
        rw [← hfilt_c, Finset.sum_filter]
      · simp only [hab, ↓reduceIte, false_and, Finset.sum_const_zero]
    have hR : ∑ u : V, ∑ v ∈ outN D u, w u * w v * (∑ x ∈ inN D u ∩ inN D v, w x) =
        ∑ b : V, ∑ c : V, ∑ a : V,
          if D a b ∧ D b c ∧ D a c then w a * w b * w c else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hfilt_b : Finset.univ.filter (fun c => D b c) = outN D b := by ext c; simp [outN]
      rw [← hfilt_b, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hbc : D b c
      · simp only [hbc, ↓reduceIte]
        rw [Finset.mul_sum]
        have hfilt_a : Finset.univ.filter (fun a => D a b ∧ True ∧ D a c) = inN D b ∩ inN D c := by
          ext a; simp [mem_inN]
        have hcongr : ∑ a : V, (if D a b ∧ True ∧ D a c then w a * w b * w c else 0) =
            ∑ a : V, (if D a b ∧ True ∧ D a c then w b * w c * w a else 0) :=
          Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
        rw [hcongr, ← hfilt_a, Finset.sum_filter]
      · simp only [hbc, ↓reduceIte, false_and, and_false, Finset.sum_const_zero]
    rw [hL, hR]
    -- Reorder `(a, b, c) ↔ (b, c, a)`:
    calc ∑ a : V, ∑ b : V, ∑ c : V,
            (if D a b ∧ D b c ∧ D a c then w a * w b * w c else 0)
        = ∑ b : V, ∑ a : V, ∑ c : V,
            (if D a b ∧ D b c ∧ D a c then w a * w b * w c else 0) := Finset.sum_comm
      _ = ∑ b : V, ∑ c : V, ∑ a : V,
            (if D a b ∧ D b c ∧ D a c then w a * w b * w c else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  -- Since `inN D u ∩ inN D v ⊆ inN D v \ (outN D u ∪ {u})`, LHS ≤ RHS!
  have hsub : ∀ u v : V, inN D u ∩ inN D v ⊆ inN D v \ (outN D u ∪ {u}) := by
    intro u v x hx
    have hxu : D x u := mem_inN.mp (Finset.mem_inter.mp hx).1
    have hxv : D x v := mem_inN.mp (Finset.mem_inter.mp hx).2
    refine Finset.mem_sdiff.mpr ⟨mem_inN.mpr hxv, ?_⟩
    simp only [Finset.mem_union, mem_outN, Finset.mem_singleton, not_or]
    exact ⟨fun hux => isQFree_asym le_rfl hf hxu hux,
      fun h => isQFree_irrefl (by decide) hf u (h ▸ hxu)⟩
  have hsum_le : ∑ u : V, ∑ v ∈ outN D u, w u * w v * (∑ x ∈ outN D u ∩ outN D v, w x) ≤
      ∑ u : V, ∑ v ∈ outN D u, w u * w v * (∑ x ∈ inN D v \ (outN D u ∪ {u}), w x) := by
    rw [htri]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (hsub u v) (fun x _ _ => (hw x).le))
      (mul_nonneg (hw u).le (hw v).le)
  by_contra hall
  push Not at hall
  obtain ⟨u0, v0, hu0v0⟩ := harc
  have hstrict : ∑ u : V, ∑ v ∈ outN D u, w u * w v * (∑ x ∈ inN D v \ (outN D u ∪ {u}), w x) <
      ∑ u : V, ∑ v ∈ outN D u, w u * w v * (∑ x ∈ outN D u ∩ outN D v, w x) := by
    refine Finset.sum_lt_sum (fun u _ => Finset.sum_le_sum fun v hv => ?_) ⟨u0, Finset.mem_univ u0, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hall u v (mem_outN.mp hv)).le
        (mul_nonneg (hw u).le (hw v).le)
    · refine Finset.sum_lt_sum (fun v hv => ?_) ⟨v0, mem_outN.mpr hu0v0, ?_⟩
      · exact mul_le_mul_of_nonneg_left (hall u0 v (mem_outN.mp hv)).le
          (mul_nonneg (hw u0).le (hw v).le)
      · exact mul_lt_mul_of_pos_left (hall u0 v0 hu0v0) (mul_pos (hw u0) (hw v0))
  linarith

/-- Lexicographic `C_4[H]` blowup on `Fin 4 × Fin n`. -/
def c4Blowup {n : ℕ} (H : Fin n → Fin n → Prop) (p q : Fin 4 × Fin n) : Prop :=
  (p.1 = q.1 ∧ H p.2 q.2) ∨ (p.1 + 1 = q.1)

instance {n : ℕ} (H : Fin n → Fin n → Prop) [DecidableRel H] : DecidableRel (c4Blowup H) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

lemma isQFree_c4Blowup {n : ℕ} {H : Fin n → Fin n → Prop} (hf : IsQFree H 3) :
    IsQFree (c4Blowup H) 3 := by
  have hfin4 : ∀ (x c : Fin 4), c ≠ 0 → x + c ≠ x := by
    intro x c hc h
    apply hc
    have h0 : x + c = x + 0 := by simpa using h
    exact add_left_cancel h0
  have h1ne : (1 : Fin 4) ≠ 0 := by decide
  have h2ne : (2 : Fin 4) ≠ 0 := by decide
  have h3ne : (3 : Fin 4) ≠ 0 := by decide
  intro l hl1 hl3 p hw
  have hnot1 : ¬ c4Blowup H p p := by
    rintro (⟨_, h⟩ | h)
    · exact isQFree_irrefl (by decide) hf p.2 h
    · exact hfin4 p.1 1 h1ne h
  have hnot2 : ∀ a b : Fin 4 × Fin n, c4Blowup H a b → c4Blowup H b a → False := by
    intro a b hab hba
    rcases hab with ⟨h1, h2⟩ | h1 <;> rcases hba with ⟨h3, h4⟩ | h3
    · exact isQFree_asym (by decide) hf h2 h4
    · rw [← h1] at h3; exact hfin4 a.1 1 h1ne h3
    · rw [h3] at h1; exact hfin4 a.1 1 h1ne h1
    · rw [← h1, add_assoc] at h3; exact hfin4 a.1 2 h2ne h3
  by_cases hl_eq1 : l = 1
  · subst hl_eq1; rcases hw with ⟨q, hpq, hq⟩; rw [hq] at hpq; exact hnot1 hpq
  · by_cases hl_eq2 : l = 2
    · subst hl_eq2; rcases hw with ⟨q, hpq, r, hqr, hr⟩; rw [hr] at hqr; exact hnot2 p q hpq hqr
    · have hl_eq3 : l = 3 := by omega
      subst hl_eq3
      rcases hw with ⟨q, hpq, r, hqr, p', hrp, hp'⟩
      rw [hp'] at hrp
      rcases hpq with ⟨h1, h1'⟩ | h1 <;> rcases hqr with ⟨h2, h2'⟩ | h2 <;>
        rcases hrp with ⟨h3, h3'⟩ | h3
      · exact hf 3 (by decide) le_rfl p.2 ⟨q.2, h1', ⟨r.2, h2', ⟨p.2, h3', rfl⟩⟩⟩
      · exact hfin4 p.1 1 h1ne (by calc p.1 + 1 = r.1 + 1 := by rw [h1, h2]
                                        _ = p.1 := h3)
      · exact hfin4 p.1 1 h1ne (by calc p.1 + 1 = q.1 + 1 := by rw [h1]
                                        _ = r.1 := h2
                                        _ = p.1 := h3)
      · exact hfin4 p.1 2 h2ne (by calc p.1 + 2 = (q.1 + 1) + 1 := by rw [show (2 : Fin 4) = 1 + 1 from rfl, ← add_assoc, h1]
                                        _ = r.1 + 1 := by rw [h2]
                                        _ = p.1 := h3)
      · exact hfin4 p.1 1 h1ne (by calc p.1 + 1 = q.1 := h1
                                        _ = r.1 := h2
                                        _ = p.1 := h3)
      · exact hfin4 p.1 2 h2ne (by calc p.1 + 2 = (p.1 + 1) + 1 := by rw [show (2 : Fin 4) = 1 + 1 from rfl, ← add_assoc]
                                        _ = r.1 + 1 := by rw [h1, h2]
                                        _ = p.1 := h3)
      · exact hfin4 p.1 2 h2ne (by calc p.1 + 2 = (p.1 + 1) + 1 := by rw [show (2 : Fin 4) = 1 + 1 from rfl, ← add_assoc]
                                        _ = q.1 + 1 := by rw [h1]
                                        _ = r.1 := h2
                                        _ = p.1 := h3)
      · exact hfin4 p.1 3 h3ne (by calc p.1 + 3 = ((p.1 + 1) + 1) + 1 := by rw [show (3 : Fin 4) = (1 + 1) + 1 from rfl, ← add_assoc, ← add_assoc]
                                        _ = (q.1 + 1) + 1 := by rw [h1]
                                        _ = r.1 + 1 := by rw [h2]
                                        _ = p.1 := h3)

/-- **4-Line `C_4[H]` Single-Leaf Closure (`Psi2ArcUnweighted ⇒ CaccettaHaggkvistFixedQ 3`):**
    If every finite 3-free digraph on `Fin m` satisfies unweighted `Psi2ArcUnweighted`, then
    full literal `CaccettaHaggkvistFixedQ 3` holds! -/
theorem literal_CH3_of_psi2Arc_unweighted
    (hpsi : ∀ m : ℕ, ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D 3 → Psi2ArcUnweighted D) :
    CaccettaHaggkvistFixedQ 3 := by
  classical
  intro n r G hn hr hnr hloop hmin
  by_contra hnocyc
  have hfH : IsQFree (chAdj G n) 3 := ch_noCycle_to_isQFree hloop hnocyc
  have hdegH : ∀ v : Fin n, r ≤ (outN (chAdj G n) v).card := ch_minOutdeg_to_finset_card hmin
  let D : Fin 4 × Fin n → Fin 4 × Fin n → Prop := c4Blowup (chAdj G n)
  have hfD : IsQFree D 3 := isQFree_c4Blowup hfH
  let e : Fin (4 * n) ≃ Fin 4 × Fin n := finProdFinEquiv.symm
  let D' : Fin (4 * n) → Fin (4 * n) → Prop := fun a b => D (e a) (e b)
  have hfD' : IsQFree D' 3 := isQFree_transport e.symm hfD
  have harc' : ∃ a b : Fin (4 * n), D' a b := by
    let p0 : Fin 4 × Fin n := (0, ⟨0, hn⟩)
    let p1 : Fin 4 × Fin n := (1, ⟨0, hn⟩)
    exact ⟨e.symm p0, e.symm p1, by simp [D', D, c4Blowup, p0, p1]⟩
  obtain ⟨a, b, hab', hle'⟩ := hpsi (4 * n) D' hfD' harc'
  let p := e a
  let q := e b
  have hpq : D p q := hab'
  -- Transport cardinalities back from `Fin (4 * n)` to `Fin 4 × Fin n`:
  have hO_eq : (outN D' a ∩ outN D' b).card = (outN D p ∩ outN D q).card := by
    have himg : (outN D' a ∩ outN D' b).image e = outN D p ∩ outN D q := by
      ext z; simp only [Finset.mem_image, Finset.mem_inter, mem_outN]
      constructor
      · rintro ⟨c, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨e.symm z, ⟨by simpa [D', p] using h1, by simpa [D', q] using h2⟩, by simp⟩
    rw [← himg, Finset.card_image_of_injective _ e.injective]
  have hI_eq : (inN D' b \ (outN D' a ∪ {a})).card = (inN D q \ (outN D p ∪ {p})).card := by
    have himg : (inN D' b \ (outN D' a ∪ {a})).image e = inN D q \ (outN D p ∪ {p}) := by
      ext z; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
        mem_inN, mem_outN]
      constructor
      · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
        exact ⟨h1, fun hor => h2 (hor.imp id (fun heq => e.injective heq))⟩
      · rintro ⟨h1, h2⟩
        refine ⟨e.symm z, ⟨by simpa [D', q] using h1, fun hor => h2 ?_⟩, by simp⟩
        rcases hor with h | h
        · exact Or.inl (by simpa [D', p] using h)
        · exact Or.inr (by rw [← e.apply_symm_apply z, h])
    rw [← himg, Finset.card_image_of_injective _ e.injective]
  rw [hO_eq, hI_eq] at hle'
  -- Case split on whether `p → q` is intra-block (`p.1 = q.1`) or inter-block (`p.1 + 1 = q.1`):
  rcases hpq with ⟨hblk, hHpq⟩ | hblk
  · -- Intra-block: `B_{p.1 + 1} ⊆ outN D p ∩ outN D q` gives `|O_p ∩ O_q| ≥ n`,
    -- while `inN D q \ (outN D p ∪ {p}) ⊆ B_{q.1 - 1} ∪ (B_{q.1} \ {q})` has size `≤ 2n - 1`!
    have hO_ge : n ≤ (outN D p ∩ outN D q).card := by
      let B : Finset (Fin 4 × Fin n) := Finset.univ.image (fun x : Fin n => (p.1 + 1, x))
      have hB_card : B.card = n := by
        rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),
          Finset.card_univ, Fintype.card_fin]
      have hB_sub : B ⊆ outN D p ∩ outN D q := by
        intro z hz
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_inter.mpr ⟨mem_outN.mpr (Or.inr rfl), mem_outN.mpr (Or.inr (by rw [← hblk]))⟩
      linarith [Finset.card_le_card hB_sub]
    have hI_le : (inN D q \ (outN D p ∪ {p})).card < 2 * n := by
      let U : Finset (Fin 4 × Fin n) :=
        Finset.univ.image (fun x : Fin n => (q.1, x)) ∪
        Finset.univ.image (fun x : Fin n => (q.1 - 1, x))
      have hsub : inN D q \ (outN D p ∪ {p}) ⊆ U.erase q := by
        intro z hz
        have hzq : D z q := mem_inN.mp (Finset.mem_sdiff.mp hz).1
        have hne_q : z ≠ q := fun h => isQFree_irrefl (by decide) hfD q (h ▸ hzq)
        refine Finset.mem_erase.mpr ⟨hne_q, ?_⟩
        rcases hzq with ⟨hz1, _⟩ | hz1
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z.2, Finset.mem_univ _, by ext <;> simp [hz1]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z.2, Finset.mem_univ _, by
            ext
            · simp [← hz1]
            · rfl⟩)
      have hU_le : U.card ≤ 2 * n := by
        calc U.card ≤ (Finset.univ.image (fun x : Fin n => (q.1, x))).card +
              (Finset.univ.image (fun x : Fin n => (q.1 - 1, x))).card := Finset.card_union_le _ _
          _ = n + n := by
              rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),
                Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),
                Finset.card_univ, Fintype.card_fin]
          _ = 2 * n := by omega
      have hq_mem : q ∈ U := Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨q.2, Finset.mem_univ _, by ext <;> rfl⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_erase_of_mem hq_mem
      have hU_pos : 0 < U.card := Finset.card_pos.mpr ⟨q, hq_mem⟩
      omega
    omega
  · -- Inter-block (`p.1 + 1 = q.1`):
    -- `outN D p ∩ outN D q` contains `{(q.1, y) | y ∈ outN H q.2}` (size `≥ r`),
    -- while `inN D q \ (outN D p ∪ {p})` is `{(p.1, x) | x ∉ outN H p.2 ∪ {p.2}}` (size `≤ n - r - 1`)!
    have hO_ge : r ≤ (outN D p ∩ outN D q).card := by
      let S : Finset (Fin 4 × Fin n) := (outN (chAdj G n) q.2).image (fun y => (q.1, y))
      have hS_card : S.card = (outN (chAdj G n) q.2).card :=
        Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)
      have hS_sub : S ⊆ outN D p ∩ outN D q := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_inter.mpr
          ⟨mem_outN.mpr (Or.inr hblk), mem_outN.mpr (Or.inl ⟨rfl, mem_outN.mp hy⟩)⟩
      calc r ≤ (outN (chAdj G n) q.2).card := hdegH q.2
        _ = S.card := hS_card.symm
        _ ≤ (outN D p ∩ outN D q).card := Finset.card_le_card hS_sub
    have hI_le : (inN D q \ (outN D p ∪ {p})).card + (outN (chAdj G n) p.2).card + 1 ≤ n := by
      let B0 : Finset (Fin 4 × Fin n) := Finset.univ.image (fun x : Fin n => (p.1, x))
      let Out0 : Finset (Fin 4 × Fin n) := (outN (chAdj G n) p.2).image (fun x => (p.1, x))
      have hsub : inN D q \ (outN D p ∪ {p}) ⊆ B0 \ (Out0 ∪ {p}) := by
        intro z hz
        have hzq : D z q := mem_inN.mp (Finset.mem_sdiff.mp hz).1
        have hnot : z ∉ outN D p ∪ {p} := (Finset.mem_sdiff.mp hz).2
        have hz1 : z.1 = p.1 := by
          rcases hzq with ⟨h1, _⟩ | h1
          · exfalso
            apply hnot
            exact Finset.mem_union_left _ (mem_outN.mpr (Or.inr (by rw [hblk, h1])))
          · have : z.1 + 1 = p.1 + 1 := by rw [h1, hblk]
            exact add_right_cancel this
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨z.2, Finset.mem_univ _, by ext <;> simp [hz1]⟩, ?_⟩
        intro hbad
        apply hnot
        rcases Finset.mem_union.mp hbad with h1 | h2
        · obtain ⟨x, hx, hzx⟩ := Finset.mem_image.mp h1
          exact Finset.mem_union_left _ (mem_outN.mpr (Or.inl ⟨by rw [← hzx], by
            have hx2 : x = z.2 := (Prod.mk.inj hzx).2
            rw [← hx2]; exact mem_outN.mp hx⟩))
        · exact Finset.mem_union_right _ h2
      have hOut_sub : Out0 ∪ {p} ⊆ B0 := by
        intro z hz
        rcases Finset.mem_union.mp hz with h1 | h2
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
          exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
        · rw [Finset.mem_singleton.mp h2]
          exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, by ext <;> rfl⟩
      have hdisj : Disjoint Out0 {p} := by
        rw [Finset.disjoint_singleton_right]
        intro hp
        obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp hp
        have hx2 : x = p.2 := (Prod.mk.inj hpx).2
        exact isQFree_irrefl (by decide) hfH p.2 (by subst hx2; exact mem_outN.mp hx)
      have hB0_card : B0.card = n := by
        rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),
          Finset.card_univ, Fintype.card_fin]
      have hOut0_card : Out0.card = (outN (chAdj G n) p.2).card :=
        Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hOut_sub, Finset.card_union_of_disjoint hdisj,
        Finset.card_singleton, hB0_card, hOut0_card] at h1
      have hbound : (outN (chAdj G n) p.2).card + 1 ≤ n := by
        have := Finset.card_le_card hOut_sub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hB0_card, hOut0_card] at this
        exact this
      omega
    have hdeg_p := hdegH p.2
    omega

/-- **Single-Leaf Automaton-Dual Closure (`Psi2AutomatonDual ⇒ CaccettaHaggkvistFixedQ 3`):**
    Proving `Psi2AutomatonDual D` (`∃ μ ≥ 0, ∑ μ > 0, ∀ x, 2 * μ(I_x → I_x) ≤ μ(O_x → O_x) + μ(Z_x → O_x)`)
    for every finite 3-free digraph proves full literal `CaccettaHaggkvistFixedQ 3`! -/
theorem literal_CH3_of_automatonDual
    (hdual : ∀ m : ℕ, ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D 3 → Psi2AutomatonDual D) :
    CaccettaHaggkvistFixedQ 3 := by
  refine literal_CH3_of_psi2Arc_unweighted fun m D _ hfree harc => ?_
  obtain ⟨u, v, huv, hle⟩ := psi2Arc_of_automatonDual hfree (hdual m D hfree)
    (fun _ => (1 : ℝ)) (fun _ => zero_le_one) harc
  refine ⟨u, v, huv, ?_⟩
  unfold psi2Weight at hle
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
  have hle_real : (2 : ℝ) * ((outN D u ∩ outN D v).card : ℝ) ≤
      ((inN D v \ (outN D u ∪ {u})).card : ℝ) := by linarith
  exact_mod_cast hle_real

/-! ### Part 5: General 2-Free `Forward-Sullivan` Closure Target (`2 |O_v| ≤ |I_v| + |N^{++}_v|`) -/

/-- Standard Seymour second out-neighborhood `N^{++}(v) = (⋃_{y ∈ O_v} O_y) \ (O_v ∪ {v})`. -/
def secondOutN {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (v : V) : Finset V :=
  ((outN D v).biUnion (outN D)) \ (outN D v ∪ {v})

/-- Unweighted `Forward-Sullivan` target: on a nonempty oriented (2-free) digraph `D`, there exists
    a vertex `v` with `2 * |O_v| ≤ |I_v| + |N^{++}_v|`. -/
def ForwardSullivanUnweighted {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : Prop :=
  Nonempty V → ∃ v : V, 2 * (outN D v).card ≤ (inN D v).card + (secondOutN D v).card

/-- **1-Line Bridge (`ForwardSullivanUnweighted` on 3-free digraphs ⇒ Full Literal `CH(3)`):**
    In any 3-free digraph, `{v}`, `O_v`, `I_v`, and `N^{++}_v` are pairwise disjoint, so
    `2 * |O_v| ≤ |I_v| + |N^{++}_v|` immediately forces `3 * |O_v| + 1 ≤ n`. -/
theorem ch3_of_forwardSullivan_threeFree {n : ℕ} (hn : 0 < n)
    {D : Fin n → Fin n → Prop} [DecidableRel D] (hfree : IsQFree D 3)
    (hfs : ForwardSullivanUnweighted D) :
    ∃ v : Fin n, 3 * (outN D v).card < n := by
  obtain ⟨v, hv⟩ := hfs ⟨⟨0, hn⟩⟩
  refine ⟨v, ?_⟩
  have hdisj_OI : Disjoint (outN D v) (inN D v) := by
    rw [Finset.disjoint_left]
    intro x hxo hxi
    exact isQFree_asym (by decide) hfree (mem_outN.mp hxo) (mem_inN.mp hxi)
  have hdisj_O2 : Disjoint (outN D v) (secondOutN D v) := by
    rw [Finset.disjoint_left]
    intro x hxo hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left _ hxo)
  have hdisj_I2 : Disjoint (inN D v) (secondOutN D v) := by
    rw [Finset.disjoint_left]
    intro x hxi hx2
    obtain ⟨y, hyO, hyx⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx2).1
    exact hfree 3 (by decide) le_rfl v
      ⟨y, mem_outN.mp hyO, ⟨x, mem_outN.mp hyx, ⟨v, mem_inN.mp hxi, rfl⟩⟩⟩
  have hv_not_O : v ∉ outN D v := fun h => isQFree_irrefl (by decide) hfree v (mem_outN.mp h)
  have hv_not_I : v ∉ inN D v := fun h => isQFree_irrefl (by decide) hfree v (mem_inN.mp h)
  have hv_not_2 : v ∉ secondOutN D v := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_singleton_self v))
  let U := outN D v ∪ (inN D v ∪ secondOutN D v)
  have hv_not_U : v ∉ U := by
    simp [U, hv_not_O, hv_not_I, hv_not_2]
  have hU_card : U.card = (outN D v).card + (inN D v).card + (secondOutN D v).card := by
    have hdisj_OU : Disjoint (outN D v) (inN D v ∪ secondOutN D v) :=
      Finset.disjoint_union_right.mpr ⟨hdisj_OI, hdisj_O2⟩
    rw [Finset.card_union_of_disjoint hdisj_OU, Finset.card_union_of_disjoint hdisj_I2, add_assoc]
  have hsub : insert v U ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hv_not_U, hU_card, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- **Full Literal `CH(3)` Closure From General 2-Free `Forward-Sullivan`:**
    Proving `ForwardSullivanUnweighted` for every finite oriented (2-free) digraph (even with
    3-cycles!) closes full literal `CaccettaHaggkvistFixedQ 3`. -/
theorem literal_CH3_of_forwardSullivan
    (hfs : ∀ m : ℕ, ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D 2 → ForwardSullivanUnweighted D) :
    CaccettaHaggkvistFixedQ 3 := by
  refine literal_CH3_of_no_least3 fun r n _ _ ⟨O⟩ => ?_
  have hfree2 : IsQFree O.adj 2 := fun k hk1 hk2 u => O.hfree k hk1 (by omega) u
  obtain ⟨v, hv⟩ := ch3_of_forwardSullivan_threeFree O.hn O.hfree (hfs n O.adj hfree2)
  have hdeg := O.hdeg v
  have hnq := O.hnq
  omega

/-! ### Part 6: Exact Unconditional Razborov 2-Path Bound, `¬TC` Relay Closure, Sink-in-`O_u` `CH(3)`, and `√d`-Sullivan-2 Triangle-Free `CH(3)` -/

/-- In every maximal 3-free digraph (`IsQFree D 3 ∧ ShortReturnComplete D 3`), the second
    out-neighborhood `secondOutN D v` equals `nonN D v` identically. -/
lemma secondOutN_eq_nonN_of_shortReturnComplete {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D]
    (hfree : IsQFree D 3) (hcomplete : ShortReturnComplete D 3) (v : V) :
    secondOutN D v = nonN D v := by
  ext z
  simp only [secondOutN, Finset.mem_sdiff, Finset.mem_biUnion, mem_outN,
    Finset.mem_union, Finset.mem_singleton, mem_nonN, not_or]
  constructor
  · rintro ⟨⟨y, hvy, hyz⟩, hnvz, hzne⟩
    refine ⟨hzne, hnvz, fun hzv => ?_⟩
    exact hfree 3 (by decide) le_rfl v ⟨y, hvy, ⟨z, hyz, ⟨v, hzv, rfl⟩⟩⟩
  · rintro ⟨hzne, hnvz, hnzv⟩
    obtain ⟨y, hvy, hyz⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomplete
      ⟨hzne.symm, hnvz, hnzv⟩
    exact ⟨⟨y, hvy, hyz⟩, hnvz, hzne⟩

private lemma bool5_razborov_ineq (a b c d e : Bool)
    (h1 : ¬ (b = true ∧ c = true)) (h2 : ¬ (d = true ∧ e = true)) (h3 : ¬ (c = true ∧ d = true)) :
    (if a then (1 : ℤ) else 0) + (if b then 1 else 0) + (if d then 1 else 0) +
      (if c && !a then 1 else 0) - 2 * (if a && b then 1 else 0) -
      (if b && d then 1 else 0) - (if e && !b then 1 else 0) +
      (if a && e then 1 else 0) ≤
    1 + (if a && (!b && !c) && d then 1 else 0)
      - (if (!b && !c) && !(a || d) then 1 else 0)
      - (if ((!b && !c) && !a) && e then 1 else 0)
      - (if (c && !a) && e then 1 else 0)
      - (if a && b && d then 1 else 0)
      - (if (a && b) && !(d || e) then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all

/-- **Exact Unconditional Razborov 2-Path Pointwise Bound (Zero Forbidden Subgraphs):**
    For EVERY 3-free digraph `D` on `Fin n` and EVERY 2-path `u → v → w`, exposing the exact
    `O_u ∩ Z_v ∩ O_w` excess and all six exact integer savings sets (zero-slack sharp on
    `C_{3k+1}(1, ..., k)`). -/
theorem exact_razborov_twoPath_bound {n : ℕ} {D : Fin n → Fin n → Prop} [DecidableRel D]
    (hfree : IsQFree D 3) {u v w : Fin n} (huv : D u v) (hvw : D v w) :
    ((outN D u).card : ℤ) + ((outN D v).card : ℤ) + ((outN D w).card : ℤ) +
      razPhi D u v - razPhi D v w +
      (((outN D u ∩ inN D w).card : ℤ) - 3 * ((outN D u ∩ outN D v).card : ℤ))
      ≤ (n : ℤ) + ((outN D u ∩ nonN D v ∩ outN D w).card : ℤ)
        - (((nonN D v \ (outN D u ∪ outN D w)).card : ℤ)
          + (((nonN D v \ outN D u) ∩ inN D w).card : ℤ)
          + (((inN D v \ (outN D u ∪ {u})) ∩ inN D w).card : ℤ)
          + ((outN D u ∩ outN D v ∩ outN D w).card : ℤ)
          + (((outN D u ∩ outN D v) \ (outN D w ∪ inN D w)).card : ℤ)
          + (if D u w then 1 else 0)) := by
  let ind (S : Finset (Fin n)) (x : Fin n) : ℤ := if x ∈ S then 1 else 0
  let L (x : Fin n) : ℤ :=
    ind (outN D u) x + ind (outN D v) x + ind (outN D w) x +
    ind (inN D v \ (outN D u ∪ {u})) x - 2 * ind (outN D u ∩ outN D v) x -
    ind (outN D v ∩ outN D w) x - ind (inN D w \ (outN D v ∪ {v})) x +
    ind (outN D u ∩ inN D w) x
  let R (x : Fin n) : ℤ :=
    1 + ind (outN D u ∩ nonN D v ∩ outN D w) x
      - ind (nonN D v \ (outN D u ∪ outN D w)) x
      - ind ((nonN D v \ outN D u) ∩ inN D w) x
      - ind ((inN D v \ (outN D u ∪ {u})) ∩ inN D w) x
      - ind (outN D u ∩ outN D v ∩ outN D w) x
      - ind ((outN D u ∩ outN D v) \ (outN D w ∪ inN D w)) x
  have hsum_ind : ∀ S : Finset (Fin n), ∑ x : Fin n, ind S x = (S.card : ℤ) := fun S => by
    simp [ind]
  have hL_sum : ∑ x : Fin n, L x =
      ((outN D u).card : ℤ) + ((outN D v).card : ℤ) + ((outN D w).card : ℤ) +
      razPhi D u v - razPhi D v w +
      (((outN D u ∩ inN D w).card : ℤ) - 3 * ((outN D u ∩ outN D v).card : ℤ)) := by
    unfold L razPhi
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_ind]
    ring
  have hR_sum : ∑ x : Fin n, R x =
      (n : ℤ) + ((outN D u ∩ nonN D v ∩ outN D w).card : ℤ)
      - (((nonN D v \ (outN D u ∪ outN D w)).card : ℤ)
        + (((nonN D v \ outN D u) ∩ inN D w).card : ℤ)
        + (((inN D v \ (outN D u ∪ {u})) ∩ inN D w).card : ℤ)
        + ((outN D u ∩ outN D v ∩ outN D w).card : ℤ)
        + (((outN D u ∩ outN D v) \ (outN D w ∪ inN D w)).card : ℤ)) := by
    unfold R
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum_ind]
    ring
  have hirr : ∀ a, ¬ D a a := isQFree_irrefl (by decide) hfree
  have hasym : ∀ {a b}, D a b → ¬ D b a := fun h => isQFree_asym (by decide) hfree h
  have hno3 : ∀ {a b c}, D a b → D b c → ¬ D c a :=
    fun {a b c} hab hbc hca => hfree 3 (by decide) le_rfl a ⟨b, hab, ⟨c, hbc, ⟨a, hca, rfl⟩⟩⟩
  have hne_uv : u ≠ v := fun h => hirr u (h ▸ huv)
  have hne_vw : v ≠ w := fun h => hirr v (h ▸ hvw)
  have hne_uw : u ≠ w := fun h => hasym huv (h ▸ hvw)
  have hnwu : ¬ D w u := fun h => hno3 huv hvw h
  have hLu : L u = if D u w then -1 else 0 := by
    by_cases huw : D u w <;>
      simp [L, ind, mem_outN, mem_inN, hirr u, hasym huv, hnwu, huv, hne_uv, huw]
  have hRu : R u = 1 := by
    simp [R, ind, mem_outN, mem_inN, mem_nonN, hirr u, hasym huv, huv]
  have hLv : L v = 2 := by
    simp [L, ind, mem_outN, mem_inN, huv, hvw, hirr v, hasym hvw]
  have hRv : R v = 1 := by
    simp [R, ind, mem_outN, mem_inN, mem_nonN, hirr v]
  have hLw : L w = if D u w then 0 else 1 := by
    by_cases huw : D u w <;>
      simp [L, ind, mem_outN, mem_inN, hvw, hirr w, hasym hvw, huw]
  have hRw : R w = if D u w then 0 else 1 := by
    by_cases huw : D u w <;>
      simp [R, ind, mem_outN, mem_inN, mem_nonN, hvw, hirr w, hasym hvw, huw]
  have hpt : ∀ x : Fin n, x ≠ u → x ≠ v → x ≠ w → L x ≤ R x := by
    intro x hxu hxv _hxw
    let bu : Bool := decide (D u x)
    let bv : Bool := decide (D v x)
    let bvi : Bool := decide (D x v)
    let bw : Bool := decide (D w x)
    let bwi : Bool := decide (D x w)
    have h1 : ¬ (bv = true ∧ bvi = true) := by
      rintro ⟨h1, h2⟩; exact hasym (of_decide_eq_true h1) (of_decide_eq_true h2)
    have h2 : ¬ (bw = true ∧ bwi = true) := by
      rintro ⟨h1, h2⟩; exact hasym (of_decide_eq_true h1) (of_decide_eq_true h2)
    have h3 : ¬ (bvi = true ∧ bw = true) := by
      rintro ⟨h1, h2⟩; exact hno3 hvw (of_decide_eq_true h2) (of_decide_eq_true h1)
    have hL_eq : L x =
        (if bu then (1 : ℤ) else 0) + (if bv then 1 else 0) + (if bw then 1 else 0) +
        (if bvi && !bu then 1 else 0) - 2 * (if bu && bv then 1 else 0) -
        (if bv && bw then 1 else 0) - (if bwi && !bv then 1 else 0) +
        (if bu && bwi then 1 else 0) := by
      simp only [L, ind, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_singleton, mem_outN, mem_inN, hxu, hxv, or_false, bu, bv, bvi, bw, bwi,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    have hR_eq : R x =
        1 + (if bu && (!bv && !bvi) && bw then (1 : ℤ) else 0)
          - (if (!bv && !bvi) && !(bu || bw) then 1 else 0)
          - (if ((!bv && !bvi) && !bu) && bwi then 1 else 0)
          - (if (bvi && !bu) && bwi then 1 else 0)
          - (if bu && bv && bw then 1 else 0)
          - (if (bu && bv) && !(bw || bwi) then 1 else 0) := by
      have hxvT : (x ≠ v) = True := propext (iff_true_intro hxv)
      simp only [R, ind, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_singleton, mem_outN, mem_inN, mem_nonN, hxu, hxvT,
        bu, bv, bvi, bw, bwi, Bool.and_eq_true, Bool.or_eq_false_iff, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not, not_or, and_assoc,
        not_false_eq_true, true_and]
    rw [hL_eq, hR_eq]
    exact bool5_razborov_ineq bu bv bvi bw bwi h1 h2 h3
  let T : Finset (Fin n) := {u, v, w}
  have h1 : u ∉ ({v, w} : Finset (Fin n)) := by simp [hne_uv, hne_uw]
  have h2 : v ∉ ({w} : Finset (Fin n)) := by simp [hne_vw]
  have hT_L : ∑ x ∈ T, L x = if D u w then 1 else 3 := by
    simp only [T, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, hLu, hLv, hLw]
    split_ifs <;> ring
  have hT_R : ∑ x ∈ T, R x = if D u w then 2 else 3 := by
    simp only [T, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, hRu, hRv, hRw]
    split_ifs <;> ring
  have hcompl : ∑ x ∈ Tᶜ, L x ≤ ∑ x ∈ Tᶜ, R x := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hnotT : x ∉ T := Finset.mem_compl.mp hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotT
    exact hpt x hnotT.1 hnotT.2.1 hnotT.2.2
  rw [← hL_sum, ← Finset.sum_add_sum_compl T L]
  have hR_split : ∑ x : Fin n, R x = ∑ x ∈ T, R x + ∑ x ∈ Tᶜ, R x :=
    (Finset.sum_add_sum_compl T R).symm
  rw [hT_L]
  rw [hT_R] at hR_split
  split_ifs at hT_L hR_split ⊢ <;> linarith

/-- **Exact `¬OutPend` Monotonicity Inside `inN D w`:**
    In any 3-free digraph avoiding induced `Out-Pendant`, for every vertex `w` and every arc
    `x → v` inside `inN D w`, we have `outN D v ∩ nonN D w ⊆ outN D x ∩ nonN D w`. -/
lemma outN_inter_nonN_mono_of_not_outPendant {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D]
    (hfree : IsQFree D 3) (hnoOut : ¬ HasInducedOutPendant D)
    {w x v : V} (hxw : D x w) (hvw : D v w) (hxv : D x v) :
    outN D v ∩ nonN D w ⊆ outN D x ∩ nonN D w := by
  intro z hz
  have hvz : D v z := mem_outN.mp (Finset.mem_inter.mp hz).1
  have hzw : NonAdj D z w := by
    have h := mem_nonN.mp (Finset.mem_inter.mp hz).2
    exact ⟨h.1, h.2.2, h.2.1⟩
  refine Finset.mem_inter.mpr ⟨mem_outN.mpr ?_, (Finset.mem_inter.mp hz).2⟩
  by_contra hnxz
  have hnzx : ¬ D z x := fun h => hfree 3 (by decide) le_rfl x ⟨v, hxv, ⟨z, hvz, ⟨x, h, rfl⟩⟩⟩
  have hne_zx : z ≠ x := fun h => isQFree_asym (by decide) hfree hxv (h ▸ hvz)
  exact hnoOut ⟨x, v, w, z, hxv, hvw, hxw, hvz, ⟨hne_zx, hnzx, hnxz⟩, hzw⟩

/-- **2-Step Relay Closure in Out-Neighborhoods of 3-Free `¬TC` Digraphs:**
    In any 3-free digraph avoiding induced `Twisted Circle`, every 2-step relay `w → c → x`
    between non-adjacent `w, x ∈ O_v` lies inside `O_v`. In particular, on maximal 3-free `¬TC`
    digraphs, every induced out-neighborhood `D[O_v]` is itself `ShortReturnComplete`. -/
lemma relay_mem_outN_of_not_tc {V : Type*} {D : V → V → Prop}
    (hfree : IsQFree D 3) (hnoTC : ¬ HasInducedTwistedCircle D)
    {v w x c : V} (hvw : D v w) (hvx : D v x) (hwx : NonAdj D w x)
    (hwc : D w c) (hcx : D c x) :
    D v c := by
  by_contra hnvc
  have hncv : ¬ D c v := fun h => hfree 3 (by decide) le_rfl v ⟨w, hvw, ⟨c, hwc, ⟨v, h, rfl⟩⟩⟩
  have hne_vc : v ≠ c := fun h => isQFree_asym (by decide) hfree hvw (h ▸ hwc)
  exact hnoTC ⟨v, w, c, x, hvw, hwc, hvx, hcx, ⟨hne_vc, hnvc, hncv⟩, hwx⟩

/-- **Transpose 2-Step Relay Closure in In-Neighborhoods of 3-Free `¬TC` Digraphs:**
    Every 2-step relay `w → c → x` between non-adjacent `w, x ∈ I_v` lies inside `I_v`. -/
lemma relay_mem_inN_of_not_tc {V : Type*} {D : V → V → Prop}
    (hfree : IsQFree D 3) (hnoTC : ¬ HasInducedTwistedCircle D)
    {v w x c : V} (hwv : D w v) (hxv : D x v) (hwx : NonAdj D w x)
    (hwc : D w c) (hcx : D c x) :
    D c v :=
  relay_mem_outN_of_not_tc (isQFree_revAdj hfree)
    (fun htc => hnoTC (hasInducedTwistedCircle_revAdj_iff.mp htc))
    (v := v) (w := x) (x := w) (c := c) hxv hwv ⟨hwx.1.symm, hwx.2.1, hwx.2.2⟩ hcx hwc

/-- **Unconditional `CH(3)` for Every 3-Free `¬TC` Digraph Where Every `O_u` Has a Sink
    (Zero `¬InPend`, Zero `¬OutPend`, Zero Maximality Needed):**
    In particular, closes every locally acyclic 3-free `¬TC` digraph unconditionally. -/
theorem ch3_of_not_tc_sink_in_outN {n : ℕ} (hn : 0 < n)
    {D : Fin n → Fin n → Prop} [DecidableRel D]
    (hfree : IsQFree D 3) (hnoTC : ¬ HasInducedTwistedCircle D)
    (hsink : ∀ u : Fin n, ∃ v ∈ outN D u, outN D u ∩ outN D v = ∅) :
    ∃ v : Fin n, 3 * (outN D v).card < n := by
  by_contra hall
  push Not at hall
  let next : Fin n → Fin n := fun u => Classical.choose (hsink u)
  have hnext_mem : ∀ u, D u (next u) := fun u => mem_outN.mp (Classical.choose_spec (hsink u)).1
  have hnext_disj : ∀ u, outN D u ∩ outN D (next u) = ∅ := fun u => (Classical.choose_spec (hsink u)).2
  obtain ⟨l, hl_nz, c, hc⟩ := exists_cycle_of_fn hn next
  have harc : ∀ i : Fin l, D (c i) (c (i + 1)) := fun i => by rw [← hc i]; exact hnext_mem (c i)
  have hdisj : ∀ i : Fin l, outN D (c i) ∩ outN D (c (i + 1)) = ∅ := fun i => by
    rw [← hc i]; exact hnext_disj (c i)
  have hstep : ∀ i : Fin l,
      ((outN D (c i)).card : ℤ) + ((outN D (c (i + 1))).card : ℤ) +
      ((outN D (c (i + 2))).card : ℤ) +
      razPhi D (c i) (c (i + 1)) - razPhi D (c (i + 1)) (c (i + 2)) ≤ (n : ℤ) - 1 := by
    intro i
    have huv := harc i
    have hvw : D (c (i + 1)) (c (i + 2)) := by rw [← fin_add_one_add_one]; exact harc (i + 1)
    have hna : NonAdj D (c i) (c (i + 2)) := by
      refine ⟨fun h => isQFree_asym (by decide) hfree huv (h ▸ hvw), ?_, ?_⟩
      · intro huw
        have hmem : c (i + 2) ∈ outN D (c i) ∩ outN D (c (i + 1)) :=
          Finset.mem_inter.mpr ⟨mem_outN.mpr huw, mem_outN.mpr hvw⟩
        rw [hdisj i] at hmem; exact Finset.notMem_empty _ hmem
      · intro hwu
        exact hfree 3 (by decide) le_rfl (c i) ⟨c (i + 1), huv, ⟨c (i + 2), hvw, ⟨c i, hwu, rfl⟩⟩⟩
    have h55 : 3 * (outN D (c i) ∩ outN D (c (i + 1))).card <
        (outN D (c i) ∩ inN D (c (i + 2))).card := by
      rw [hdisj i, Finset.card_empty, Nat.mul_zero]
      exact Finset.card_pos.mpr ⟨c (i + 1), Finset.mem_inter.mpr ⟨mem_outN.mpr huv, mem_inN.mpr hvw⟩⟩
    exact razborov_claim_5_6_core hfree hnoTC huv hvw hna h55
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
  have hshift : ∀ f : Fin l → ℤ, ∑ i : Fin l, f (i + 1) = ∑ i : Fin l, f i := fun f =>
    Equiv.sum_comp (Equiv.addRight (1 : Fin l)) f
  have hshift2 : ∀ f : Fin l → ℤ, ∑ i : Fin l, f (i + 2) = ∑ i : Fin l, f i := fun f =>
    Equiv.sum_comp (Equiv.addRight (2 : Fin l)) f
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have hs1 := hshift (fun i => ((outN D (c i)).card : ℤ))
  have hs2 := hshift2 (fun i => ((outN D (c i)).card : ℤ))
  have hs3 : ∑ i : Fin l, razPhi D (c (i + 1)) (c (i + 2)) =
      ∑ i : Fin l, razPhi D (c i) (c (i + 1)) := by
    convert hshift (fun i => razPhi D (c i) (c (i + 1))) using 2 with i
    rw [fin_add_one_add_one]
  rw [hs1, hs2, hs3] at hsum_le
  have hdeg_sum : (l : ℤ) * (n : ℤ) ≤ 3 * ∑ i : Fin l, ((outN D (c i)).card : ℤ) := by
    rw [Finset.mul_sum]
    calc (l : ℤ) * (n : ℤ) = ∑ _i : Fin l, (n : ℤ) := by simp
      _ ≤ ∑ i : Fin l, 3 * ((outN D (c i)).card : ℤ) := Finset.sum_le_sum fun i _ => by
          have := hall (c i); omega
  have hl_pos : (0 : ℤ) < (l : ℤ) := by exact_mod_cast NeZero.pos l
  nlinarith

/-- **Literal `CH(3)` for Every `¬TC` Digraph Where Every `O_u` Has a Sink.** -/
theorem literal_CH3_of_not_tc_sink_in_outN {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (_hr : 0 < r) (hnr : n ≤ 3 * r)
    (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r)
    (hnoTC : ¬ HasInducedTwistedCircle (chAdj G n))
    (hsink : ∀ u : Fin n, ∃ v ∈ outN (chAdj G n) u, outN (chAdj G n) u ∩ outN (chAdj G n) v = ∅) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hnocyc
  have hfree := ch_noCycle_to_isQFree hloop hnocyc
  obtain ⟨v, hv⟩ := ch3_of_not_tc_sink_in_outN hn hfree hnoTC hsink
  have hdeg := ch_minOutdeg_to_finset_card hmin v
  omega

/-- **Upgraded Minimal Counterexample Anatomy (`TC` or Sinkless `O_u`):**
    Every `LeastLiteralCHCounterexample 3 r n` either contains an induced `Twisted Circle`,
    or has a vertex `u` whose out-neighborhood `O_u` has no sink (hence contains a directed
    `4+`-cycle inside `O_u`). -/
theorem exists_tc_or_sinkless_outN_of_least3 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 3 r n) :
    HasInducedTwistedCircle O.adj ∨
      ∃ u : Fin n, ∀ v ∈ outN O.adj u, (outN O.adj u ∩ outN O.adj v).Nonempty := by
  by_cases htc : HasInducedTwistedCircle O.adj
  · exact Or.inl htc
  · right
    by_contra hall
    push Not at hall
    have hsink : ∀ u : Fin n, ∃ v ∈ outN O.adj u, outN O.adj u ∩ outN O.adj v = ∅ := fun u => by
      obtain ⟨v, hv, hemp⟩ := hall u
      exact ⟨v, hv, hemp⟩
    obtain ⟨v, hv⟩ := ch3_of_not_tc_sink_in_outN O.hn O.hfree htc hsink
    have hdeg := O.hdeg v
    have hnq := O.hnq
    omega

/-- **Exact `√d`-Weighted Sullivan-2 Identity (Every Sourceless Finite Digraph):**
    With `d x = |inN D x| > 0`, `e x = |outN D x|`, `b x = |inN D x| + |secondOutN (revAdj D) x|`:
    `∑ x, √(d x) * (b x - 2 * e x) = ∑_{y → x} (1 / √(d x)) * ((√(d x) - √(d y))² + (b x - d x - d y))`. -/
theorem sqrt_sullivan2_exact_identity {n : ℕ} {D : Fin n → Fin n → Prop} [DecidableRel D]
    (hin : ∀ x : Fin n, 0 < (inN D x).card) :
    let d : Fin n → ℝ := fun x => ((inN D x).card : ℝ)
    let e : Fin n → ℝ := fun x => ((outN D x).card : ℝ)
    let b : Fin n → ℝ := fun x =>
      ((inN D x).card : ℝ) + ((secondOutN (revAdj D) x).card : ℝ)
    ∑ x : Fin n, Real.sqrt (d x) * (b x - 2 * e x) =
      ∑ x : Fin n, ∑ y ∈ inN D x,
        (1 / Real.sqrt (d x)) * ((Real.sqrt (d x) - Real.sqrt (d y)) ^ 2 + (b x - d x - d y)) := by
  intro d e b
  have hd_pos : ∀ x : Fin n, 0 < d x := fun x => Nat.cast_pos.mpr (hin x)
  have hsq_pos : ∀ x : Fin n, 0 < Real.sqrt (d x) := fun x => Real.sqrt_pos.mpr (hd_pos x)
  have hterm : ∀ x : Fin n, ∀ y ∈ inN D x,
      (1 / Real.sqrt (d x)) * ((Real.sqrt (d x) - Real.sqrt (d y)) ^ 2 + (b x - d x - d y)) =
      b x / Real.sqrt (d x) - 2 * Real.sqrt (d y) := by
    intro x y _
    have hsx : Real.sqrt (d x) ≠ 0 := (hsq_pos x).ne'
    have hdx : Real.sqrt (d x) ^ 2 = d x := Real.sq_sqrt (hd_pos x).le
    have hdy : Real.sqrt (d y) ^ 2 = d y := Real.sq_sqrt (hd_pos y).le
    have hexp : (Real.sqrt (d x) - Real.sqrt (d y)) ^ 2 + (b x - d x - d y) =
        b x - 2 * Real.sqrt (d x) * Real.sqrt (d y) := by
      have h1 : (Real.sqrt (d x) - Real.sqrt (d y)) ^ 2 =
          Real.sqrt (d x) ^ 2 - 2 * Real.sqrt (d x) * Real.sqrt (d y) + Real.sqrt (d y) ^ 2 := by ring
      rw [h1, hdx, hdy]; ring
    rw [hexp]
    field_simp [hsx]
  have hrhs :
      ∑ x : Fin n, ∑ y ∈ inN D x,
        (1 / Real.sqrt (d x)) * ((Real.sqrt (d x) - Real.sqrt (d y)) ^ 2 + (b x - d x - d y)) =
      (∑ x : Fin n, ∑ _y ∈ inN D x, b x / Real.sqrt (d x)) -
        2 * (∑ x : Fin n, ∑ y ∈ inN D x, Real.sqrt (d y)) := by
    calc ∑ x : Fin n, ∑ y ∈ inN D x,
            (1 / Real.sqrt (d x)) * ((Real.sqrt (d x) - Real.sqrt (d y)) ^ 2 + (b x - d x - d y))
        = ∑ x : Fin n, ∑ y ∈ inN D x, (b x / Real.sqrt (d x) - 2 * Real.sqrt (d y)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y hy => hterm x y hy
      _ = (∑ x : Fin n, ∑ _y ∈ inN D x, b x / Real.sqrt (d x)) -
            ∑ x : Fin n, ∑ y ∈ inN D x, 2 * Real.sqrt (d y) := by
          simp only [Finset.sum_sub_distrib]
      _ = (∑ x : Fin n, ∑ _y ∈ inN D x, b x / Real.sqrt (d x)) -
            2 * (∑ x : Fin n, ∑ y ∈ inN D x, Real.sqrt (d y)) := by
          congr 1; simp only [← Finset.mul_sum]
  rw [hrhs]
  have hpart1 : ∑ x : Fin n, ∑ _y ∈ inN D x, b x / Real.sqrt (d x) =
      ∑ x : Fin n, Real.sqrt (d x) * b x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hsx : Real.sqrt (d x) ≠ 0 := (hsq_pos x).ne'
    have hdx : Real.sqrt (d x) ^ 2 = d x := Real.sq_sqrt (hd_pos x).le
    change d x * (b x / Real.sqrt (d x)) = Real.sqrt (d x) * b x
    have hmul : d x * (b x / Real.sqrt (d x)) = (d x / Real.sqrt (d x)) * b x := by ring
    have hdiv : d x / Real.sqrt (d x) = Real.sqrt (d x) := by
      rw [div_eq_iff hsx, ← sq, hdx]
    rw [hmul, hdiv]
  have hpart2 : ∑ x : Fin n, ∑ y ∈ inN D x, Real.sqrt (d y) =
      ∑ y : Fin n, Real.sqrt (d y) * e y := by
    have h1 : ∀ x : Fin n, ∑ y ∈ inN D x, Real.sqrt (d y) =
        ∑ y : Fin n, if D y x then Real.sqrt (d y) else 0 := fun x => by
      rw [← Finset.sum_filter]
      rfl
    have h2 : ∀ y : Fin n, Real.sqrt (d y) * e y =
        ∑ x : Fin n, if D y x then Real.sqrt (d y) else 0 := fun y => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hfeq : Finset.univ.filter (fun x => D y x) = outN D y := by ext x; simp [mem_outN]
      rw [hfeq]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  rw [hpart1, hpart2]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- **Unconditional `CH(3)` for Every 3-Free Digraph Without Transitive Triangles
    (Allowing Arbitrary `Twisted Circle`s):**
    Direct consequence of `sqrt_sullivan2_exact_identity` and source-deletion induction. -/
theorem ch3_of_no_transitiveTriangle :
    ∀ n : ℕ, 0 < n → ∀ (D : Fin n → Fin n → Prop) [DecidableRel D],
      IsQFree D 3 → (∀ a b c : Fin n, ¬ (D a b ∧ D b c ∧ D a c)) →
      ∃ v : Fin n, 3 * (outN D v).card < n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn D _ hfree hnotri
    by_cases hsrc : ∃ v : Fin n, (inN D v).card = 0
    · obtain ⟨v0, hv0⟩ := hsrc
      by_cases hn1 : n = 1
      · refine ⟨v0, ?_⟩
        have h0 : (outN D v0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu
          have hvu : D v0 u := mem_outN.mp hu
          have hne : v0 ≠ u := fun h => isQFree_irrefl (by decide) hfree v0 (h ▸ hvu)
          have hlt := v0.isLt; have hlt2 := u.isLt; exact hne (Fin.ext (by omega))
        omega
      · let S : Finset (Fin n) := Finset.univ.erase v0
        have hScard : S.card = n - 1 := by simp [S]
        have hm_pos : 0 < S.card := by omega
        let e : Fin S.card ≃ {x : Fin n // x ∈ S} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
        let D' : Fin S.card → Fin S.card → Prop := fun a b => D (e a).1 (e b).1
        have hfree' : IsQFree D' 3 := by
          simpa [D'] using isQFree_transport e.symm (isQFree_subtype hfree (· ∈ S))
        have hnotri' : ∀ a b c : Fin S.card, ¬ (D' a b ∧ D' b c ∧ D' a c) := fun a b c h =>
          hnotri (e a).1 (e b).1 (e c).1 h
        obtain ⟨a, ha⟩ := ih S.card (by omega) hm_pos D' hfree' hnotri'
        have hcard_eq : (outN D' a).card = (outN D (e a).1).card := by
          have himg : (outN D' a).image (fun b : Fin S.card => (e b).1) = outN D (e a).1 := by
            ext u
            simp only [Finset.mem_image, mem_outN]
            constructor
            · rintro ⟨b, hab, rfl⟩; exact hab
            · intro hau
              have hu_ne : u ≠ v0 := by
                intro hEq
                subst hEq
                have hmem : (e a).1 ∈ inN D u := mem_inN.mpr hau
                have := Finset.card_pos.mpr ⟨(e a).1, hmem⟩
                omega
              exact ⟨e.symm ⟨u, Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ u⟩⟩,
                by simpa [D'] using hau, by simp⟩
          rw [← himg, Finset.card_image_of_injective _ (fun b1 b2 h => e.injective (Subtype.ext h))]
        rw [hcard_eq] at ha
        exact ⟨(e a).1, by omega⟩
    · push Not at hsrc
      have hin : ∀ x : Fin n, 0 < (inN D x).card := fun x => Nat.pos_of_ne_zero (hsrc x)
      have hid := sqrt_sullivan2_exact_identity hin
      dsimp only at hid
      have hsub : ∀ x : Fin n, ∀ y ∈ inN D x, inN D y ⊆ secondOutN (revAdj D) x := by
        intro x y hy z hz
        have hyx : D y x := mem_inN.mp hy
        have hzy : D z y := mem_inN.mp hz
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · exact Finset.mem_biUnion.mpr ⟨y, mem_outN.mpr hyx, mem_outN.mpr hzy⟩
        · simp only [Finset.mem_union, mem_outN, Finset.mem_singleton, revAdj, not_or]
          exact ⟨fun hzx => hnotri z y x ⟨hzy, hyx, hzx⟩,
            fun hzx => isQFree_asym (by decide) hfree hzy (hzx ▸ hyx)⟩
      have hnn : 0 ≤ ∑ x : Fin n,
          Real.sqrt ((inN D x).card : ℝ) *
            ((((inN D x).card : ℝ) + ((secondOutN (revAdj D) x).card : ℝ)) -
              2 * ((outN D x).card : ℝ)) := by
        rw [hid]
        refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y hy => ?_
        have h1 : (0 : ℝ) ≤ 1 / Real.sqrt ((inN D x).card : ℝ) :=
          div_nonneg zero_le_one (Real.sqrt_nonneg _)
        have h2 : (0 : ℝ) ≤ (Real.sqrt ((inN D x).card : ℝ) - Real.sqrt ((inN D y).card : ℝ)) ^ 2 :=
          sq_nonneg _
        have h3 : ((inN D y).card : ℝ) ≤ ((secondOutN (revAdj D) x).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (hsub x y hy)
        exact mul_nonneg h1 (by linarith)
      have hex : ∃ x : Fin n,
          2 * (outN D x).card ≤ (inN D x).card + (secondOutN (revAdj D) x).card := by
        by_contra hall
        push Not at hall
        have hneg : ∑ x : Fin n,
            Real.sqrt ((inN D x).card : ℝ) *
              ((((inN D x).card : ℝ) + ((secondOutN (revAdj D) x).card : ℝ)) -
                2 * ((outN D x).card : ℝ)) < 0 := by
          have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          have hlt0 : ∑ x : Fin n,
              Real.sqrt ((inN D x).card : ℝ) *
                ((((inN D x).card : ℝ) + ((secondOutN (revAdj D) x).card : ℝ)) -
                  2 * ((outN D x).card : ℝ)) < ∑ _x : Fin n, (0 : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty hne fun x _ => ?_
            have hsq : 0 < Real.sqrt ((inN D x).card : ℝ) :=
              Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hin x))
            have hlt : ((inN D x).card : ℝ) + ((secondOutN (revAdj D) x).card : ℝ) <
                2 * ((outN D x).card : ℝ) := by exact_mod_cast hall x
            exact mul_neg_of_pos_of_neg hsq (by linarith)
          simpa using hlt0
        linarith
      obtain ⟨x, hx⟩ := hex
      refine ⟨x, ?_⟩
      have hdisj_OI : Disjoint (outN D x) (inN D x) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact isQFree_asym (by decide) hfree (mem_outN.mp h1) (mem_inN.mp h2)
      have hdisj_O2 : Disjoint (outN D x) (secondOutN (revAdj D) x) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h2).1
        have hyx : revAdj D x y := mem_outN.mp hy
        have hzy' : revAdj D y z := mem_outN.mp hzy
        exact hfree 3 (by decide) le_rfl x ⟨z, mem_outN.mp h1, ⟨y, hzy', ⟨x, hyx, rfl⟩⟩⟩
      have hdisj_I2 : Disjoint (inN D x) (secondOutN (revAdj D) x) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        have hzx : D z x := mem_inN.mp h1
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ (mem_outN.mpr (show revAdj D x z from hzx)))
      have hxO : x ∉ outN D x := fun h => isQFree_irrefl (by decide) hfree x (mem_outN.mp h)
      have hxI : x ∉ inN D x := fun h => isQFree_irrefl (by decide) hfree x (mem_inN.mp h)
      have hx2 : x ∉ secondOutN (revAdj D) x := fun h =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_singleton_self x))
      let U := outN D x ∪ (inN D x ∪ secondOutN (revAdj D) x)
      have hxU : x ∉ U := by simp [U, hxO, hxI, hx2]
      have hU_card : U.card = (outN D x).card + (inN D x).card + (secondOutN (revAdj D) x).card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_OI, hdisj_O2⟩),
          Finset.card_union_of_disjoint hdisj_I2, add_assoc]
      have hle := Finset.card_le_card (Finset.subset_univ (insert x U))
      rw [Finset.card_insert_of_notMem hxU, hU_card, Finset.card_univ, Fintype.card_fin] at hle
      omega

/-- **Literal `CH(3)` for Every Digraph Without Transitive Triangles (Allowing `Twisted Circle`s).** -/
theorem literal_CH3_of_no_transitiveTriangle {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (_hr : 0 < r) (hnr : n ≤ 3 * r)
    (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r)
    (hnotri : ∀ a b c : Fin n, ¬ (chAdj G n a b ∧ chAdj G n b c ∧ chAdj G n a c)) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hnocyc
  have hfree := ch_noCycle_to_isQFree hloop hnocyc
  obtain ⟨v, hv⟩ := ch3_of_no_transitiveTriangle n hn (chAdj G n) hfree hnotri
  have hdeg := ch_minOutdeg_to_finset_card hmin v
  omega

/-! ### Part 7: 1-Subgraph Razborov Collapse Reduction (`Maximal 3-Free ∧ ¬TC ⟹ HasPiece4`) -/

/-- Local Razborov-freeness on every out-neighborhood `O_v` (obtained automatically on any
    minimum-order counterexample by hereditary maximality `relay_mem_outN_of_not_tc`). -/
def LocalOutPendantFree {V : Type*} (D : V → V → Prop) : Prop :=
  (∀ v a b c y : V, D v a → D v b → D v c → D v y →
    ¬ (D a b ∧ D b c ∧ D a c ∧ D y b ∧ NonAdj D y a ∧ NonAdj D y c)) ∧
  (∀ v a b c y : V, D v a → D v b → D v c → D v y →
    ¬ (D a b ∧ D b c ∧ D a c ∧ D b y ∧ NonAdj D y a ∧ NonAdj D y c))

/-- **Common-Witness Lemma inside `O_v`:**
    In a maximal 3-free `¬TC` digraph `D` with `LocalOutPendantFree D`, for any `v` and
    `a, b, c, w ∈ O_v` with `a → b`, `a ⊥ c`, `b ⊥ c`, `a → w → c`, we have `b → w`. -/
lemma common_witness_in_outN {V : Type*} {D : V → V → Prop}
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hloc : LocalOutPendantFree D)
    {v a b c w : V} (hva : D v a) (hvb : D v b) (hvc : D v c) (hvw : D v w)
    (hab : D a b) (hac : NonAdj D a c) (hbc : NonAdj D b c)
    (haw : D a w) (hwc : D w c) :
    D b w := by
  have hne_wb : w ≠ b := fun h => hbc.2.1 (h ▸ hwc)
  have hnwb : ¬ D w b := fun hwb =>
    hloc.2 v a w b c hva hvw hvb hvc ⟨haw, hwb, hab, hwc, hac.symm, hbc.symm⟩
  by_contra hnbw
  have hwb_na : NonAdj D w b := ⟨hne_wb, hnwb, hnbw⟩
  obtain ⟨x, hwx, hxb⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp hwb_na
  have hax : D a x := relay_mem_outN_of_not_tc hfree hnoTC haw hab hwb_na hwx hxb
  have hvx : D v x := relay_mem_outN_of_not_tc hfree hnoTC hvw hvb hwb_na hwx hxb
  have hne_xc : x ≠ c := fun h => hbc.2.2 (h ▸ hxb)
  by_cases hxc : D x c
  · exact hloc.2 v a x b c hva hvx hvb hvc ⟨hax, hxb, hab, hxc, hac.symm, hbc.symm⟩
  · by_cases hcx : D c x
    · exact hloc.1 v a x b c hva hvx hvb hvc ⟨hax, hxb, hab, hcx, hac.symm, hbc.symm⟩
    · exact hloc.2 v a w x c hva hvw hvx hvc ⟨haw, hwx, hax, hwc, hac.symm, ⟨hne_xc.symm, hcx, hxc⟩⟩

/-- Induced 4-cycle `v1 → v2 → v3 → v4 → v1` inside `O_h` with `s → h` hitting `v1, v2` only. -/
def HasTwoVertexInSplit {V : Type*} (D : V → V → Prop) : Prop :=
  ∃ s h v1 v2 v3 v4 : V,
    D s h ∧ D h v1 ∧ D h v2 ∧ D h v3 ∧ D h v4 ∧
    D v1 v2 ∧ D v2 v3 ∧ D v3 v4 ∧ D v4 v1 ∧
    NonAdj D v1 v3 ∧ NonAdj D v2 v4 ∧
    D s v1 ∧ D s v2 ∧ NonAdj D s v3 ∧ NonAdj D s v4

/-- Induced 4-cycle `v1 → v2 → v3 → v4 → v1` inside `O_h` with `s → h` hitting `v1` only. -/
def HasOneVertexInSplit {V : Type*} (D : V → V → Prop) : Prop :=
  ∃ s h v1 v2 v3 v4 : V,
    D s h ∧ D h v1 ∧ D h v2 ∧ D h v3 ∧ D h v4 ∧
    D v1 v2 ∧ D v2 v3 ∧ D v3 v4 ∧ D v4 v1 ∧
    NonAdj D v1 v3 ∧ NonAdj D v2 v4 ∧
    D s v1 ∧ NonAdj D s v2 ∧ NonAdj D s v3 ∧ NonAdj D s v4

/-- Every induced `Out-Pendant` in a maximal 3-free `¬TC` digraph produces either a
    `2-vertex in-split` or a `1-vertex in-split`. -/
lemma exists_inSplit_of_outPendant {V : Type*} {D : V → V → Prop}
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hout : HasInducedOutPendant D) :
    HasTwoVertexInSplit D ∨ HasOneVertexInSplit D := by
  have hasym : ∀ {a b}, D a b → ¬ D b a := fun h => isQFree_asym (by decide) hfree h
  have hno3 : ∀ {a b c}, D a b → D b c → ¬ D c a :=
    fun {a b c} hab hbc hca => hfree 3 (by decide) le_rfl a ⟨b, hab, ⟨c, hbc, ⟨a, hca, rfl⟩⟩⟩
  rcases hout with ⟨s, h, v1, v3, hsh, hv1, hsv1, hv3, hv3s, hv31⟩
  have hv13 : NonAdj D v1 v3 := hv31.symm
  obtain ⟨v2, h12, h23⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp hv13
  obtain ⟨v4, h34, h41⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp hv31
  have hv2 : D h v2 := relay_mem_outN_of_not_tc hfree hnoTC hv1 hv3 hv13 h12 h23
  have hv4 : D h v4 := relay_mem_outN_of_not_tc hfree hnoTC hv3 hv1 hv31 h34 h41
  have hv24 : NonAdj D v2 v4 :=
    ⟨fun heq => hasym h12 (heq ▸ h41),
     fun h24 => hno3 h12 h24 h41,
     fun h42 => hno3 h23 h34 h42⟩
  have hne_s2 : s ≠ v2 := fun heq => hasym hsh (heq ▸ hv2)
  have hne_s4 : s ≠ v4 := fun heq => hasym hsh (heq ▸ hv4)
  have hn2s : ¬ D v2 s := fun h => hno3 hsh hv2 h
  have hn4s : ¬ D v4 s := fun h => hno3 hsh hv4 h
  by_cases hs2 : D s v2
  · have hns4 : ¬ D s v4 := fun hs4 =>
      hnoTC ⟨s, v2, v3, v4, hs2, h23, hs4, h34, hv3s.symm, hv24⟩
    exact Or.inl ⟨s, h, v1, v2, v3, v4, hsh, hv1, hv2, hv3, hv4, h12, h23, h34, h41,
      hv13, hv24, hsv1, hs2, hv3s.symm, ⟨hne_s4, hns4, hn4s⟩⟩
  · by_cases hs4 : D s v4
    · exact Or.inl ⟨s, h, v4, v1, v2, v3, hsh, hv4, hv1, hv2, hv3, h41, h12, h23, h34,
        hv24.symm, hv13, hs4, hsv1, ⟨hne_s2, hs2, hn2s⟩, hv3s.symm⟩
    · exact Or.inr ⟨s, h, v1, v2, v3, v4, hsh, hv1, hv2, hv3, hv4, h12, h23, h34, h41,
        hv13, hv24, hsv1, ⟨hne_s2, hs2, hn2s⟩, hv3s.symm, ⟨hne_s4, hs4, hn4s⟩⟩

/-- **No 2-Vertex `in-split` under `LocalOutPendantFree`:**
    In any maximal 3-free `¬TC` digraph whose proper out-neighborhoods avoid `In-Pendant` and
    `Out-Pendant`, NO `2-vertex in-split` exists (`|O_s ∩ C| ∈ {0, 1, 4}` for every `s → h`
    and induced 4-cycle `C ⊆ O_h`). -/
theorem no_twoVertex_inSplit_of_local_free {V : Type*} {D : V → V → Prop}
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hloc : LocalOutPendantFree D) :
    ¬ HasTwoVertexInSplit D := by
  have hasym : ∀ {a b}, D a b → ¬ D b a := fun h => isQFree_asym (by decide) hfree h
  have hno3 : ∀ {a b c}, D a b → D b c → ¬ D c a :=
    fun {a b c} hab hbc hca => hfree 3 (by decide) le_rfl a ⟨b, hab, ⟨c, hbc, ⟨a, hca, rfl⟩⟩⟩
  rintro ⟨v5, v0, v1, v2, v3, v4, h50, h01, h02, h03, h04, h12, h23, h34, h41,
    h13, h24, h51, h52, h53, h54⟩
  obtain ⟨q, h3q, hq5⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp h53.symm
  have hq0 : NonAdj D q v0 :=
    ⟨fun h => hasym h50 (h ▸ hq5), fun h => hno3 h03 h3q h, fun h => hno3 h50 h hq5⟩
  have hq2 : NonAdj D q v2 :=
    ⟨fun h => hasym h52 (h ▸ hq5), fun h => hno3 h23 h3q h, fun h => hno3 h52 h hq5⟩
  have hq1 : NonAdj D q v1 := by
    refine ⟨fun h => hasym h51 (h ▸ hq5), ?_, fun h => hno3 h51 h hq5⟩
    intro hq1_a
    exact hnoTC ⟨v0, v3, q, v1, h03, h3q, h01, hq1_a, hq0.symm, h13.symm⟩
  have hq4 : NonAdj D q v4 := by
    refine ⟨fun h => h54.2.2 (h ▸ hq5), ?_, ?_⟩
    · intro hq4_a; exact hnoTC ⟨q, v5, v0, v4, hq5, h50, hq4_a, h04, hq0, h54⟩
    · intro h4q_a; exact hnoTC ⟨v4, q, v5, v1, h4q_a, hq5, h41, h51, h54.symm, hq1⟩
  obtain ⟨b, hqb, hb4⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp hq4
  have h3b : D v3 b := by
    have hnb3 : ¬ D b v3 := fun h => hno3 h3q hqb h
    have hne_3b : v3 ≠ b := fun h => hasym h3q (h ▸ hqb)
    by_contra hn3b
    exact hnoTC ⟨v3, q, b, v4, h3q, hqb, h34, hb4, ⟨hne_3b, hn3b, hnb3⟩, hq4⟩
  have h5b : NonAdj D v5 b := by
    have hne_5b : v5 ≠ b := fun h => h54.2.1 (h ▸ hb4)
    refine ⟨hne_5b, ?_, ?_⟩
    · intro h5b_a
      have h2b : D v2 b := by
        have hnb2 : ¬ D b v2 := fun h => hno3 h23 h3b h
        have hne_2b : v2 ≠ b := fun h => h24.2.1 (h ▸ hb4)
        by_contra hn2b
        exact hnoTC ⟨v5, v2, v3, b, h52, h23, h5b_a, h3b, h53, ⟨hne_2b, hn2b, hnb2⟩⟩
      have h1b : NonAdj D v1 b :=
        ⟨fun h => hasym h41 (h ▸ hb4), fun h => hno3 hb4 h41 h, fun h => hno3 h12 h2b h⟩
      exact hnoTC ⟨v5, b, v4, v1, h5b_a, hb4, h51, h41, h54, h1b.symm⟩
    · intro hb5_a
      have hb0 : NonAdj D b v0 :=
        ⟨fun h => hasym h50 (h ▸ hb5_a), fun h => hno3 h03 h3b h, fun h => hno3 h50 h hb5_a⟩
      exact hnoTC ⟨b, v5, v0, v4, hb5_a, h50, hb4, h04, hb0, h54⟩
  have h0b : NonAdj D v0 b := by
    refine ⟨fun h => hasym h03 (h ▸ h3b), ?_, fun h => hno3 h03 h3b h⟩
    intro h0b_a
    exact hnoTC ⟨q, v5, v0, b, hq5, h50, hqb, h0b_a, hq0, h5b⟩
  have h2b : NonAdj D v2 b := by
    refine ⟨fun h => h24.2.1 (h ▸ hb4), ?_, fun h => hno3 h23 h3b h⟩
    intro h2b_a
    exact hnoTC ⟨v0, v2, b, v4, h02, h2b_a, h04, hb4, h0b, h24⟩
  obtain ⟨bp, h5bp, hbpb⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp h5b
  have hqbp : D q bp := by
    have hnbpq : ¬ D bp q := fun h => hno3 hq5 h5bp h
    have hne_qbp : q ≠ bp := fun h => hasym hq5 (h ▸ h5bp)
    by_contra hnqbp
    exact hnoTC ⟨q, v5, bp, b, hq5, h5bp, hqb, hbpb, ⟨hne_qbp, hnqbp, hnbpq⟩, h5b⟩
  have hnbp3 : ¬ D bp v3 := fun h => hno3 h3q hqbp h
  have hnbp0 : ¬ D bp v0 := by
    intro hbp0
    have hn3bp : ¬ D v3 bp := fun h => hno3 h03 h hbp0
    have hne_bp3 : bp ≠ v3 := fun h => hasym h03 (h ▸ hbp0)
    exact hnoTC ⟨bp, v0, v3, b, hbp0, h03, hbpb, h3b, ⟨hne_bp3, hnbp3, hn3bp⟩, h0b⟩
  have hne_0bp : v0 ≠ bp := fun h => h0b.2.1 (h ▸ hbpb)
  have hne_3bp : v3 ≠ bp := fun h => h53.2.1 (h ▸ h5bp)
  have h0bp_iff_3bp : D v0 bp ↔ D v3 bp := by
    constructor
    · intro h0bp; by_contra hn3bp
      exact hnoTC ⟨v0, v3, q, bp, h03, h3q, h0bp, hqbp, hq0.symm, ⟨hne_3bp, hn3bp, hnbp3⟩⟩
    · intro h3bp; by_contra hn0bp
      exact hnoTC ⟨v5, v0, v3, bp, h50, h03, h5bp, h3bp, h53, ⟨hne_0bp, hn0bp, hnbp0⟩⟩
  have hn0bp : ¬ D v0 bp := by
    intro h0bp
    have h3bp : D v3 bp := h0bp_iff_3bp.mp h0bp
    have hbp4 : D bp v4 := by
      have hn4bp : ¬ D v4 bp := fun h => hno3 hbpb hb4 h
      have hne_bp4 : bp ≠ v4 := fun h => hasym hb4 (h ▸ hbpb)
      by_contra hnbp4
      exact hnoTC ⟨v0, bp, b, v4, h0bp, hbpb, h04, hb4, h0b, ⟨hne_bp4, hnbp4, hn4bp⟩⟩
    have h2bp : D v2 bp := by
      have hnbp2 : ¬ D bp v2 := fun h => hno3 h23 h3bp h
      have hne_2bp : v2 ≠ bp := fun h => h2b.2.1 (h ▸ hbpb)
      by_contra hn2bp
      exact hnoTC ⟨v5, v2, v3, bp, h52, h23, h5bp, h3bp, h53, ⟨hne_2bp, hn2bp, hnbp2⟩⟩
    have h1bp : NonAdj D v1 bp :=
      ⟨fun h => hasym h41 (h ▸ hbp4), fun h => hno3 hbp4 h41 h, fun h => hno3 h12 h2bp h⟩
    exact hnoTC ⟨v5, bp, v4, v1, h5bp, hbp4, h51, h41, h54, h1bp.symm⟩
  have hn3bp : ¬ D v3 bp := fun h => hn0bp (h0bp_iff_3bp.mpr h)
  have h0bp : NonAdj D v0 bp := ⟨hne_0bp, hn0bp, hnbp0⟩
  have h3bp : NonAdj D v3 bp := ⟨hne_3bp, hn3bp, hnbp3⟩
  have h2bp : NonAdj D v2 bp := by
    refine ⟨fun h => h2b.2.1 (h ▸ hbpb), ?_, ?_⟩
    · intro h2bp_a; exact hnoTC ⟨v2, v3, q, bp, h23, h3q, h2bp_a, hqbp, hq2.symm, h3bp⟩
    · intro hbp2_a; exact hnoTC ⟨bp, v2, v3, b, hbp2_a, h23, hbpb, h3b, h3bp.symm, h2b⟩
  have h1bp : NonAdj D v1 bp := by
    have hne_1bp : v1 ≠ bp := fun h => h0bp.2.1 (h ▸ h01)
    refine ⟨hne_1bp, ?_, ?_⟩
    · intro h1bp_a
      exact hloc.2 v5 v0 v1 v2 bp h50 h51 h52 h5bp ⟨h01, h12, h02, h1bp_a, h0bp.symm, h2bp.symm⟩
    · intro hbp1_a
      exact hloc.1 v5 v0 v1 v2 bp h50 h51 h52 h5bp ⟨h01, h12, h02, hbp1_a, h0bp.symm, h2bp.symm⟩
  obtain ⟨w, h0w, hwbp⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp h0bp
  have h5w : D v5 w := relay_mem_outN_of_not_tc hfree hnoTC h50 h5bp h0bp h0w hwbp
  have h1w : D v1 w :=
    common_witness_in_outN hfree hcomp hnoTC hloc h50 h51 h5bp h5w h01 h0bp h1bp h0w hwbp
  have h2w : D v2 w :=
    common_witness_in_outN hfree hcomp hnoTC hloc h50 h52 h5bp h5w h02 h0bp h2bp h0w hwbp
  have hnw3 : ¬ D w v3 := by
    intro hw3
    have hwq : NonAdj D w q :=
      ⟨fun h => hasym h3q (h ▸ hw3), fun h => hno3 hq5 h5w h, fun h => hno3 hw3 h3q h⟩
    exact hnoTC ⟨w, v3, q, bp, hw3, h3q, hwbp, hqbp, hwq, h3bp⟩
  have h3w : D v3 w := by
    have hne_3w : v3 ≠ w := fun h => h3bp.2.1 (h ▸ hwbp)
    by_contra hn3w
    exact hloc.2 v0 v1 v2 w v3 h01 h02 h0w h03 ⟨h12, h2w, h1w, h23, h13.symm, ⟨hne_3w, hn3w, hnw3⟩⟩
  have h4w : D v4 w := by
    have hnw4 : ¬ D w v4 := fun h => hno3 h41 h1w h
    have hne_4w : v4 ≠ w := fun h => hasym h1w (h ▸ h41)
    by_contra hn4w
    exact hloc.2 v0 v2 v3 w v4 h02 h03 h0w h04 ⟨h23, h3w, h2w, h34, h24.symm, ⟨hne_4w, hn4w, hnw4⟩⟩
  have hwb : NonAdj D w b :=
    ⟨fun h => h0b.2.1 (h ▸ h0w), fun h => hno3 h hb4 h4w, fun h => hno3 hwbp hbpb h⟩
  exact hnoTC ⟨v3, w, bp, b, h3w, hwbp, h3b, hbpb, h3bp, hwb⟩

/-- Corollary (`|O_s ∩ C| ∈ {0, 1, 4}`): under `LocalOutPendantFree D`, if `s → h`,
    `C = (v1, v2, v3, v4) ⊆ O_h` is an induced 4-cycle, `s → v1`, and `s ⊥ v3`, then
    necessarily `s ⊥ v2` and `s ⊥ v4`. -/
lemma oneVertex_inSplit_of_hit_and_miss {V : Type*} {D : V → V → Prop}
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hloc : LocalOutPendantFree D)
    {s h v1 v2 v3 v4 : V}
    (hsh : D s h) (hv1 : D h v1) (hv2 : D h v2) (hv3 : D h v3) (hv4 : D h v4)
    (h12 : D v1 v2) (h23 : D v2 v3) (h34 : D v3 v4) (h41 : D v4 v1)
    (h13 : NonAdj D v1 v3) (h24 : NonAdj D v2 v4)
    (hs1 : D s v1) (hs3 : NonAdj D s v3) :
    NonAdj D s v2 ∧ NonAdj D s v4 := by
  have hasym : ∀ {a b}, D a b → ¬ D b a := fun h => isQFree_asym (by decide) hfree h
  have hno3 : ∀ {a b c}, D a b → D b c → ¬ D c a :=
    fun {a b c} hab hbc hca => hfree 3 (by decide) le_rfl a ⟨b, hab, ⟨c, hbc, ⟨a, hca, rfl⟩⟩⟩
  have hno2 := no_twoVertex_inSplit_of_local_free hfree hcomp hnoTC hloc
  have hne_s2 : s ≠ v2 := fun e => hasym hsh (e ▸ hv2)
  have hne_s4 : s ≠ v4 := fun e => hasym hsh (e ▸ hv4)
  have hn2s : ¬ D v2 s := fun e => hno3 hsh hv2 e
  have hn4s : ¬ D v4 s := fun e => hno3 hsh hv4 e
  have hns2 : ¬ D s v2 := by
    intro hs2
    have hns4 : ¬ D s v4 := fun hs4 => hnoTC ⟨s, v2, v3, v4, hs2, h23, hs4, h34, hs3, h24⟩
    exact hno2 ⟨s, h, v1, v2, v3, v4, hsh, hv1, hv2, hv3, hv4, h12, h23, h34, h41,
      h13, h24, hs1, hs2, hs3, ⟨hne_s4, hns4, hn4s⟩⟩
  have hns4 : ¬ D s v4 := by
    intro hs4
    exact hno2 ⟨s, h, v4, v1, v2, v3, hsh, hv4, hv1, hv2, hv3, h41, h12, h23, h34,
      h24.symm, h13, hs4, hs1, ⟨hne_s2, hns2, hn2s⟩, hs3⟩
  exact ⟨⟨hne_s2, hns2, hn2s⟩, ⟨hne_s4, hns4, hn4s⟩⟩

/-- Transpose corollary (`|I_t ∩ C| ∈ {0, 1, 4}`): under `LocalOutPendantFree (revAdj D)`,
    if `h → t`, `C = (v1, v2, v3, v4) ⊆ I_h` is an induced 4-cycle, `v1 → t`, and `v3 ⊥ t`,
    then `v2 ⊥ t` and `v4 ⊥ t`. -/
lemma oneVertex_outSplit_of_hit_and_miss {V : Type*} {D : V → V → Prop}
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hloc_in : LocalOutPendantFree (revAdj D))
    {h t v1 v2 v3 v4 : V}
    (hht : D h t) (hv1 : D v1 h) (hv2 : D v2 h) (hv3 : D v3 h) (hv4 : D v4 h)
    (h12 : D v1 v2) (h23 : D v2 v3) (h34 : D v3 v4) (h41 : D v4 v1)
    (h13 : NonAdj D v1 v3) (h24 : NonAdj D v2 v4)
    (h1t : D v1 t) (h3t : NonAdj D v3 t) :
    NonAdj D v2 t ∧ NonAdj D v4 t := by
  have hres := oneVertex_inSplit_of_hit_and_miss (D := revAdj D)
    (isQFree_revAdj hfree) (shortReturnComplete_revAdj hcomp)
    (fun htc => hnoTC (hasInducedTwistedCircle_revAdj_iff.mp htc)) hloc_in
    (s := t) (h := h) (v1 := v1) (v2 := v4) (v3 := v3) (v4 := v2)
    hht hv1 hv4 hv3 hv2 h41 h34 h23 h12
    ⟨h13.1, h13.2.2, h13.2.1⟩ ⟨h24.1.symm, h24.2.1, h24.2.2⟩
    h1t ⟨h3t.1.symm, h3t.2.1, h3t.2.2⟩
  exact ⟨⟨hres.2.1.symm, hres.2.2.1, hres.2.2.2⟩, ⟨hres.1.1.symm, hres.1.2.1, hres.1.2.2⟩⟩

/-- The single remaining configuration `HasPiece4 D` for collapsing Razborov's 3-subgraph barrier
    to `¬TC` alone on maximal 3-free digraphs. -/
def HasPiece4 {V : Type*} (D : V → V → Prop) : Prop :=
  ∃ v5 v0 v1 v2 v3 v4 q b bp : V,
    D v5 v0 ∧ D v0 v1 ∧ D v0 v2 ∧ D v0 v3 ∧ D v0 v4 ∧
    D v1 v2 ∧ D v2 v3 ∧ D v3 v4 ∧ D v4 v1 ∧
    NonAdj D v1 v3 ∧ NonAdj D v2 v4 ∧
    D v5 v1 ∧ NonAdj D v5 v2 ∧ NonAdj D v5 v3 ∧ NonAdj D v5 v4 ∧
    D v3 q ∧ D q v5 ∧ D q b ∧ D b v4 ∧ D v5 bp ∧ D bp b ∧
    D v3 b ∧ D q bp ∧
    NonAdj D v0 bp ∧ NonAdj D v3 bp ∧ NonAdj D v2 bp ∧ D v1 bp

/-- **Complete Reduction of `1-Vertex in-split` to `HasPiece4`:**
    In any maximal 3-free `¬TC` digraph with `LocalOutPendantFree D`, any `HasOneVertexInSplit D`
    forces `HasPiece4 D`. -/
theorem hasPiece4_of_oneVertex_inSplit {V : Type*} {D : V → V → Prop}
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hloc : LocalOutPendantFree D)
    (h1v : HasOneVertexInSplit D) :
    HasPiece4 D := by
  have hasym : ∀ {a b}, D a b → ¬ D b a := fun h => isQFree_asym (by decide) hfree h
  have hno3 : ∀ {a b c}, D a b → D b c → ¬ D c a :=
    fun {a b c} hab hbc hca => hfree 3 (by decide) le_rfl a ⟨b, hab, ⟨c, hbc, ⟨a, hca, rfl⟩⟩⟩
  have hno2 := no_twoVertex_inSplit_of_local_free hfree hcomp hnoTC hloc
  rcases h1v with ⟨v5, v0, v1, v2, v3, v4, h50, h01, h02, h03, h04, h12, h23, h34, h41,
    h13, h24, h51, h52, h53, h54⟩
  obtain ⟨q, h3q, hq5⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp h53.symm
  have hq0 : NonAdj D q v0 :=
    ⟨fun h => hasym h50 (h ▸ hq5), fun h => hno3 h03 h3q h, fun h => hno3 h50 h hq5⟩
  have hq1 : NonAdj D q v1 := by
    refine ⟨fun h => hasym h51 (h ▸ hq5), ?_, fun h => hno3 h51 h hq5⟩
    intro hq1_a
    exact hnoTC ⟨v0, v3, q, v1, h03, h3q, h01, hq1_a, hq0.symm, h13.symm⟩
  have hq4 : NonAdj D q v4 := by
    refine ⟨fun h => h54.2.2 (h ▸ hq5), ?_, ?_⟩
    · intro hq4_a; exact hnoTC ⟨q, v5, v0, v4, hq5, h50, hq4_a, h04, hq0, h54⟩
    · intro h4q_a; exact hnoTC ⟨v4, q, v5, v1, h4q_a, hq5, h41, h51, h54.symm, hq1⟩
  obtain ⟨b, hqb, hb4⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp hq4
  have h3b : D v3 b := by
    have hnb3 : ¬ D b v3 := fun h => hno3 h3q hqb h
    have hne_3b : v3 ≠ b := fun h => hasym h3q (h ▸ hqb)
    by_contra hn3b
    exact hnoTC ⟨v3, q, b, v4, h3q, hqb, h34, hb4, ⟨hne_3b, hn3b, hnb3⟩, hq4⟩
  have hnb0 : ¬ D b v0 := fun h => hno3 h03 h3b h
  have hne_0b : v0 ≠ b := fun h => hasym h03 (h ▸ h3b)
  have hne_5b : v5 ≠ b := fun h => h54.2.1 (h ▸ hb4)
  have hnb5 : ¬ D b v5 := by
    intro hb5
    have hn0b : ¬ D v0 b := fun h => hno3 h50 h hb5
    exact hnoTC ⟨b, v5, v0, v4, hb5, h50, hb4, h04, ⟨hne_0b.symm, hnb0, hn0b⟩, h54⟩
  have hn5b : ¬ D v5 b := by
    intro h5b
    have hn1b : ¬ D v1 b := fun h => hno3 hb4 h41 h
    have hne_1b : v1 ≠ b := fun h => hasym h41 (h ▸ hb4)
    by_cases hb1 : D b v1
    · have h2b : NonAdj D v2 b :=
        ⟨fun h => h24.2.1 (h ▸ hb4), fun h => hno3 hb1 h12 h, fun h => hno3 h23 h3b h⟩
      by_cases h0b : D v0 b
      · exact hno2 ⟨v5, v0, b, v1, v2, v3, h50, h0b, h01, h02, h03, hb1, h12, h23, h3b,
          h2b.symm, h13, h5b, h51, h52, h53⟩
      · exact hnoTC ⟨v5, v0, v3, b, h50, h03, h5b, h3b, h53, ⟨hne_0b, h0b, hnb0⟩⟩
    · exact hnoTC ⟨v5, b, v4, v1, h5b, hb4, h51, h41, h54, ⟨hne_1b.symm, hb1, hn1b⟩⟩
  have h5b : NonAdj D v5 b := ⟨hne_5b, hn5b, hnb5⟩
  have h0b : NonAdj D v0 b := by
    refine ⟨hne_0b, ?_, hnb0⟩
    intro h0b
    exact hnoTC ⟨q, v5, v0, b, hq5, h50, hqb, h0b, hq0, h5b⟩
  have h2b : NonAdj D v2 b := by
    refine ⟨fun h => h24.2.1 (h ▸ hb4), ?_, fun h => hno3 h23 h3b h⟩
    intro h2b_a
    exact hnoTC ⟨v0, v2, b, v4, h02, h2b_a, h04, hb4, h0b, h24⟩
  obtain ⟨bp, h5bp, hbpb⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp h5b
  have hqbp : D q bp := by
    have hnbpq : ¬ D bp q := fun h => hno3 hq5 h5bp h
    have hne_qbp : q ≠ bp := fun h => hasym hq5 (h ▸ h5bp)
    by_contra hnqbp
    exact hnoTC ⟨q, v5, bp, b, hq5, h5bp, hqb, hbpb, ⟨hne_qbp, hnqbp, hnbpq⟩, h5b⟩
  have hnbp3 : ¬ D bp v3 := fun h => hno3 h3q hqbp h
  have hnbp0 : ¬ D bp v0 := by
    intro hbp0
    have hn3bp : ¬ D v3 bp := fun h => hno3 h03 h hbp0
    have hne_bp3 : bp ≠ v3 := fun h => hasym h03 (h ▸ hbp0)
    exact hnoTC ⟨bp, v0, v3, b, hbp0, h03, hbpb, h3b, ⟨hne_bp3, hnbp3, hn3bp⟩, h0b⟩
  have hne_0bp : v0 ≠ bp := fun h => h0b.2.1 (h ▸ hbpb)
  have hne_3bp : v3 ≠ bp := fun h => h53.2.1 (h ▸ h5bp)
  have h0bp_iff_3bp : D v0 bp ↔ D v3 bp := by
    constructor
    · intro h0bp; by_contra hn3bp
      exact hnoTC ⟨v0, v3, q, bp, h03, h3q, h0bp, hqbp, hq0.symm, ⟨hne_3bp, hn3bp, hnbp3⟩⟩
    · intro h3bp; by_contra hn0bp
      exact hnoTC ⟨v5, v0, v3, bp, h50, h03, h5bp, h3bp, h53, ⟨hne_0bp, hn0bp, hnbp0⟩⟩
  have hn0bp : ¬ D v0 bp := by
    intro h0bp
    have h3bp : D v3 bp := h0bp_iff_3bp.mp h0bp
    have hbp4 : D bp v4 := by
      have hn4bp : ¬ D v4 bp := fun h => hno3 hbpb hb4 h
      have hne_bp4 : bp ≠ v4 := fun h => hasym hb4 (h ▸ hbpb)
      by_contra hnbp4
      exact hnoTC ⟨v0, bp, b, v4, h0bp, hbpb, h04, hb4, h0b, ⟨hne_bp4, hnbp4, hn4bp⟩⟩
    have hn1bp : ¬ D v1 bp := fun h => hno3 hbp4 h41 h
    have hne_1bp : v1 ≠ bp := fun h => hasym h41 (h ▸ hbp4)
    by_cases hbp1 : D bp v1
    · have h2bp : NonAdj D v2 bp :=
        ⟨fun h => h2b.2.1 (h ▸ hbpb), fun h => hno3 hbp1 h12 h, fun h => hno3 h23 h3bp h⟩
      exact hno2 ⟨v5, v0, bp, v1, v2, v3, h50, h0bp, h01, h02, h03, hbp1, h12, h23, h3bp,
        h2bp.symm, h13, h5bp, h51, h52, h53⟩
    · exact hnoTC ⟨v5, bp, v4, v1, h5bp, hbp4, h51, h41, h54, ⟨hne_1bp.symm, hbp1, hn1bp⟩⟩
  have hn3bp : ¬ D v3 bp := fun h => hn0bp (h0bp_iff_3bp.mpr h)
  have h0bp : NonAdj D v0 bp := ⟨hne_0bp, hn0bp, hnbp0⟩
  have h3bp : NonAdj D v3 bp := ⟨hne_3bp, hn3bp, hnbp3⟩
  have hnbp1 : ¬ D bp v1 := by
    intro hbp1
    have h1b : NonAdj D v1 b := by
      refine ⟨fun h => hasym h41 (h ▸ hb4), fun h => hno3 hb4 h41 h, ?_⟩
      intro hb1
      exact hnoTC ⟨v0, v3, b, v1, h03, h3b, h01, hb1, h0b, h13.symm⟩
    have hbp4 : D bp v4 := by
      have hn4bp : ¬ D v4 bp := fun h => hno3 hbpb hb4 h
      have hne_bp4 : bp ≠ v4 := fun h => hasym hb4 (h ▸ hbpb)
      by_contra hnbp4
      exact hnoTC ⟨bp, b, v4, v1, hbpb, hb4, hbp1, h41, ⟨hne_bp4, hnbp4, hn4bp⟩, h1b.symm⟩
    exact hnoTC ⟨v3, q, bp, v4, h3q, hqbp, h34, hbp4, h3bp, hq4⟩
  have h2bp : NonAdj D v2 bp := by
    have hne_2bp : v2 ≠ bp := fun h => h2b.2.1 (h ▸ hbpb)
    have hn2bp : ¬ D v2 bp := fun h => hnoTC ⟨v5, v0, v2, bp, h50, h02, h5bp, h, h52, h0bp⟩
    have hnbp2 : ¬ D bp v2 := fun h => hnoTC ⟨bp, v2, v3, b, h, h23, hbpb, h3b, h3bp.symm, h2b⟩
    exact ⟨hne_2bp, hn2bp, hnbp2⟩
  by_cases h1bp : D v1 bp
  · exact ⟨v5, v0, v1, v2, v3, v4, q, b, bp, h50, h01, h02, h03, h04, h12, h23, h34, h41,
      h13, h24, h51, h52, h53, h54, h3q, hq5, hqb, hb4, h5bp, hbpb, h3b, hqbp, h0bp, h3bp, h2bp, h1bp⟩
  · have hne_1bp : v1 ≠ bp := fun h => h0bp.2.1 (h ▸ h01)
    have h1bp_na : NonAdj D v1 bp := ⟨hne_1bp, h1bp, hnbp1⟩
    obtain ⟨w, h0w, hwbp⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp h0bp
    have h5w : D v5 w := relay_mem_outN_of_not_tc hfree hnoTC h50 h5bp h0bp h0w hwbp
    have h1w : D v1 w :=
      common_witness_in_outN hfree hcomp hnoTC hloc h50 h51 h5bp h5w h01 h0bp h1bp_na h0w hwbp
    have hnw3 : ¬ D w v3 := by
      intro hw3
      have hwq : NonAdj D w q :=
        ⟨fun h => hasym h3q (h ▸ hw3), fun h => hno3 hq5 h5w h, fun h => hno3 hw3 h3q h⟩
      exact hnoTC ⟨w, v3, q, bp, hw3, h3q, hwbp, hqbp, hwq, h3bp⟩
    have hn2w : ¬ D v2 w := by
      intro h2w
      have h3w : D v3 w := by
        have hne_3w : v3 ≠ w := fun h => h3bp.2.1 (h ▸ hwbp)
        by_contra hn3w
        exact hloc.2 v0 v1 v2 w v3 h01 h02 h0w h03 ⟨h12, h2w, h1w, h23, h13.symm, ⟨hne_3w, hn3w, hnw3⟩⟩
      have h4w : D v4 w := by
        have hnw4 : ¬ D w v4 := fun h => hno3 h41 h1w h
        have hne_4w : v4 ≠ w := fun h => hasym h1w (h ▸ h41)
        by_contra hn4w
        exact hloc.2 v0 v2 v3 w v4 h02 h03 h0w h04 ⟨h23, h3w, h2w, h34, h24.symm, ⟨hne_4w, hn4w, hnw4⟩⟩
      have hwb : NonAdj D w b :=
        ⟨fun h => h0b.2.1 (h ▸ h0w), fun h => hno3 h hb4 h4w, fun h => hno3 hwbp hbpb h⟩
      exact hnoTC ⟨v3, w, bp, b, h3w, hwbp, h3b, hbpb, h3bp, hwb⟩
    have hw2 : D w v2 := by
      have hne_w2 : w ≠ v2 := fun h => h2bp.2.1 (h ▸ hwbp)
      by_contra hnw2
      have h2w_na : NonAdj D v2 w := ⟨hne_w2.symm, hn2w, hnw2⟩
      obtain ⟨z, h2z, hzw⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp h2w_na
      have h0z : D v0 z := relay_mem_outN_of_not_tc hfree hnoTC h02 h0w h2w_na h2z hzw
      have h1z : D v1 z := by
        have hnz1 : ¬ D z v1 := fun h => hno3 h12 h2z h
        have hne_1z : v1 ≠ z := fun h => hasym h12 (h ▸ h2z)
        by_contra hn1z
        exact hnoTC ⟨v1, v2, z, w, h12, h2z, h1w, hzw, ⟨hne_1z, hn1z, hnz1⟩, h2w_na⟩
      have hn3w : ¬ D v3 w := fun h3w => hnoTC ⟨v1, v2, v3, w, h12, h23, h1w, h3w, h13, h2w_na⟩
      have h3w_na : NonAdj D v3 w := ⟨fun h => h3bp.2.1 (h ▸ hwbp), hn3w, hnw3⟩
      have h3z : D v3 z :=
        common_witness_in_outN hfree hcomp hnoTC hloc h02 h03 h0w h0z h23 h2w_na h3w_na h2z hzw
      exact hloc.1 v0 v1 z w v3 h01 h0z h0w h03 ⟨h1z, hzw, h1w, h3z, h13.symm, h3w_na⟩
    have hw3 : NonAdj D w v3 :=
      ⟨fun h => h3bp.2.1 (h ▸ hwbp), hnw3, fun h => hno3 hw2 h23 h⟩
    have h4w : D v4 w := by
      have hnw4 : ¬ D w v4 := fun h => hno3 h41 h1w h
      have hne_4w : v4 ≠ w := fun h => hasym h1w (h ▸ h41)
      by_contra hn4w
      have hw4_na : NonAdj D w v4 := ⟨hne_4w.symm, hnw4, hn4w⟩
      obtain ⟨y, hwy, hy4⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp hw4_na
      have h0y : D v0 y := relay_mem_outN_of_not_tc hfree hnoTC h0w h04 hw4_na hwy hy4
      have h1y : NonAdj D v1 y :=
        ⟨fun h => hasym h41 (h ▸ hy4), fun h => hno3 hy4 h41 h, fun h => hno3 h1w hwy h⟩
      have h5y : NonAdj D v5 y := by
        have hny5 : ¬ D y v5 := fun h => hno3 h50 h0y h
        have hne_5y : v5 ≠ y := fun h => hasym h50 (h ▸ h0y)
        refine ⟨hne_5y, ?_, hny5⟩
        intro h5y_a
        exact hnoTC ⟨v5, y, v4, v1, h5y_a, hy4, h51, h41, h54, h1y.symm⟩
      exact hno2 ⟨v5, v0, v1, w, y, v4, h50, h01, h0w, h0y, h04, h1w, hwy, hy4, h41,
        h1y, hw4_na, h51, h5w, h5y, h54⟩
    exact ⟨v5, v0, w, v2, v3, v4, q, b, bp, h50, h0w, h02, h03, h04, hw2, h23, h34, h4w,
      hw3, h24, h5w, h52, h53, h54, h3q, hq5, hqb, hb4, h5bp, hbpb, h3b, hqbp, h0bp, h3bp, h2bp, hwbp⟩

/-- **Double-Cascade of `Piece 4` Inside `O_1`:**
    Spawns an induced 4-cycle `v2 → vv → bp → uu → v2` inside `O_1`, yielding two new
    `1-vertex in-splits` at `(v0, v1)` and `(v5, v1)`. -/
theorem piece4_spawns_two_inSplits {V : Type*} {D : V → V → Prop}
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hloc : LocalOutPendantFree D)
    {v5 v0 v1 v2 bp : V}
    (h01 : D v0 v1) (h02 : D v0 v2) (h51 : D v5 v1)
    (h12 : D v1 v2) (h52 : NonAdj D v5 v2) (h5bp : D v5 bp)
    (h0bp : NonAdj D v0 bp) (h2bp : NonAdj D v2 bp) (h1bp : D v1 bp) :
    ∃ vv uu : V,
      D v1 vv ∧ D v1 uu ∧ D v2 vv ∧ D vv bp ∧ D bp uu ∧ D uu v2 ∧
      NonAdj D vv uu ∧
      NonAdj D v0 vv ∧ NonAdj D v0 uu ∧
      NonAdj D v5 vv ∧ NonAdj D v5 uu := by
  have hasym : ∀ {a b}, D a b → ¬ D b a := fun h => isQFree_asym (by decide) hfree h
  have hno3 : ∀ {a b c}, D a b → D b c → ¬ D c a :=
    fun {a b c} hab hbc hca => hfree 3 (by decide) le_rfl a ⟨b, hab, ⟨c, hbc, ⟨a, hca, rfl⟩⟩⟩
  obtain ⟨vv, h2v, hvbp⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp h2bp
  obtain ⟨uu, hbpu, hu2⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp h2bp.symm
  have h1v : D v1 vv := relay_mem_outN_of_not_tc hfree hnoTC h12 h1bp h2bp h2v hvbp
  have h1u : D v1 uu := relay_mem_outN_of_not_tc hfree hnoTC h1bp h12 h2bp.symm hbpu hu2
  have hvu : NonAdj D vv uu :=
    ⟨fun e => hasym h2v (e ▸ hu2), fun h => hno3 h2v h hu2, fun h => hno3 hvbp hbpu h⟩
  have ⟨h0v, h0u⟩ := oneVertex_inSplit_of_hit_and_miss hfree hcomp hnoTC hloc
    h01 h12 h1v h1bp h1u h2v hvbp hbpu hu2 h2bp hvu h02 h0bp
  have ⟨h5u, h5v⟩ := oneVertex_inSplit_of_hit_and_miss hfree hcomp hnoTC hloc
    h51 h1bp h1u h12 h1v hbpu hu2 h2v hvbp h2bp.symm hvu.symm h5bp h52
  exact ⟨vv, uu, h1v, h1u, h2v, hvbp, hbpu, hu2, hvu, h0v, h0u, h5v, h5u⟩

/-- Unpack `LocalOutPendantFree (revAdj D)` into `¬ Out-Pendant` inside `I_v` of `D`. -/
private lemma no_outPend_in_inN {V : Type*} {D : V → V → Prop}
    (hloc_in : LocalOutPendantFree (revAdj D))
    {v a b c y : V} (hav : D a v) (hbv : D b v) (hcv : D c v) (hyv : D y v)
    (h : D a b ∧ D b c ∧ D a c ∧ D b y ∧ NonAdj D y a ∧ NonAdj D y c) : False :=
  hloc_in.1 v c b a y hcv hbv hav hyv
    ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1,
     ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1⟩,
     ⟨h.2.2.2.2.1.1, h.2.2.2.2.1.2.2, h.2.2.2.2.1.2.1⟩⟩

/-- Unpack `LocalOutPendantFree (revAdj D)` into `¬ In-Pendant` inside `I_v` of `D`. -/
private lemma no_inPend_in_inN {V : Type*} {D : V → V → Prop}
    (hloc_in : LocalOutPendantFree (revAdj D))
    {v a b c y : V} (hav : D a v) (hbv : D b v) (hcv : D c v) (hyv : D y v)
    (h : D a b ∧ D b c ∧ D a c ∧ D y b ∧ NonAdj D y a ∧ NonAdj D y c) : False :=
  hloc_in.2 v c b a y hcv hbv hav hyv
    ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1,
     ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1⟩,
     ⟨h.2.2.2.2.1.1, h.2.2.2.2.1.2.2, h.2.2.2.2.1.2.1⟩⟩

/-- **Common-Witness Lemma inside `I_v`:**
    In a maximal 3-free `¬TC` digraph `D` with `LocalOutPendantFree (revAdj D)`, for any `v` and
    `a, b, c, w ∈ I_v` with `a → b`, `a ⊥ c`, `b ⊥ c`, `a → w → c`, we have `b → w`. -/
lemma common_witness_in_inN {V : Type*} {D : V → V → Prop}
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hloc_in : LocalOutPendantFree (revAdj D))
    {v a b c w : V} (hav : D a v) (hbv : D b v) (hcv : D c v) (hwv : D w v)
    (hab : D a b) (hac : NonAdj D a c) (hbc : NonAdj D b c)
    (haw : D a w) (hwc : D w c) :
    D b w := by
  have hne_wb : w ≠ b := fun h => hbc.2.1 (h ▸ hwc)
  have hnwb : ¬ D w b := fun hwb =>
    no_outPend_in_inN hloc_in hav hwv hbv hcv ⟨haw, hwb, hab, hwc, hac.symm, hbc.symm⟩
  by_contra hnbw
  have hwb_na : NonAdj D w b := ⟨hne_wb, hnwb, hnbw⟩
  obtain ⟨x, hwx, hxb⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp hwb_na
  have hax : D a x := relay_mem_outN_of_not_tc hfree hnoTC haw hab hwb_na hwx hxb
  have hxv : D x v := relay_mem_inN_of_not_tc hfree hnoTC hwv hbv hwb_na hwx hxb
  have hne_xc : x ≠ c := fun h => hbc.2.2 (h ▸ hxb)
  by_cases hxc : D x c
  · exact no_outPend_in_inN hloc_in hav hxv hbv hcv ⟨hax, hxb, hab, hxc, hac.symm, hbc.symm⟩
  · by_cases hcx : D c x
    · exact no_inPend_in_inN hloc_in hav hxv hbv hcv ⟨hax, hxb, hab, hcx, hac.symm, hbc.symm⟩
    · exact no_outPend_in_inN hloc_in hav hwv hxv hcv
        ⟨haw, hwx, hax, hwc, hac.symm, ⟨hne_xc.symm, hcx, hxc⟩⟩

/-- Corollary (`0-1-4 Dichotomy`, two adjacent hits): under `LocalOutPendantFree D`,
    if `s → h`, `C = (c1, c2, c3, c4) ⊆ O_h` is an induced 4-cycle, and `s → c1, s → c2`,
    then `s → c3 ∧ s → c4`. -/
lemma dominates_cycle_of_two_hits_adj {V : Type*} {D : V → V → Prop}
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hloc : LocalOutPendantFree D)
    {s h c1 c2 c3 c4 : V}
    (hsh : D s h) (hc1 : D h c1) (hc2 : D h c2) (hc3 : D h c3) (hc4 : D h c4)
    (h12 : D c1 c2) (h23 : D c2 c3) (h34 : D c3 c4) (h41 : D c4 c1)
    (h13 : NonAdj D c1 c3) (h24 : NonAdj D c2 c4)
    (hs1 : D s c1) (hs2 : D s c2) :
    D s c3 ∧ D s c4 := by
  have hasym : ∀ {a b}, D a b → ¬ D b a := fun h => isQFree_asym (by decide) hfree h
  have hno3 : ∀ {a b c}, D a b → D b c → ¬ D c a :=
    fun {a b c} hab hbc hca => hfree 3 (by decide) le_rfl a ⟨b, hab, ⟨c, hbc, ⟨a, hca, rfl⟩⟩⟩
  have hs3 : D s c3 := by
    by_contra hns3
    have hs3_na : NonAdj D s c3 :=
      ⟨fun e => hasym hsh (e ▸ hc3), hns3, fun h => hno3 hsh hc3 h⟩
    have ⟨hns2, _⟩ := oneVertex_inSplit_of_hit_and_miss hfree hcomp hnoTC hloc
      hsh hc1 hc2 hc3 hc4 h12 h23 h34 h41 h13 h24 hs1 hs3_na
    exact hns2.2.1 hs2
  have hs4 : D s c4 := by
    by_contra hns4
    have hs4_na : NonAdj D s c4 :=
      ⟨fun e => hasym hsh (e ▸ hc4), hns4, fun h => hno3 hsh hc4 h⟩
    exact hnoTC ⟨s, c3, c4, c1, hs3, h34, hs1, h41, hs4_na, h13.symm⟩
  exact ⟨hs3, hs4⟩

/-- Transpose corollary (`0-1-4 Dichotomy`, two adjacent hits in `I_h`): under
    `LocalOutPendantFree (revAdj D)`, if `h → t`, `C = (c1, c2, c3, c4) ⊆ I_h` is an
    induced 4-cycle, and `c1 → t, c2 → t`, then `c3 → t ∧ c4 → t`. -/
lemma dominated_by_cycle_of_two_hits_adj {V : Type*} {D : V → V → Prop}
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hloc_in : LocalOutPendantFree (revAdj D))
    {h t c1 c2 c3 c4 : V}
    (hht : D h t) (hc1 : D c1 h) (hc2 : D c2 h) (hc3 : D c3 h) (hc4 : D c4 h)
    (h12 : D c1 c2) (h23 : D c2 c3) (h34 : D c3 c4) (h41 : D c4 c1)
    (h13 : NonAdj D c1 c3) (h24 : NonAdj D c2 c4)
    (h1t : D c1 t) (h2t : D c2 t) :
    D c3 t ∧ D c4 t := by
  have hres := dominates_cycle_of_two_hits_adj (D := revAdj D)
    (isQFree_revAdj hfree) (shortReturnComplete_revAdj hcomp)
    (fun htc => hnoTC (hasInducedTwistedCircle_revAdj_iff.mp htc)) hloc_in
    (s := t) (h := h) (c1 := c2) (c2 := c1) (c3 := c4) (c4 := c3)
    hht hc2 hc1 hc4 hc3 h12 h41 h34 h23
    ⟨h24.1, h24.2.2, h24.2.1⟩ ⟨h13.1, h13.2.2, h13.2.1⟩
    h2t h1t
  exact ⟨hres.2, hres.1⟩

/-- **`z`-Lemma for any `1-Vertex in-split`:**
    Given a `1-vertex in-split` `(s → h; c1 → c2 → c3 → c4 → c1 ⊆ O_h; s → c1, s ⊥ {c2, c3, c4})`
    under `LocalOutPendantFree D`, there exists `z ∈ I_h` with `z → c4` and `z ⊥ {c1, c2, c3, s}`. -/
lemma exists_z_of_oneVertex_inSplit {V : Type*} {D : V → V → Prop}
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) (hloc : LocalOutPendantFree D)
    {s h c1 c2 c3 c4 : V}
    (hsh : D s h) (hc1 : D h c1) (hc2 : D h c2) (hc3 : D h c3) (hc4 : D h c4)
    (h12 : D c1 c2) (h23 : D c2 c3) (h34 : D c3 c4) (h41 : D c4 c1)
    (h13 : NonAdj D c1 c3) (h24 : NonAdj D c2 c4)
    (hs1 : D s c1) (hs2 : NonAdj D s c2) (hs3 : NonAdj D s c3) (hs4 : NonAdj D s c4) :
    ∃ z : V,
      D z h ∧ D z c4 ∧
      NonAdj D z c1 ∧ NonAdj D z c2 ∧ NonAdj D z c3 ∧ NonAdj D z s := by
  have hasym : ∀ {a b}, D a b → ¬ D b a := fun e => isQFree_asym (by decide) hfree e
  have hno3 : ∀ {a b c}, D a b → D b c → ¬ D c a :=
    fun {a b c} hab hbc hca => hfree 3 (by decide) le_rfl a ⟨b, hab, ⟨c, hbc, ⟨a, hca, rfl⟩⟩⟩
  have hno2 := no_twoVertex_inSplit_of_local_free hfree hcomp hnoTC hloc
  obtain ⟨q, h3q, hqs⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp hs3.symm
  have hqh : NonAdj D q h :=
    ⟨fun e => hasym hsh (e ▸ hqs), fun e => hno3 hc3 h3q e, fun e => hno3 hsh e hqs⟩
  have hq1 : NonAdj D q c1 := by
    refine ⟨fun e => hasym hs1 (e ▸ hqs), ?_, fun e => hno3 hs1 e hqs⟩
    intro hq1_a
    exact hnoTC ⟨h, c3, q, c1, hc3, h3q, hc1, hq1_a, hqh.symm, h13.symm⟩
  have hq4 : NonAdj D q c4 := by
    refine ⟨fun e => hs4.2.2 (e ▸ hqs), ?_, ?_⟩
    · intro hq4_a; exact hnoTC ⟨q, s, h, c4, hqs, hsh, hq4_a, hc4, hqh, hs4⟩
    · intro h4q_a; exact hnoTC ⟨c4, q, s, c1, h4q_a, hqs, h41, hs1, hs4.symm, hq1⟩
  obtain ⟨b, hqb, hb4⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp hq4
  have h3b : D c3 b := by
    by_contra hn3b
    have h3b_na : NonAdj D c3 b :=
      ⟨fun e => hasym h3q (e ▸ hqb), hn3b, fun e => hno3 h3q hqb e⟩
    exact hnoTC ⟨c3, q, b, c4, h3q, hqb, h34, hb4, h3b_na, hq4⟩
  have hhb : NonAdj D h b := by
    refine ⟨fun e => hasym hc3 (e ▸ h3b), ?_, fun e => hno3 hc3 h3b e⟩
    intro hhb_a
    have hsb : D s b := by
      by_contra hnsb
      have hsb_na : NonAdj D s b :=
        ⟨fun e => hasym hsh (e ▸ hhb_a), hnsb, fun e => hno3 hsh hhb_a e⟩
      exact hnoTC ⟨q, s, h, b, hqs, hsh, hqb, hhb_a, hqh, hsb_na⟩
    have hb1 : D b c1 := by
      by_contra hnb1
      have hb1_na : NonAdj D b c1 :=
        ⟨fun e => hq1.2.1 (e ▸ hqb), hnb1, fun e => hno3 hb4 h41 e⟩
      exact hnoTC ⟨s, b, c4, c1, hsb, hb4, hs1, h41, hs4, hb1_na⟩
    have hb2 : NonAdj D b c2 :=
      ⟨fun e => h24.2.1 (e ▸ hb4), fun e => hno3 h23 h3b e, fun e => hno3 hb1 h12 e⟩
    exact hno2 ⟨s, h, b, c1, c2, c3, hsh, hhb_a, hc1, hc2, hc3, hb1, h12, h23, h3b,
      hb2, h13, hsb, hs1, hs2, hs3⟩
  obtain ⟨z, hbz, hzh⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp hhb.symm
  have hz3 : NonAdj D z c3 :=
    ⟨fun e => hasym hzh (e ▸ hc3), fun e => hno3 h3b hbz e, fun e => hno3 hzh hc3 e⟩
  have hz4 : D z c4 := by
    by_contra hnz4
    have hz4_na : NonAdj D z c4 :=
      ⟨fun e => hasym hzh (e ▸ hc4), hnz4, fun e => hno3 hzh hc4 e⟩
    exact hnoTC ⟨b, z, h, c4, hbz, hzh, hb4, hc4, hhb.symm, hz4_na⟩
  have hz2 : NonAdj D z c2 := by
    refine ⟨fun e => hasym hzh (e ▸ hc2), ?_, fun e => hno3 hzh hc2 e⟩
    intro hz2_a
    exact hnoTC ⟨z, c2, c3, c4, hz2_a, h23, hz4, h34, hz3, h24⟩
  have hz1 : NonAdj D z c1 := by
    refine ⟨fun e => hasym hzh (e ▸ hc1), ?_, fun e => hno3 hzh hc1 e⟩
    intro hz1_a
    exact hno2 ⟨z, h, c4, c1, c2, c3, hzh, hc4, hc1, hc2, hc3, h41, h12, h23, h34,
      h24.symm, h13, hz4, hz1_a, hz2, hz3⟩
  have hzs : NonAdj D z s := by
    refine ⟨fun e => hs4.2.1 (e ▸ hz4), ?_, ?_⟩
    · intro hzs_a
      have hbs : NonAdj D b s := by
        refine ⟨fun e => hs4.2.1 (e ▸ hb4), ?_, fun e => hno3 hbz hzs_a e⟩
        intro hbs_a
        exact hnoTC ⟨b, s, h, c4, hbs_a, hsh, hb4, hc4, hhb.symm, hs4⟩
      have hqz : D q z := by
        by_contra hnqz
        have hqz_na : NonAdj D q z :=
          ⟨fun e => hasym hqb (e ▸ hbz), hnqz, fun e => hno3 hqb hbz e⟩
        exact hnoTC ⟨q, b, z, s, hqb, hbz, hqs, hzs_a, hqz_na, hbs⟩
      exact hnoTC ⟨c3, q, z, c4, h3q, hqz, h34, hz4, hz3.symm, hq4⟩
    · intro hsz_a
      exact hnoTC ⟨s, z, c4, c1, hsz_a, hz4, hs1, h41, hs4, hz1⟩
  exact ⟨z, hzh, hz4, hz1, hz2, hz3, hzs⟩

/-- **Refutation of `HasPiece4` under Local Pendant-Freeness (`Piece 4 → False`):**
    In any maximal 3-free `¬TC` digraph whose out- and in-neighborhoods avoid `In-Pendant`
    and `Out-Pendant`, `HasPiece4 D` is impossible. -/
theorem no_piece4_of_local_free {V : Type*} {D : V → V → Prop}
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D)
    (hloc : LocalOutPendantFree D) (hloc_in : LocalOutPendantFree (revAdj D)) :
    ¬ HasPiece4 D := by
  have hasym : ∀ {a b}, D a b → ¬ D b a := fun e => isQFree_asym (by decide) hfree e
  have hno3 : ∀ {a b c}, D a b → D b c → ¬ D c a :=
    fun {a b c} hab hbc hca => hfree 3 (by decide) le_rfl a ⟨b, hab, ⟨c, hbc, ⟨a, hca, rfl⟩⟩⟩
  rintro ⟨v5, v0, v1, v2, v3, v4, _q, _b, bp, h50, h01, h02, h03, h04,
    h12, h23, h34, h41, h13, h24, h51, h52, h53, h54,
    _h3q, _hq5, _hqb, _hb4, h5bp, _hbpb, _h3b, _hqbp, h0bp, _h3bp, h2bp, h1bp⟩
  -- Step 1: Construct `p ∈ I_1` (`4 → p → 5`) and `C_1 = (2, v, bp, u) ⊆ O_1`.
  obtain ⟨p, h4p, hp5⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp h54.symm
  have hp0 : NonAdj D p v0 :=
    ⟨fun e => hasym h50 (e ▸ hp5), fun e => hno3 h04 h4p e, fun e => hno3 h50 e hp5⟩
  have hp1 : D p v1 := by
    by_contra hnp1
    have hp1_na : NonAdj D p v1 :=
      ⟨fun e => hasym h51 (e ▸ hp5), hnp1, fun e => hno3 h51 e hp5⟩
    exact hnoTC ⟨v4, p, v5, v1, h4p, hp5, h41, h51, h54.symm, hp1_na⟩
  have hp2 : NonAdj D p v2 := by
    refine ⟨fun e => hasym h12 (e ▸ hp1), ?_, fun e => hno3 hp1 h12 e⟩
    intro hp2_a
    exact hnoTC ⟨p, v5, v0, v2, hp5, h50, hp2_a, h02, hp0, h52⟩
  obtain ⟨vv, uu, h1v, h1u, h2v, hvbp, hbpu, hu2, hvu, h0v, h0u, h5v, h5u⟩ :=
    piece4_spawns_two_inSplits hfree hcomp hnoTC hloc h01 h02 h51 h12 h52 h5bp h0bp h2bp h1bp
  have h4u : NonAdj D v4 uu := by
    refine ⟨fun e => hasym h1u (e ▸ h41), ?_, fun e => hno3 h41 h1u e⟩
    intro h4u_a
    exact hnoTC ⟨v0, v4, uu, v2, h04, h4u_a, h02, hu2, h0u, h24.symm⟩
  have hpu : NonAdj D p uu := by
    refine ⟨fun e => hasym h1u (e ▸ hp1), ?_, fun e => hno3 hp1 h1u e⟩
    intro hpu_a
    have hpbp : NonAdj D p bp := by
      refine ⟨fun e => hasym h5bp (e ▸ hp5), ?_, fun e => hno3 h5bp e hp5⟩
      intro hpbp_a
      have ⟨hp2_a, _⟩ := dominates_cycle_of_two_hits_adj hfree hcomp hnoTC hloc
        hp1 h1bp h1u h12 h1v hbpu hu2 h2v hvbp h2bp.symm hvu.symm hpbp_a hpu_a
      exact hp2.2.1 hp2_a
    exact hnoTC ⟨p, v5, bp, uu, hp5, h5bp, hpu_a, hbpu, hpbp, h5u⟩
  -- Step 2: Apply `exists_z_of_oneVertex_inSplit` to `(v0 → v1; C_1)` to get `z1 ∈ I_1`, prove `v5 ⊥ z1`.
  obtain ⟨z1, hz1_1, hz1u, hz1_2, hz1v, hz1bp, hz1_0⟩ :=
    exists_z_of_oneVertex_inSplit hfree hcomp hnoTC hloc
      h01 h12 h1v h1bp h1u h2v hvbp hbpu hu2 h2bp hvu h02 h0v h0bp h0u
  have hne_5z1 : v5 ≠ z1 := fun e => hz1_0.2.1 (e ▸ h50)
  have hnz1_5 : ¬ D z1 v5 := fun hz1_5 =>
    hnoTC ⟨z1, v5, bp, uu, hz1_5, h5bp, hz1u, hbpu, hz1bp, h5u⟩
  have hn5z1 : ¬ D v5 z1 := by
    intro h5z1
    have hpz1 : NonAdj D p z1 := by
      refine ⟨fun e => hasym hp5 (e ▸ h5z1), ?_, fun e => hno3 hp5 h5z1 e⟩
      intro hpz1_a
      exact no_outPend_in_inN hloc_in hp1 h51 hz1_1 h01
        ⟨hp5, h5z1, hpz1_a, h50, hp0.symm, hz1_0.symm⟩
    have hz1_4 : D z1 v4 := by
      have hne_z1_4 : z1 ≠ v4 := fun e => hz1_0.2.2 (e ▸ h04)
      have hn4z1 : ¬ D v4 z1 := fun h4z1 =>
        hnoTC ⟨v4, p, v5, z1, h4p, hp5, h4z1, h5z1, h54.symm, hpz1⟩
      by_contra hnz1_4
      have hz1_4_na : NonAdj D z1 v4 := ⟨hne_z1_4, hnz1_4, hn4z1⟩
      have hz1_0_a : D z1 v0 :=
        common_witness_in_inN hfree hcomp hnoTC hloc_in
          h51 hz1_1 h41 h01 h5z1 h54 hz1_4_na h50 h04
      exact hz1_0.2.1 hz1_0_a
    obtain ⟨a0, h0a0, ha0z1⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp hz1_0.symm
    obtain ⟨c0, hz1c0, hc00⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp hz1_0
    have ha0_1 : D a0 v1 := relay_mem_inN_of_not_tc hfree hnoTC h01 hz1_1 hz1_0.symm h0a0 ha0z1
    have hc0_1 : D c0 v1 := relay_mem_inN_of_not_tc hfree hnoTC hz1_1 h01 hz1_0 hz1c0 hc00
    have ha0c0 : NonAdj D a0 c0 :=
      ⟨fun e => hasym h0a0 (e ▸ hc00), fun e => hno3 h0a0 e hc00, fun e => hno3 ha0z1 hz1c0 e⟩
    have h5a0 : D v5 a0 := by
      by_contra hn5a0
      have h5a0_na : NonAdj D v5 a0 :=
        ⟨fun e => hasym h50 (e ▸ h0a0), hn5a0, fun e => hno3 h50 h0a0 e⟩
      exact hnoTC ⟨v5, v0, a0, z1, h50, h0a0, h5z1, ha0z1, h5a0_na, hz1_0.symm⟩
    have ha0_4 : D a0 v4 := by
      by_contra hna0_4
      have ha0_4_na : NonAdj D a0 v4 :=
        ⟨fun e => h54.2.1 (e ▸ h5a0), hna0_4, fun e => hno3 ha0z1 hz1_4 e⟩
      exact hnoTC ⟨v0, a0, z1, v4, h0a0, ha0z1, h04, hz1_4, hz1_0.symm, ha0_4_na⟩
    have ha0_2 : NonAdj D a0 v2 := by
      refine ⟨fun e => hasym h12 (e ▸ ha0_1), ?_, fun e => hno3 ha0_1 h12 e⟩
      intro ha0_2_a
      have ⟨hz1_2_a, _⟩ := dominated_by_cycle_of_two_hits_adj hfree hcomp hnoTC hloc_in
        h12 h01 ha0_1 hz1_1 hc0_1 h0a0 ha0z1 hz1c0 hc00 hz1_0.symm ha0c0 h02 ha0_2_a
      exact hz1_2.2.1 hz1_2_a
    have hne_a0_3 : a0 ≠ v3 := fun e => h53.2.1 (e ▸ h5a0)
    by_cases ha0_3 : D a0 v3
    · exact hnoTC ⟨a0, v1, v2, v3, ha0_1, h12, ha0_3, h23, ha0_2, h13⟩
    · by_cases h3a0 : D v3 a0
      · have ⟨h52_a, _⟩ := dominates_cycle_of_two_hits_adj hfree hcomp hnoTC hloc
          h50 h0a0 h01 h02 h03 ha0_1 h12 h23 h3a0 ha0_2 h13 h5a0 h51
        exact h52.2.1 h52_a
      · exact hloc.1 v0 a0 v4 v1 v3 h0a0 h04 h01 h03
          ⟨ha0_4, h41, ha0_1, h34, ⟨hne_a0_3.symm, h3a0, ha0_3⟩, h13.symm⟩
  have h5z1 : NonAdj D v5 z1 := ⟨hne_5z1, hn5z1, hnz1_5⟩
  -- Step 3: Pick `a ∈ I_1` with `v5 → a → z1`, derive `OutPend(z1, v1, uu, vv)` inside `O_a`!
  obtain ⟨a, h5a, haz1⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp h5z1
  have ha1 : D a v1 := relay_mem_inN_of_not_tc hfree hnoTC h51 hz1_1 h5z1 h5a haz1
  have h0a : D v0 a :=
    common_witness_in_inN hfree hcomp hnoTC hloc_in
      h51 h01 hz1_1 ha1 h50 h5z1 hz1_0.symm h5a haz1
  have ha2 : D a v2 := by
    have hne_a2 : a ≠ v2 := fun e => hasym h12 (e ▸ ha1)
    have hn2a : ¬ D v2 a := fun e => hno3 ha1 h12 e
    by_contra hna2
    have ha2_na : NonAdj D a v2 := ⟨hne_a2, hna2, hn2a⟩
    obtain ⟨yp, h2yp, hypa⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcomp ha2_na.symm
    have h0yp : D v0 yp := relay_mem_outN_of_not_tc hfree hnoTC h02 h0a ha2_na.symm h2yp hypa
    have h1yp : NonAdj D v1 yp :=
      ⟨fun e => hasym h12 (e ▸ h2yp), fun e => hno3 hypa ha1 e, fun e => hno3 h12 h2yp e⟩
    have ⟨h52_a, _⟩ := dominates_cycle_of_two_hits_adj hfree hcomp hnoTC hloc
      h50 h0a h01 h02 h0yp ha1 h12 h2yp hypa ha2_na h1yp h5a h51
    exact h52.2.1 h52_a
  have hau : D a uu := by
    by_contra hnau
    have hau_na : NonAdj D a uu :=
      ⟨fun e => hasym h1u (e ▸ ha1), hnau, fun e => hno3 ha1 h1u e⟩
    exact hnoTC ⟨a, z1, uu, v2, haz1, hz1u, ha2, hu2, hau_na, hz1_2⟩
  have ⟨hav, _⟩ := dominates_cycle_of_two_hits_adj hfree hcomp hnoTC hloc
    ha1 h1u h12 h1v h1bp hu2 h2v hvbp hbpu hvu.symm h2bp hau ha2
  exact hloc.2 a z1 v1 uu vv haz1 ha1 hau hav
    ⟨hz1_1, h1u, hz1u, h1v, hz1v.symm, hvu⟩

/-- **Complete Single-Leaf Strong-Induction Reduction of 1-Subgraph Razborov Collapse:**
    Refuting `HasPiece4 D` under `LocalOutPendantFree D ∧ LocalOutPendantFree (revAdj D)`
    immediately proves `¬ HasInducedOutPendant D ∧ ¬ HasInducedInPendant D` for EVERY finite
    maximal 3-free `¬TC` digraph. -/
theorem not_pendants_of_shortReturnComplete_not_tc_of_no_piece4
    (hnoP4 : ∀ m : ℕ, ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D 3 → ShortReturnComplete D 3 → ¬ HasInducedTwistedCircle D →
      LocalOutPendantFree D → LocalOutPendantFree (revAdj D) → ¬ HasPiece4 D) :
    ∀ n : ℕ, ∀ (D : Fin n → Fin n → Prop) [DecidableRel D],
      IsQFree D 3 → ShortReturnComplete D 3 → ¬ HasInducedTwistedCircle D →
      ¬ HasInducedOutPendant D ∧ ¬ HasInducedInPendant D := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ hfree hcomp hnoTC
    have hloc_of : ∀ (E : Fin n → Fin n → Prop) [DecidableRel E],
        IsQFree E 3 → ShortReturnComplete E 3 → ¬ HasInducedTwistedCircle E →
        LocalOutPendantFree E := by
      intro E _ hfE hcE htcE
      have hcard_lt : ∀ v : Fin n, (outN E v).card < n := fun v => by
        have hsub : outN E v ⊆ Finset.univ.erase v := fun x hx =>
          Finset.mem_erase.mpr
            ⟨fun h => by subst h; exact isQFree_irrefl (by decide) hfE x (mem_outN.mp hx),
             Finset.mem_univ x⟩
        have h1 := Finset.card_le_card hsub
        have h2 : (Finset.univ.erase v : Finset (Fin n)).card = n - 1 := by simp
        have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le v.1) v.isLt
        omega
      have hsub_free : ∀ v : Fin n,
          ∀ (e : Fin (outN E v).card ≃ {x : Fin n // x ∈ outN E v}),
          let E' : Fin (outN E v).card → Fin (outN E v).card → Prop := fun a b => E (e a).1 (e b).1
          ¬ HasInducedOutPendant E' ∧ ¬ HasInducedInPendant E' := by
        intro v e E'
        have hfE' : IsQFree E' 3 := by
          simpa [E'] using isQFree_transport e.symm (isQFree_subtype hfE (· ∈ outN E v))
        have hcE' : ShortReturnComplete E' 3 := by
          intro a b
          have hva : E v (e a).1 := mem_outN.mp (e a).2
          have hvb : E v (e b).1 := mem_outN.mp (e b).2
          by_cases hab_eq : a = b
          · subst hab_eq; exact Or.inr ⟨0, by decide, rfl⟩
          · by_cases hba : E (e b).1 (e a).1
            · exact Or.inl hba
            · by_cases hab : E (e a).1 (e b).1
              · exact Or.inr ⟨1, by decide, ⟨b, hab, rfl⟩⟩
              · have hna : NonAdj E (e a).1 (e b).1 :=
                  ⟨fun h => hab_eq (e.injective (Subtype.ext h)), hab, hba⟩
                obtain ⟨c, hac, hcb⟩ := exists_twoPath_of_shortReturnComplete_nonAdj hcE hna
                have hvc : E v c := relay_mem_outN_of_not_tc hfE htcE hva hvb hna hac hcb
                let c' : Fin (outN E v).card := e.symm ⟨c, mem_outN.mpr hvc⟩
                have hc' : (e c').1 = c := by simp [c']
                exact Or.inr ⟨2, by decide,
                  ⟨c', by simpa [E', hc'] using hac, ⟨b, by simpa [E', hc'] using hcb, rfl⟩⟩⟩
        have htcE' : ¬ HasInducedTwistedCircle E' := by
          rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩
          exact htcE ⟨(e a).1, (e b).1, (e c).1, (e d).1, h1, h2, h3, h4,
            ⟨fun h => h5.1 (e.injective (Subtype.ext h)), h5.2.1, h5.2.2⟩,
            ⟨fun h => h6.1 (e.injective (Subtype.ext h)), h6.2.1, h6.2.2⟩⟩
        exact ih (outN E v).card (hcard_lt v) E' hfE' hcE' htcE'
      constructor
      · intro v a b c y hva hvb hvc hvy ⟨h1, h2, h3, h4, h5, h6⟩
        let e : Fin (outN E v).card ≃ {x : Fin n // x ∈ outN E v} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe (outN E v))).symm
        let fa := e.symm ⟨a, mem_outN.mpr hva⟩
        let fb := e.symm ⟨b, mem_outN.mpr hvb⟩
        let fc := e.symm ⟨c, mem_outN.mpr hvc⟩
        let fy := e.symm ⟨y, mem_outN.mpr hvy⟩
        have hfa : (e fa).1 = a := by simp [fa]
        have hfb : (e fb).1 = b := by simp [fb]
        have hfc : (e fc).1 = c := by simp [fc]
        have hfy : (e fy).1 = y := by simp [fy]
        exact (hsub_free v e).2 ⟨fa, fb, fc, fy,
          by simpa [hfa, hfb] using h1, by simpa [hfb, hfc] using h2,
          by simpa [hfa, hfc] using h3, by simpa [hfy, hfb] using h4,
          ⟨fun h => h5.1 (by rw [← hfy, ← hfa, h]), by simpa [hfy, hfa] using h5.2.1,
            by simpa [hfy, hfa] using h5.2.2⟩,
          ⟨fun h => h6.1 (by rw [← hfy, ← hfc, h]), by simpa [hfy, hfc] using h6.2.1,
            by simpa [hfy, hfc] using h6.2.2⟩⟩
      · intro v a b c y hva hvb hvc hvy ⟨h1, h2, h3, h4, h5, h6⟩
        let e : Fin (outN E v).card ≃ {x : Fin n // x ∈ outN E v} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe (outN E v))).symm
        let fa := e.symm ⟨a, mem_outN.mpr hva⟩
        let fb := e.symm ⟨b, mem_outN.mpr hvb⟩
        let fc := e.symm ⟨c, mem_outN.mpr hvc⟩
        let fy := e.symm ⟨y, mem_outN.mpr hvy⟩
        have hfa : (e fa).1 = a := by simp [fa]
        have hfb : (e fb).1 = b := by simp [fb]
        have hfc : (e fc).1 = c := by simp [fc]
        have hfy : (e fy).1 = y := by simp [fy]
        exact (hsub_free v e).1 ⟨fa, fb, fc, fy,
          by simpa [hfa, hfb] using h1, by simpa [hfb, hfc] using h2,
          by simpa [hfa, hfc] using h3, by simpa [hfb, hfy] using h4,
          ⟨fun h => h5.1 (by rw [← hfy, ← hfa, h]), by simpa [hfy, hfa] using h5.2.1,
            by simpa [hfy, hfa] using h5.2.2⟩,
          ⟨fun h => h6.1 (by rw [← hfy, ← hfc, h]), by simpa [hfy, hfc] using h6.2.1,
            by simpa [hfy, hfc] using h6.2.2⟩⟩
    have hloc := hloc_of D hfree hcomp hnoTC
    have hloc_in := hloc_of (revAdj D) (isQFree_revAdj hfree) (shortReturnComplete_revAdj hcomp)
      (fun htc => hnoTC (hasInducedTwistedCircle_revAdj_iff.mp htc))
    have hnoOut : ¬ HasInducedOutPendant D := by
      intro hout
      rcases exists_inSplit_of_outPendant hfree hcomp hnoTC hout with h2v | h1v
      · exact no_twoVertex_inSplit_of_local_free hfree hcomp hnoTC hloc h2v
      · exact hnoP4 n D hfree hcomp hnoTC hloc hloc_in
          (hasPiece4_of_oneVertex_inSplit hfree hcomp hnoTC hloc h1v)
    exact ⟨hnoOut, not_inPendant_of_shortReturnComplete_not_tc_outPendant hfree hcomp hnoTC hnoOut⟩

/-- **Single-Leaf Literal `CH(3)` Corollary (`¬ HasPiece4 ⟹ Maximal 3-Free ∧ ¬TC ⟹ CH(3)`):** -/
theorem ch3_of_shortReturnComplete_not_tc_of_no_piece4
    (hnoP4 : ∀ m : ℕ, ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D 3 → ShortReturnComplete D 3 → ¬ HasInducedTwistedCircle D →
      LocalOutPendantFree D → LocalOutPendantFree (revAdj D) → ¬ HasPiece4 D)
    (n : ℕ) (hn : 0 < n) (D : Fin n → Fin n → Prop) [DecidableRel D]
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) :
    ∃ v : Fin n, 3 * (outN D v).card < n := by
  have hnoOut := (not_pendants_of_shortReturnComplete_not_tc_of_no_piece4 hnoP4 n D hfree hcomp hnoTC).1
  exact ch3_of_shortReturnComplete_not_tc_outPendant n hn D hfree hcomp hnoTC hnoOut

/-- **Unconditional 1-Subgraph Collapse (`Maximal 3-Free ∧ ¬TC ⟹ ¬OutPend ∧ ¬InPend`):**
    Every finite maximal 3-free digraph avoiding an induced `Twisted Circle` automatically avoids
    BOTH `Out-Pendant` and `In-Pendant`. -/
theorem not_pendants_of_shortReturnComplete_not_tc
    (n : ℕ) (D : Fin n → Fin n → Prop) [DecidableRel D]
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) :
    ¬ HasInducedOutPendant D ∧ ¬ HasInducedInPendant D :=
  not_pendants_of_shortReturnComplete_not_tc_of_no_piece4
    (fun _ _ _ hf hc htc hl hli => no_piece4_of_local_free hf hc htc hl hli)
    n D hfree hcomp hnoTC

/-- **Single-Forbidden-Subgraph Razborov Theorem (`Maximal 3-Free ∧ ¬TC ⟹ CH(3)`):**
    Every finite maximal 3-free digraph avoiding an induced `Twisted Circle` satisfies
    `∃ v, 3 * |O_v| < n`. -/
theorem ch3_of_shortReturnComplete_not_tc
    (n : ℕ) (hn : 0 < n) (D : Fin n → Fin n → Prop) [DecidableRel D]
    (hfree : IsQFree D 3) (hcomp : ShortReturnComplete D 3)
    (hnoTC : ¬ HasInducedTwistedCircle D) :
    ∃ v : Fin n, 3 * (outN D v).card < n :=
  ch3_of_shortReturnComplete_not_tc_of_no_piece4
    (fun _ _ _ hf hc htc hl hli => no_piece4_of_local_free hf hc htc hl hli)
    n hn D hfree hcomp hnoTC

/-- **Literal `CH(3)` for Maximal 3-Free `¬TC` Digraphs:** -/
theorem literal_CH3_of_shortReturnComplete_not_tc
    {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (_hr : 0 < r) (hnr : n ≤ 3 * r)
    (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r)
    (hcomp : ShortReturnComplete (chAdj G n) 3)
    (hnoTC : ¬ HasInducedTwistedCircle (chAdj G n)) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hnocyc
  have hfree := ch_noCycle_to_isQFree hloop hnocyc
  obtain ⟨v, hv⟩ := ch3_of_shortReturnComplete_not_tc n hn (chAdj G n) hfree hcomp hnoTC
  have hdeg := ch_minOutdeg_to_finset_card hmin v
  omega

/-- **Unconditional `Twisted Circle` Obstruction on Minimal `CH(3)` Counterexamples:**
    Every `LeastLiteralCHCounterexample 3 r n` MUST contain an induced `Twisted Circle`. -/
theorem exists_tc_of_least3 {r n : ℕ}
    (O : LeastLiteralCHCounterexample 3 r n) :
    HasInducedTwistedCircle O.adj := by
  by_contra hnoTC
  obtain ⟨v, hv⟩ := ch3_of_shortReturnComplete_not_tc n O.hn O.adj O.hfree O.hcomplete hnoTC
  have hdeg := O.hdeg v
  have hnq := O.hnq
  omega

end

end LeanCH.DirectCapstone.CH3Capstone
