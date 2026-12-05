import checkpoints.shen_extension.FlatOrbitSaturation
import checkpoints.shen_extension.FlatExchangeTriangle
import checkpoints.shen_extension.FlatChildExchange
import checkpoints.shen_extension.FlatChildClosure

/-!
# Structural Collapse of Missing Native Arcs (`D \ E`) on Flat Periodic Orbits

Bridges `FlatOrbitSaturation`, `FlatExchangeTriangle`, `FlatChildClosure`, and
`FlatChildExchange` directly to the full native digraph `X.D` inside the
`hEveryChildFlat` frontier of `Capstone.lean` (zero `sorry`, zero `native_decide`,
standard axioms only):

1. **Exact bipartition and middle-block localization of `D \ E` (`defectVerts_in_middle_block`,
   `defectVerts_nonempty_sides`):**
   - Every vertex incident to any dropped native arc `(u → v) ∈ X.D \ graph X.D F` lies in
     `gone a ∪ gone (go a)` at *every* periodic state `a : periodicPts go`, and every such
     vertex in `gone (go a)` lies strictly inside the middle block
     `current a \ (previous a ∪ current (go a))`.
2. **Elimination of `m = 1` omissions for `D \ E ≠ ∅` (`defect_mark_omission_bound`,
   `defect_forces_two_omissions`, `singleton_omission_forces_source_eq`,
   `singleton_defect_period_two`):**
   - Because `FullFamilySchedule.Mark` produces a vertex `y ∈ current (go a) ∩ (current a \ previous a)`
     disjoint from the middle block `current a \ (previous a ∪ current (go a))`, every periodic
     state `a` satisfies `(defectVerts ∩ gone (go a)).card + 1 ≤ (gone a).card`.
   - Hence `D \ E ≠ ∅` unconditionally forces `2 ≤ (gone a).card` and
     `(X.V \ gone a).card + 1 < X.V.card` at *every* periodic state `a` (automatically
     unlocking `FlatChildClosure.heavy_return` and `FlatChildClosure.on_child` on `X.D`).
   - Contrapositively, if even *one* periodic state `a` has `(gone a).card ≤ 1` and a `Mark`
     step, then `BRsub.Sat q E X.V` and `∀ u v ∈ X.V, E u v = X.D u v`.
   - Without `Mark`, `m = 1` and `D \ E ≠ ∅` collapses to a unique dropped arc `u → v`,
     `gone s ∈ {{u}, {v}}`, `go (go s) = s`, and `Function.minimalPeriod go s = 2`.
3. **One-step balanced isomorphism eliminates `D \ E` (`defect_iso_size_lower`,
   `iso_balanced_forces_source_eq`):**
   - Under *even one* periodic step with an overlap-fixing `E`-isomorphism `e : U_a ≃ U_{go a}`,
     `(defectVerts ∩ gone (go a)).card + (q + 1) ≤ 2 * (gone (go a)).card`.
   - Hence `2 * (gone (go a)).card = q + 1` at a *single* isomorphic step immediately forces
     `BRsub.Sat q E X.V` and `∀ u v ∈ X.V, E u v = X.D u v`, removing the 3-step `period_three`
     requirement of `odd_saturated`.
4. **Native `X.D` lift of every flat child & dropped-arc weight cap (`flat_child_native_D_laws`,
   `defect_heavy_in_out_cap`, `periodic_defect_on_child`):**
   - Lifts every flat saturated child `(U, p, z)` of `E` identically to `X.D`, yielding exact
     omission-payment equations on `X.V \ U` for any equalized native laws `(w, π, c)` (such as
     `seedW`, `nativeReverse`, `seedC`), and proves that whenever `D \ E ≠ ∅` every periodic
     state `a` triggers `FlatChildClosure.on_child` on `X.D` together with the dropped-arc
     weight ceiling `q * realOutW E U_a z_a u + q * realMass (defectOut u) z_a ≤ 1` at every
     heavy-in omitted vertex `u ∈ gone a` (and the dual ceiling at every heavy-out vertex).
5. **Isomorphic image cycle `e(B)`, exact index locking, and defect chain bounds
   (`cycle_chain_bridge`, `iso_image_cycle_and_index_lock`, `defect_iso_chain_bounds`):**
   - At any isomorphic periodic step `a`, `e(B) = (B ∩ C) ∪ (A \ B)` is itself a `(q + 1)`-cycle
     of `E`, every vertex `w ∈ (A \ B) ∩ (C \ B)` sits at the *exact same chain index* on `A \ B`
     and `C \ B` (`g j = c r → j = r`), and every dropped native arc `(u → v) ∈ X.D \ E` obeys
     explicit `X.D`-girth index bounds both through `B ∩ C` (`j ≤ i + 1` / `i ≤ j + 1`) and
     through the `A ∩ B` sub-interval (`t + k ≤ i → j + k + t ≤ i + 1`, `i < t → m + i ≤ j + t + 1`).
-/

namespace LeanCH.BR.FlatDefectCollapse

open Finset Function BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open Closure Closure.ShortestCycleWeights Closure.FirstPacketBarrier Closure.MarkedCyclePeeling
open Closure.PairedFamilyLoop Closure.RawRepairAlternative
open Closure.FlatOrbitSaturation Closure.FlatExchangeTriangle Closure.FlatChildExchange
open Closure.FlatChildClosure Closure.FlatExchangeChain

/-! ### Section 1: Exact Bipartition and Middle-Block Localization of `D \ E` -/

/-- All vertices of `V` incident to at least one dropped native arc `D w z = true ∧ E w z = false`
(in either orientation). -/
def defectVerts (D E : CH.Digraph) (V : Finset ℕ) : Finset ℕ :=
  V.filter (fun w => ∃ z ∈ V, (D w z = true ∧ E w z = false) ∨ (D z w = true ∧ E z w = false))

/-- Every vertex incident to a dropped native arc alternates strictly between `previous a` and
`current a` along `go`. -/
lemma defectVert_switches {q n} (X : Model q n) (hq : 1 ≤ q) {F : Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, previous (go s) = current s)
    (sat : ∀ a : periodicPts go, BRsub.Sat q (graph X.D F) (X.V \ gone a.val))
    (a : periodicPts go) {w : ℕ} (hw : w ∈ defectVerts X.D (graph X.D F) X.V) :
    w ∈ current a.val ↔ w ∉ previous a.val := by
  obtain ⟨wv, z, zv, ⟨harc, hmiss⟩ | ⟨harc, hmiss⟩⟩ := mem_filter.mp hw
  · exact (phase_cut X hq go join sat a wv zv harc hmiss).2.2.1
  · exact (phase_cut X hq go join sat a zv wv harc hmiss).2.2.2

/-- Every vertex of `defectVerts` lies in `gone a ∪ gone (go a)` for every periodic state `a`,
and every vertex of `defectVerts ∩ gone (go a)` lies strictly in the middle block
`current a \ (previous a ∪ current (go a))`. -/
theorem defectVerts_in_middle_block {q n} (X : Model q n) (hq : 1 ≤ q) {F : Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, previous (go s) = current s)
    (sat : ∀ a : periodicPts go, BRsub.Sat q (graph X.D F) (X.V \ gone a.val))
    (a : periodicPts go) :
    let E := graph X.D F
    defectVerts X.D E X.V ⊆ gone a.val ∪ gone (go a.val) ∧
    Disjoint (defectVerts X.D E X.V ∩ gone a.val) (defectVerts X.D E X.V ∩ gone (go a.val)) ∧
    defectVerts X.D E X.V ∩ gone (go a.val) ⊆
      current a.val \ (previous a.val ∪ current (go a.val)) := by
  intro E
  let b : periodicPts go := CycleSlotOrbit.base go a
  have hb : b.val = go a.val := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hsw_a := defectVert_switches X hq go join sat a hw
    have hsw_b := defectVert_switches X hq go join sat b hw
    rw [hb, join a.val] at hsw_b
    by_cases hpa : w ∈ previous a.val
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hpa, fun hca => (hsw_a.mp hca) hpa⟩)
    · have hca : w ∈ current a.val := hsw_a.mpr hpa
      have hnc : w ∉ current (go a.val) := fun hc => (hsw_b.mp hc) hca
      exact mem_union_right _ (mem_sdiff.mpr ⟨(join a.val).symm ▸ hca, hnc⟩)
  · rw [disjoint_left]
    intro w h1 h2
    have hg1 := (mem_inter.mp h1).2
    have hg2 := (mem_inter.mp h2).2
    exact (mem_sdiff.mp hg1).2 ((join a.val) ▸ (mem_sdiff.mp hg2).1)
  · intro w hw
    obtain ⟨hdef, hgb⟩ := mem_inter.mp hw
    have hsw_a := defectVert_switches X hq go join sat a hdef
    have hca : w ∈ current a.val := (join a.val) ▸ (mem_sdiff.mp hgb).1
    have hnc : w ∉ current (go a.val) := (mem_sdiff.mp hgb).2
    have hnpa : w ∉ previous a.val := hsw_a.mp hca
    exact mem_sdiff.mpr ⟨hca, fun hu => (mem_union.mp hu).elim hnpa hnc⟩

/-- Any dropped native arc `(u → v) ∈ X.D \ E` puts one endpoint in `defectVerts ∩ gone a`
and the other in `defectVerts ∩ gone (go a)` at every periodic state `a`. -/
lemma defectVerts_nonempty_sides {q n} (X : Model q n) (hq : 1 ≤ q) {F : Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, previous (go s) = current s)
    (sat : ∀ a : periodicPts go, BRsub.Sat q (graph X.D F) (X.V \ gone a.val))
    (a : periodicPts go) {u v : ℕ} (hu : u ∈ X.V) (hv : v ∈ X.V)
    (harc : X.D u v = true) (hmiss : graph X.D F u v = false) :
    let E := graph X.D F
    (defectVerts X.D E X.V ∩ gone a.val).Nonempty ∧
      (defectVerts X.D E X.V ∩ gone (go a.val)).Nonempty := by
  intro E
  let b : periodicPts go := CycleSlotOrbit.base go a
  have hb : b.val = go a.val := rfl
  have hpc_a := phase_cut X hq go join sat a hu hv harc hmiss
  have hpc_b := phase_cut X hq go join sat b hu hv harc hmiss
  rw [hb, join a.val] at hpc_b
  have hud : u ∈ defectVerts X.D E X.V := mem_filter.mpr ⟨hu, v, hv, Or.inl ⟨harc, hmiss⟩⟩
  have hvd : v ∈ defectVerts X.D E X.V := mem_filter.mpr ⟨hv, u, hu, Or.inr ⟨harc, hmiss⟩⟩
  by_cases hpu : u ∈ previous a.val
  · have hcu : u ∉ current a.val := fun hc => (hpc_a.2.2.1.mp hc) hpu
    have hnpv : v ∉ previous a.val := hpc_a.1.mp hpu
    have hcv : v ∈ current a.val := hpc_a.2.2.2.mpr hnpv
    have hncv : v ∉ current (go a.val) := fun hc => (hpc_b.2.2.2.mp hc) hcv
    exact ⟨⟨u, mem_inter.mpr ⟨hud, mem_sdiff.mpr ⟨hpu, hcu⟩⟩⟩,
      ⟨v, mem_inter.mpr ⟨hvd, mem_sdiff.mpr ⟨(join a.val).symm ▸ hcv, hncv⟩⟩⟩⟩
  · have hcu : u ∈ current a.val := hpc_a.2.2.1.mpr hpu
    have hncu : u ∉ current (go a.val) := fun hc => (hpc_b.2.2.1.mp hc) hcu
    have hpv : v ∈ previous a.val := by_contra fun hnpv => hpu (hpc_a.1.mpr hnpv)
    have hcv : v ∉ current a.val := fun hc => (hpc_a.2.2.2.mp hc) hpv
    exact ⟨⟨v, mem_inter.mpr ⟨hvd, mem_sdiff.mpr ⟨hpv, hcv⟩⟩⟩,
      ⟨u, mem_inter.mpr ⟨hud, mem_sdiff.mpr ⟨(join a.val).symm ▸ hcu, hncu⟩⟩⟩⟩

/-! ### Section 2: Mark-Disjointness, Elimination of `m = 1` Defects, and Period-2 Collapse -/

/-- **Pointwise omission-size lower bound from a `Mark` step:**
the defect vertices in `gone (go a)` and the marked overlap `current (go a) ∩ (current a \ previous a)`
are disjoint subsets of `current a \ previous a`, which has the same cardinality as `gone a`. -/
theorem defect_mark_omission_bound {q n} (X : Model q n) (hq : 1 ≤ q) {F : Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, previous (go s) = current s)
    (sat : ∀ a : periodicPts go, BRsub.Sat q (graph X.D F) (X.V \ gone a.val))
    (a : periodicPts go)
    (ca : Cycle (graph X.D F) X.V q (previous a.val))
    (cb : Cycle (graph X.D F) X.V q (current a.val))
    {x : ℕ → ℚ} {send : ↥(previous a.val) ≃ ↥(previous (go a.val))}
    (mark : previous (go a.val) = current a.val ∧ ∃ b, ∃ r : ↥(previous a.val),
      graph X.D F b r = false ∧ graph X.D F b (send r) = true ∧
      FullFamilySchedule.Mark q (graph X.D F) X.V x a.val (go a.val) send b (send r) r) :
    let E := graph X.D F
    (defectVerts X.D E X.V ∩ gone (go a.val)).card +
      (current (go a.val) ∩ (current a.val \ previous a.val)).card ≤ (gone a.val).card ∧
    (defectVerts X.D E X.V ∩ gone (go a.val)).card + 1 ≤ (gone a.val).card := by
  classical
  intro E
  let A := previous a.val
  let B := current a.val
  let C := current (go a.val)
  let L := defectVerts X.D E X.V ∩ gone (go a.val)
  let R := C ∩ (B \ A)
  have hLsub : L ⊆ B \ (A ∪ C) := (defectVerts_in_middle_block X hq go join sat a).2.2
  have hdisj : Disjoint L R := by
    rw [disjoint_left]
    intro w hwL hwR
    have h1 := mem_sdiff.mp (hLsub hwL)
    have h2 := mem_inter.mp hwR
    exact h1.2 (mem_union_right _ h2.1)
  have hunion : L ∪ R ⊆ B \ A := by
    intro w hw
    rcases mem_union.mp hw with hwL | hwR
    · have h1 := mem_sdiff.mp (hLsub hwL)
      exact mem_sdiff.mpr ⟨h1.1, fun hA => h1.2 (mem_union_left _ hA)⟩
    · exact (mem_inter.mp hwR).2
  have hcardBA : (B \ A).card = (A \ B).card := by
    have h1 := card_sdiff_add_card_inter A B
    have h2 := card_sdiff_add_card_inter B A
    have hA : A.card = q + 1 := ca.size
    have hB : B.card = q + 1 := cb.size
    rw [inter_comm B A, hB] at h2
    rw [hA] at h1
    omega
  have hsum : L.card + R.card ≤ (gone a.val).card := by
    calc
      L.card + R.card = (L ∪ R).card := (card_union_of_disjoint hdisj).symm
      _ ≤ (B \ A).card := card_le_card hunion
      _ = (gone a.val).card := hcardBA
  obtain ⟨_, _, _, _, _, _, _, _, _, hyR, _⟩ := mark
  have hRpos : 1 ≤ R.card := Nat.succ_le_of_lt (card_pos.mpr ⟨_, hyR⟩)
  dsimp only [L, R] at hsum hRpos
  exact ⟨hsum, by omega⟩

/-- **Automatic `m ≥ 2` and induction room whenever `D \ E ≠ ∅`:**
any dropped native arc forces `(gone a).card ≥ 2` and `(X.V \ gone a).card + 1 < X.V.card`
at every periodic state `a` carrying a `Mark` step. -/
theorem defect_forces_two_omissions {q n} (X : Model q n) (hq : 1 ≤ q) {F : Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, previous (go s) = current s)
    (sat : ∀ a : periodicPts go, BRsub.Sat q (graph X.D F) (X.V \ gone a.val))
    (a : periodicPts go)
    (ca : Cycle (graph X.D F) X.V q (previous a.val))
    (cb : Cycle (graph X.D F) X.V q (current a.val))
    {x : ℕ → ℚ} {send : ↥(previous a.val) ≃ ↥(previous (go a.val))}
    (mark : previous (go a.val) = current a.val ∧ ∃ b, ∃ r : ↥(previous a.val),
      graph X.D F b r = false ∧ graph X.D F b (send r) = true ∧
      FullFamilySchedule.Mark q (graph X.D F) X.V x a.val (go a.val) send b (send r) r)
    {u v : ℕ} (hu : u ∈ X.V) (hv : v ∈ X.V)
    (harc : X.D u v = true) (hmiss : graph X.D F u v = false) :
    2 ≤ (gone a.val).card ∧ (X.V \ gone a.val).card + 1 < X.V.card := by
  have hbound := (defect_mark_omission_bound X hq go join sat a ca cb mark).2
  have hne := (defectVerts_nonempty_sides X hq go join sat a hu hv harc hmiss).2
  have hpos : 0 < (defectVerts X.D (graph X.D F) X.V ∩ gone (go a.val)).card := card_pos.mpr hne
  have htwo : 2 ≤ (gone a.val).card := by omega
  have hgsub : gone a.val ⊆ X.V := sdiff_subset.trans ca.sub
  have hsplit := card_sdiff_add_card_eq_card hgsub
  exact ⟨htwo, by omega⟩

/-- **Singleton-omission saturation (`m = 1` immediately forces `E = X.D` on all of `X.V`):**
if even *one* periodic state `a` has `(gone a).card ≤ 1` and a `Mark` step, then the selected
graph `E = graph X.D F` is already saturated on `X.V` and agrees identically with `X.D`. -/
theorem singleton_omission_forces_source_eq {q n} (X : Model q n) (hq : 1 ≤ q) {F : Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, previous (go s) = current s)
    (sat : ∀ a : periodicPts go, BRsub.Sat q (graph X.D F) (X.V \ gone a.val))
    (a : periodicPts go)
    (ca : Cycle (graph X.D F) X.V q (previous a.val))
    (cb : Cycle (graph X.D F) X.V q (current a.val))
    {x : ℕ → ℚ} {send : ↥(previous a.val) ≃ ↥(previous (go a.val))}
    (mark : previous (go a.val) = current a.val ∧ ∃ b, ∃ r : ↥(previous a.val),
      graph X.D F b r = false ∧ graph X.D F b (send r) = true ∧
      FullFamilySchedule.Mark q (graph X.D F) X.V x a.val (go a.val) send b (send r) r)
    (small_gone : (gone a.val).card ≤ 1) :
    let E := graph X.D F
    BRsub.Sat q E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v := by
  intro E
  rcases FlatOrbitSaturation.frontier X hq go join sat with
    hfull | ⟨u, hu, v, hv, harc, hmiss, _⟩
  · exact hfull
  · exfalso
    have htwo := (defect_forces_two_omissions X hq go join sat a ca cb mark hu hv harc hmiss).1
    omega

/-- **Exact period-2 and single-arc collapse when `m = 1` without `Mark`:**
under `sat`, `join`, and `(gone s).card = 1` on `periodicPts go` (with a witness `a0`), any
dropped native arc `u → v` is the *unique* arc of `X.D \ E` on `X.V`, every periodic state `s`
satisfies `gone s ∈ {{u}, {v}}`, `go (go s) = s`, and `Function.minimalPeriod go s = 2`. -/
theorem singleton_defect_period_two {q n} (X : Model q n) (hq : 2 ≤ q) {F : Family}
    (cycles : ∀ M ∈ F, Cycle (graph X.D F) X.V q M)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, previous (go s) = current s)
    (sat : ∀ a : periodicPts go, BRsub.Sat q (graph X.D F) (X.V \ gone a.val))
    (one : ∀ a : periodicPts go, (gone a.val).card = 1)
    (a0 : periodicPts go)
    {u v : ℕ} (hu : u ∈ X.V) (hv : v ∈ X.V)
    (harc : X.D u v = true) (hmiss : graph X.D F u v = false) :
    let E := graph X.D F
    (∀ x ∈ X.V, ∀ y ∈ X.V, X.D x y = true → E x y = false → x = u ∧ y = v) ∧
    (∀ s : periodicPts go,
      ((gone s.val = {u} ∧ gone (go s.val) = {v}) ∨ (gone s.val = {v} ∧ gone (go s.val) = {u})) ∧
      go (go s.val) = s.val ∧ Function.minimalPeriod go s.val = 2) := by
  classical
  intro E
  have hcyc_prev (s : PairedFamilyLoop.State F) : Cycle E X.V q (previous s) :=
    cycles _ (mem_product.mp (mem_filter.mp s.property).1).1
  have hcyc_curr (s : PairedFamilyLoop.State F) : Cycle E X.V q (current s) :=
    cycles _ (mem_product.mp (mem_filter.mp s.property).1).2
  have hpair_gone (s : periodicPts go) :
      (gone s.val = {u} ∧ gone (go s.val) = {v}) ∨ (gone s.val = {v} ∧ gone (go s.val) = {u}) := by
    let t : periodicPts go := CycleSlotOrbit.base go s
    have ht : t.val = go s.val := rfl
    have hpc_s := phase_cut X (by omega : 1 ≤ q) go join sat s hu hv harc hmiss
    have hpc_t := phase_cut X (by omega : 1 ≤ q) go join sat t hu hv harc hmiss
    rw [ht, join s.val] at hpc_t
    have hs1 : (gone s.val).card = 1 := one s
    have ht1 : (gone (go s.val)).card = 1 := ht ▸ one t
    by_cases hpu : u ∈ previous s.val
    · left
      have hu_g : u ∈ gone s.val := mem_sdiff.mpr ⟨hpu, fun hc => (hpc_s.2.2.1.mp hc) hpu⟩
      have hcv : v ∈ current s.val := hpc_s.2.2.2.mpr (hpc_s.1.mp hpu)
      have hv_g : v ∈ gone (go s.val) :=
        mem_sdiff.mpr ⟨(join s.val).symm ▸ hcv, fun hc => (hpc_t.2.2.2.mp hc) hcv⟩
      exact ⟨(eq_of_subset_of_card_le (singleton_subset_iff.mpr hu_g) (by simpa using hs1.le)).symm,
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv_g) (by simpa using ht1.le)).symm⟩
    · right
      have hpv : v ∈ previous s.val := by_contra fun hnpv => hpu (hpc_s.1.mpr hnpv)
      have hv_g : v ∈ gone s.val := mem_sdiff.mpr ⟨hpv, fun hc => (hpc_s.2.2.2.mp hc) hpv⟩
      have hcu : u ∈ current s.val := hpc_s.2.2.1.mpr hpu
      have hu_g : u ∈ gone (go s.val) :=
        mem_sdiff.mpr ⟨(join s.val).symm ▸ hcu, fun hc => (hpc_t.2.2.1.mp hc) hcu⟩
      exact ⟨(eq_of_subset_of_card_le (singleton_subset_iff.mpr hv_g) (by simpa using hs1.le)).symm,
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu_g) (by simpa using ht1.le)).symm⟩
  have hret_cycle (s : periodicPts go) : current (go s.val) = previous s.val := by
    let A := previous s.val
    let B := current s.val
    let C := current (go s.val)
    have hA : A.card = q + 1 := (hcyc_prev s.val).size
    have hB : B.card = q + 1 := (hcyc_curr s.val).size
    have hC : C.card = q + 1 := (hcyc_curr (go s.val)).size
    have hstep (p₁ p₂ : ℕ) (h1 : gone s.val = {p₁}) (h2 : gone (go s.val) = {p₂})
        (hp1C : p₁ ∈ C) (hp2nA : p₂ ∉ A) : C = A := by
      have hp1A : p₁ ∈ A := (mem_sdiff.mp (h1.symm ▸ mem_singleton_self p₁)).1
      have hp1nB : p₁ ∉ B := (mem_sdiff.mp (h1.symm ▸ mem_singleton_self p₁)).2
      have hp2B : p₂ ∈ B := by
        have h := (mem_sdiff.mp (h2.symm ▸ mem_singleton_self p₂)).1
        rwa [join s.val] at h
      have hp2nC : p₂ ∉ C := (mem_sdiff.mp (h2.symm ▸ mem_singleton_self p₂)).2
      have hBA_card : (B \ A).card = 1 := by
        have c1 := card_sdiff_add_card_inter A B
        have c2 := card_sdiff_add_card_inter B A
        rw [hA] at c1
        rw [inter_comm B A, hB] at c2
        have hAB1 : (A \ B).card = 1 := by simpa [gone, A, B] using congrArg card h1
        omega
      have hCB_card : (C \ B).card = 1 := by
        have c1 := card_sdiff_add_card_inter B C
        have c2 := card_sdiff_add_card_inter C B
        rw [hB] at c1
        rw [inter_comm C B, hC] at c2
        have hBC1 : (B \ C).card = 1 := by simpa [gone, join s.val, B, C] using congrArg card h2
        omega
      have hBA_eq : B \ A = {p₂} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hp2B, hp2nA⟩))
          (by simpa using hBA_card.le)).symm
      have hCB_eq : C \ B = {p₁} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hp1C, hp1nB⟩))
          (by simpa using hCB_card.le)).symm
      have hBC_eq : B \ C = {p₂} := by simpa [gone, join s.val, B, C] using h2
      have hAB_eq : A \ B = {p₁} := h1
      ext z
      have h1' : z ∈ A \ B ↔ z = p₁ := by rw [hAB_eq, mem_singleton]
      have h2' : z ∈ B \ A ↔ z = p₂ := by rw [hBA_eq, mem_singleton]
      have h3' : z ∈ B \ C ↔ z = p₂ := by rw [hBC_eq, mem_singleton]
      have h4' : z ∈ C \ B ↔ z = p₁ := by rw [hCB_eq, mem_singleton]
      simp only [mem_sdiff] at h1' h2' h3' h4'
      tauto
    let t : periodicPts go := CycleSlotOrbit.base go s
    have ht : t.val = go s.val := rfl
    have hpc_s := phase_cut X (by omega : 1 ≤ q) go join sat s hu hv harc hmiss
    have hpc_t := phase_cut X (by omega : 1 ≤ q) go join sat t hu hv harc hmiss
    rw [ht, join s.val] at hpc_t
    rcases hpair_gone s with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have huA : u ∈ A := (mem_sdiff.mp (h1.symm ▸ mem_singleton_self u)).1
      have hunB : u ∉ B := (mem_sdiff.mp (h1.symm ▸ mem_singleton_self u)).2
      exact hstep u v h1 h2 (hpc_t.2.2.1.mpr hunB) (hpc_s.1.mp huA)
    · have hvA : v ∈ A := (mem_sdiff.mp (h1.symm ▸ mem_singleton_self v)).1
      have hvnB : v ∉ B := (mem_sdiff.mp (h1.symm ▸ mem_singleton_self v)).2
      have hunA : u ∉ A := fun huA => (hpc_s.1.mp huA) hvA
      exact hstep v u h1 h2 (hpc_t.2.2.2.mpr hvnB) hunA
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy hmiss_xy
    have hsub := (defectVerts_in_middle_block X (by omega : 1 ≤ q) go join sat a0).1
    have hxdef : x ∈ defectVerts X.D E X.V := mem_filter.mpr ⟨hx, y, hy, Or.inl ⟨hxy, hmiss_xy⟩⟩
    have hydef : y ∈ defectVerts X.D E X.V := mem_filter.mpr ⟨hy, x, hx, Or.inr ⟨hxy, hmiss_xy⟩⟩
    have hunion : gone a0.val ∪ gone (go a0.val) = {u, v} := by
      rcases hpair_gone a0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; ext w; simp
      · rw [h1, h2]; ext w; simp [or_comm]
    have hxuv : x ∈ ({u, v} : Finset ℕ) := hunion ▸ hsub hxdef
    have hyuv : y ∈ ({u, v} : Finset ℕ) := hunion ▸ hsub hydef
    rcases mem_insert.mp hxuv with rfl | hx'
    · rcases mem_insert.mp hyuv with rfl | hy'
      · exact (loopfree X.free (by omega) hu hxy).elim
      · exact ⟨rfl, mem_singleton.mp hy'⟩
    · have hxv : x = v := mem_singleton.mp hx'
      rw [hxv] at hxy
      rcases mem_insert.mp hyuv with rfl | hy'
      · exact (digonfree X.free hq hu hv harc hxy).elim
      · have hyv : y = v := mem_singleton.mp hy'
        rw [hyv] at hxy
        exact (loopfree X.free (by omega) hv hxy).elim
  · intro s
    let t : periodicPts go := CycleSlotOrbit.base go s
    have hret : go (go s.val) = s.val := by
      apply Subtype.ext
      exact Prod.ext ((join (go s.val)).trans (hret_cycle s))
        ((hret_cycle t).trans (join s.val))
    have hper2 : Function.IsPeriodicPt go 2 s.val := hret
    have hmin2 : Function.minimalPeriod go s.val = 2 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hper2.minimalPeriod_dvd with h1 | h2
      · have hfix := Function.isPeriodicPt_minimalPeriod go s.val
        rw [h1] at hfix
        have hdiff : previous s.val ≠ current s.val := (mem_filter.mp s.val.property).2
        exact (hdiff ((congrArg previous hfix).symm.trans (join s.val))).elim
      · exact h2
    exact ⟨hpair_gone s, hret, hmin2⟩

/-! ### Section 3: One-Step Balanced Isomorphism Eliminates `D \ E` -/

/-- **Quantitative omission-size lower bound under a single isomorphic step:**
if a periodic state `a` has an overlap-fixing `E`-isomorphism `e : U_a ≃ U_{go a}`, then
`(defectVerts ∩ gone (go a)).card + (q + 1) ≤ 2 * (gone (go a)).card`. -/
theorem defect_iso_size_lower {q n} (X : Model q n) (hq : 2 ≤ q) {F : Family}
    (small : SmallerSmallRow q X.V.card)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, previous (go s) = current s)
    (sat : ∀ a : periodicPts go, BRsub.Sat q (graph X.D F) (X.V \ gone a.val))
    {x : ℕ → ℚ} (xp : ∀ i ∈ X.V, 0 ≤ x i)
    (strict : ∀ i ∈ X.V, mass X.V x < WeightedSD.row q (graph X.D F) X.V x i)
    (a : periodicPts go)
    (ca : Cycle (graph X.D F) X.V q (previous a.val))
    (cb : Cycle (graph X.D F) X.V q (current a.val))
    {send : ↥(previous a.val) ≃ ↥(previous (go a.val))}
    (mark : previous (go a.val) = current a.val ∧ ∃ b, ∃ r : ↥(previous a.val),
      graph X.D F b r = false ∧ graph X.D F b (send r) = true ∧
      FullFamilySchedule.Mark q (graph X.D F) X.V x a.val (go a.val) send b (send r) r)
    (sz : (gone a.val).card = (gone (go a.val)).card)
    (e : ↥(X.V \ gone a.val) ≃ ↥(X.V \ gone (go a.val)))
    (fix : ∀ i : ↥(X.V \ gone a.val), (i : ℕ) ∈ X.V \ gone (go a.val) → (e i : ℕ) = i)
    (pattern : ExchangePattern (graph X.D F) e)
    (iso : ∀ i j : ↥(X.V \ gone a.val), graph X.D F i j = graph X.D F (e i) (e j)) :
    let E := graph X.D F
    (defectVerts X.D E X.V ∩ gone (go a.val)).card + (q + 1) ≤ 2 * (gone (go a.val)).card := by
  intro E
  have hfree : QFree E X.V q := PrivateArcEndpoints.graph_free X F
  let b : periodicPts go := CycleSlotOrbit.base go a
  have hoff := offset_on_mark hq hfree small xp strict ca cb mark sz (sat a) (sat b) e fix pattern iso
  have hmid := (defectVerts_in_middle_block X (by omega) go join sat a).2.2
  have hcard : (defectVerts X.D E X.V ∩ gone (go a.val)).card ≤
      (current a.val \ (previous a.val ∪ current (go a.val))).card := card_le_card hmid
  have hgone : gone (go a.val) = current a.val \ current (go a.val) := by
    simp only [gone, join a.val]
  have hoff_card := hoff.2.1
  rw [hgone] at hcard ⊢
  omega

/-- **One-step balanced-isomorphism saturation theorem (`D = E` without `period_three`):**
if even *one* periodic step `a` has an overlap-fixing `E`-isomorphism and balanced omission
size `2 * (gone (go a)).card = q + 1`, then `BRsub.Sat q E X.V` and `E = X.D` on all of `X.V`. -/
theorem iso_balanced_forces_source_eq {q n} (X : Model q n) (hq : 2 ≤ q) {F : Family}
    (small : SmallerSmallRow q X.V.card)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, previous (go s) = current s)
    (sat : ∀ a : periodicPts go, BRsub.Sat q (graph X.D F) (X.V \ gone a.val))
    {x : ℕ → ℚ} (xp : ∀ i ∈ X.V, 0 ≤ x i)
    (strict : ∀ i ∈ X.V, mass X.V x < WeightedSD.row q (graph X.D F) X.V x i)
    (a : periodicPts go)
    (ca : Cycle (graph X.D F) X.V q (previous a.val))
    (cb : Cycle (graph X.D F) X.V q (current a.val))
    {send : ↥(previous a.val) ≃ ↥(previous (go a.val))}
    (mark : previous (go a.val) = current a.val ∧ ∃ b, ∃ r : ↥(previous a.val),
      graph X.D F b r = false ∧ graph X.D F b (send r) = true ∧
      FullFamilySchedule.Mark q (graph X.D F) X.V x a.val (go a.val) send b (send r) r)
    (sz : (gone a.val).card = (gone (go a.val)).card)
    (e : ↥(X.V \ gone a.val) ≃ ↥(X.V \ gone (go a.val)))
    (fix : ∀ i : ↥(X.V \ gone a.val), (i : ℕ) ∈ X.V \ gone (go a.val) → (e i : ℕ) = i)
    (pattern : ExchangePattern (graph X.D F) e)
    (iso : ∀ i j : ↥(X.V \ gone a.val), graph X.D F i j = graph X.D F (e i) (e j))
    (half : 2 * (gone (go a.val)).card = q + 1) :
    let E := graph X.D F
    BRsub.Sat q E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v := by
  intro E
  rcases FlatOrbitSaturation.frontier X (by omega : 1 ≤ q) go join sat with
    hfull | ⟨u, hu, v, hv, harc, hmiss, _⟩
  · exact hfull
  · exfalso
    have hlow : (defectVerts X.D E X.V ∩ gone (go a.val)).card + (q + 1) ≤ 2 * (gone (go a.val)).card :=
      defect_iso_size_lower X hq small go join sat xp strict a ca cb mark sz e fix pattern iso
    have hne := (defectVerts_nonempty_sides X (by omega : 1 ≤ q) go join sat a hu hv harc hmiss).2
    have hpos : 0 < (defectVerts X.D E X.V ∩ gone (go a.val)).card := card_pos.mpr hne
    omega

/-! ### Section 4: Native `X.D` Lift of Flat Children & Dropped-Arc Weight Cap -/

/-- Every flat saturated child `(U, p, z)` of `E = graph X.D F` lifts identically to the full
native digraph `X.D`, giving exact native omission-payment identities on `X.V \ U` against any
equalized native laws `(w, π, c)` (such as `seedW`, `nativeReverse`, `seedC`). -/
theorem flat_child_native_D_laws {q n} (X : Model q n) (hq : 2 ≤ q) {F : Family}
    {U : Finset ℕ} (hsub : U ⊆ X.V) (sat : BRsub.Sat q (graph X.D F) U)
    {p z w π : ℕ → ℝ} {c : ℝ}
    (hp : RealDual q (graph X.D F) U 1 p)
    (hflat : ∀ i ∈ U, realCol q (graph X.D F) U p i = 1)
    (hzm : realMass U z = 1)
    (hzr : ∀ i ∈ U, realRow q (graph X.D F) U z i = 1)
    (hwm : realMass X.V w = 1) (hwr : ∀ i ∈ X.V, realRow q X.D X.V w i = c)
    (hπm : realMass X.V π = 1) (hπc : ∀ i ∈ X.V, realCol q X.D X.V π i = c) :
    BRsub.Sat q X.D U ∧
    RealDual q X.D U 1 p ∧
    (∀ i ∈ U, realCol q X.D U p i = 1) ∧
    (∀ i ∈ U, realRow q X.D U z i = 1) ∧
    (∑ j ∈ X.V \ U, w j * ((q : ℝ) * realInW X.D U p j - 1)) = c - 1 ∧
    (∑ i ∈ X.V \ U, π i * ((q : ℝ) * realOutW X.D U z i - 1)) = c - 1 := by
  let E := graph X.D F
  have heq {u v : ℕ} (hu : u ∈ U) (hv : v ∈ U) : E u v = X.D u v :=
    child_eq X (by omega : 1 ≤ q) hsub sat hu hv
  have hlift {i j l : ℕ} (path : Walk E U i j l) : Walk X.D U i j l := by
    induction path with
    | refl => exact .refl _
    | step hv e _ ih =>
      obtain ⟨C, used⟩ := active.mp e
      exact .step hv (mem_col.mp used).2.2.2 ih
  have hsatD : BRsub.Sat q X.D U := by
    intro v hv u hu hmissD
    have hmissE : ¬ E u v = true := fun h => hmissD ((heq hu hv).symm.trans h)
    obtain ⟨_, k, hk, path⟩ := mem_ball.mp (sat v hv u hu hmissE)
    exact mem_ball.mpr ⟨hu, k, hk, hlift path⟩
  have hcolD (i) (hi : i ∈ U) : realCol q X.D U p i = 1 := by
    rw [← hflat i hi]
    unfold realCol realInW
    congr 2
    exact sum_congr rfl fun k hk => by rw [← child_eq X (by omega : 1 ≤ q) hsub sat hk hi]
  have hrowD (i) (hi : i ∈ U) : realRow q X.D U z i = 1 := by
    rw [← hzr i hi]
    unfold realRow realOutW
    congr 2
    exact sum_congr rfl fun j hj => by rw [← child_eq X (by omega : 1 ≤ q) hsub sat hi hj]
  have hpD : RealDual q X.D U 1 p := ⟨hp.nonneg, hp.normalized, fun i hi => (hcolD i hi).le⟩
  have hempty : U \ X.V = ∅ := sdiff_eq_empty_iff_subset.mpr hsub
  have hbillW : (∑ j ∈ X.V \ U, w j * ((q : ℝ) * realInW X.D U p j - 1)) = c - 1 := by
    have hex := FlatChildExchange.exchange (q := q) (E := X.D) (S := U) (T := X.V)
      (p := p) (z := w) (c := 1) (d := c) hp.normalized hwm hcolD hwr
    rw [hempty, sum_empty, sub_zero] at hex
    exact hex
  have hbillπ : (∑ i ∈ X.V \ U, π i * ((q : ℝ) * realOutW X.D U z i - 1)) = c - 1 := by
    have hex := FlatChildExchange.exchange (q := q) (E := X.D) (S := X.V) (T := U)
      (p := π) (z := z) (c := c) (d := 1) hπm hzm hπc hrowD
    rw [hempty, sum_empty, zero_sub] at hex
    linarith
  exact ⟨hsatD, hpD, hcolD, hrowD, hbillW, hbillπ⟩

/-- **Dropped-arc weight ceiling at every omitted vertex (`2 ≤ |X.V \ U|`):**
at any flat saturated child `U ⊆ X.V` with `U.card + 1 < X.V.card`, no omitted vertex `u ∈ X.V \ U`
can be both heavy-in and heavy-out in `X.D`. Consequently, every heavy-in omitted vertex caps the
combined `z`-mass of its `E`-heads and dropped `D \ E`-heads in `U` by `1/q` (and dually for
every heavy-out omitted vertex). -/
theorem defect_heavy_in_out_cap {q n} (X : Model q n) (hq : 2 ≤ q) {F : Family}
    (small : SmallerSmallRow q X.V.card)
    {U : Finset ℕ} (hsub : U ⊆ X.V) (hroom : U.card + 1 < X.V.card)
    (sat : BRsub.Sat q (graph X.D F) U)
    {p z : ℕ → ℝ}
    (hp : RealDual q (graph X.D F) U 1 p)
    (hflat : ∀ i ∈ U, realCol q (graph X.D F) U p i = 1)
    (hzm : realMass U z = 1) (hzp : ∀ i ∈ U, 0 < z i)
    (hzr : ∀ i ∈ U, realRow q (graph X.D F) U z i = 1)
    {u : ℕ} (hu : u ∈ X.V \ U) :
    let E := graph X.D F
    ¬ (1 < (q : ℝ) * realInW X.D U p u ∧ 1 < (q : ℝ) * realOutW X.D U z u) ∧
    (1 < (q : ℝ) * realInW X.D U p u →
      (q : ℝ) * realOutW E U z u +
        (q : ℝ) * realMass (U.filter (fun v => X.D u v = true ∧ E u v = false)) z ≤ 1) ∧
    (1 < (q : ℝ) * realOutW X.D U z u →
      (q : ℝ) * realInW E U p u +
        (q : ℝ) * realMass (U.filter (fun v => X.D v u = true ∧ E v u = false)) p ≤ 1) := by
  classical
  intro E
  have hcolD (i) (hi : i ∈ U) : realCol q X.D U p i = 1 := by
    rw [← hflat i hi]
    unfold realCol realInW
    congr 2
    exact sum_congr rfl fun k hk => by rw [← child_eq X (by omega : 1 ≤ q) hsub sat hk hi]
  have hrowD (i) (hi : i ∈ U) : realRow q X.D U z i = 1 := by
    rw [← hzr i hi]
    unfold realRow realOutW
    congr 2
    exact sum_congr rfl fun j hj => by rw [← child_eq X (by omega : 1 ≤ q) hsub sat hi hj]
  have hpD : RealDual q X.D U 1 p := ⟨hp.nonneg, hp.normalized, fun i hi => (hcolD i hi).le⟩
  have hnotBoth : ¬ (1 < (q : ℝ) * realInW X.D U p u ∧ 1 < (q : ℝ) * realOutW X.D U z u) := by
    rintro ⟨hin, hout⟩
    have hfresh : u ∉ U := (mem_sdiff.mp hu).2
    have hinsCard : (insert u U).card < X.V.card := by rwa [card_insert_of_notMem hfresh]
    have hoHeavy : 1 < (q : ℝ) * realMass (outN X.D U u) z := by
      simpa only [realMass, outN, sum_filter, realOutW] using hout
    have hiHeavy : 1 < (q : ℝ) * realMass (inN X.D U u) p := by
      simpa only [realMass, inN, sum_filter, realInW] using hin
    obtain ⟨o, ho, i, hi, k, hk, path⟩ :=
      heavy_return hq small (X.free.mono_set hsub) hfresh hinsCard
        (filter_subset _ _) (filter_subset _ _) hpD hcolD hzm hzp hrowD hoHeavy hiHeavy
    have tail : Walk X.D X.V i u 1 := .step (mem_sdiff.mp hu).1 (mem_inN.mp hi).2 (.refl _)
    have start : Walk X.D X.V u i (k + 1) :=
      .step (hsub (mem_outN.mp ho).1) (mem_outN.mp ho).2 (path.mono hsub)
    exact X.free u (k + 1 + 1) (by omega) (by omega) (start.append tail)
  have houtSplit :
      realOutW X.D U z u =
        realOutW E U z u + realMass (U.filter (fun v => X.D u v = true ∧ E u v = false)) z := by
    let S₁ := outN E U u
    let S₂ := U.filter (fun v => X.D u v = true ∧ E u v = false)
    have hdisj : Disjoint S₁ S₂ := by
      rw [disjoint_left]
      intro v h1 h2
      have he1 : E u v = true := (mem_outN.mp h1).2
      have he2 : E u v = false := (mem_filter.mp h2).2.2
      simp [he1] at he2
    have hunion : S₁ ∪ S₂ = outN X.D U u := by
      ext v
      simp only [S₁, S₂, mem_union, mem_outN, mem_filter]
      constructor
      · rintro (⟨hv, he⟩ | ⟨hv, hd, _⟩)
        · obtain ⟨C, used⟩ := active.mp he
          exact ⟨hv, (mem_col.mp used).2.2.2⟩
        · exact ⟨hv, hd⟩
      · rintro ⟨hv, hd⟩
        cases he : E u v
        · exact Or.inr ⟨hv, hd, rfl⟩
        · exact Or.inl ⟨hv, rfl⟩
    have hm : realMass (outN X.D U u) z = realMass S₁ z + realMass S₂ z := by
      rw [← hunion, realMass, sum_union hdisj]
      rfl
    simpa only [realMass, outN, sum_filter, realOutW, S₁, S₂] using hm
  have hinSplit :
      realInW X.D U p u =
        realInW E U p u + realMass (U.filter (fun v => X.D v u = true ∧ E v u = false)) p := by
    let S₁ := inN E U u
    let S₂ := U.filter (fun v => X.D v u = true ∧ E v u = false)
    have hdisj : Disjoint S₁ S₂ := by
      rw [disjoint_left]
      intro v h1 h2
      have he1 : E v u = true := (mem_inN.mp h1).2
      have he2 : E v u = false := (mem_filter.mp h2).2.2
      simp [he1] at he2
    have hunion : S₁ ∪ S₂ = inN X.D U u := by
      ext v
      simp only [S₁, S₂, mem_union, mem_inN, mem_filter]
      constructor
      · rintro (⟨hv, he⟩ | ⟨hv, hd, _⟩)
        · obtain ⟨C, used⟩ := active.mp he
          exact ⟨hv, (mem_col.mp used).2.2.2⟩
        · exact ⟨hv, hd⟩
      · rintro ⟨hv, hd⟩
        cases he : E v u
        · exact Or.inr ⟨hv, hd, rfl⟩
        · exact Or.inl ⟨hv, rfl⟩
    have hm : realMass (inN X.D U u) p = realMass S₁ p + realMass S₂ p := by
      rw [← hunion, realMass, sum_union hdisj]
      rfl
    simpa only [realMass, inN, sum_filter, realInW, S₁, S₂] using hm
  refine ⟨hnotBoth, ?_, ?_⟩
  · intro hin
    have hle : (q : ℝ) * realOutW X.D U z u ≤ 1 := not_lt.mp fun hout => hnotBoth ⟨hin, hout⟩
    rw [houtSplit, mul_add] at hle
    exact hle
  · intro hout
    have hle : (q : ℝ) * realInW X.D U p u ≤ 1 := not_lt.mp fun hin => hnotBoth ⟨hin, hout⟩
    rw [hinSplit, mul_add] at hle
    exact hle

/-- **Unified periodic-orbit defect theorem for `hEveryChildFlat`:**
whenever `D \ E` contains at least one arc `(u0 → v0)`, every periodic state `a` carrying a
`Mark` step automatically satisfies `2 ≤ (gone a).card`, lifts its flat laws `(p, z)` to `X.D`,
triggers native heavy-sender/heavy-receiver routing inside `U_a = X.V \ gone a`, and enforces
the dropped-arc weight caps at every omitted vertex `u ∈ gone a`. -/
theorem periodic_defect_on_child {q n} (X : Model q n) (hq : 2 ≤ q) {F : Family}
    (small : SmallerSmallRow q X.V.card)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, previous (go s) = current s)
    (sat : ∀ a : periodicPts go, BRsub.Sat q (graph X.D F) (X.V \ gone a.val))
    (a : periodicPts go)
    (ca : Cycle (graph X.D F) X.V q (previous a.val))
    (cb : Cycle (graph X.D F) X.V q (current a.val))
    {x : ℕ → ℚ} {send : ↥(previous a.val) ≃ ↥(previous (go a.val))}
    (mark : previous (go a.val) = current a.val ∧ ∃ b, ∃ r : ↥(previous a.val),
      graph X.D F b r = false ∧ graph X.D F b (send r) = true ∧
      FullFamilySchedule.Mark q (graph X.D F) X.V x a.val (go a.val) send b (send r) r)
    {u0 v0 : ℕ} (hu0 : u0 ∈ X.V) (hv0 : v0 ∈ X.V)
    (harc : X.D u0 v0 = true) (hmiss : graph X.D F u0 v0 = false)
    {p z w π : ℕ → ℝ} {c : ℝ}
    (hc : 1 < c)
    (hwn : ∀ i ∈ X.V, 0 ≤ w i) (hwm : realMass X.V w = 1) (hwr : ∀ i ∈ X.V, realRow q X.D X.V w i = c)
    (hπn : ∀ i ∈ X.V, 0 ≤ π i) (hπm : realMass X.V π = 1) (hπc : ∀ i ∈ X.V, realCol q X.D X.V π i = c)
    (hp : RealDual q (graph X.D F) (X.V \ gone a.val) 1 p)
    (hflat : ∀ i ∈ X.V \ gone a.val, realCol q (graph X.D F) (X.V \ gone a.val) p i = 1)
    (hzm : realMass (X.V \ gone a.val) z = 1) (hzp : ∀ i ∈ X.V \ gone a.val, 0 < z i)
    (hzr : ∀ i ∈ X.V \ gone a.val, realRow q (graph X.D F) (X.V \ gone a.val) z i = 1) :
    let E := graph X.D F
    let U := X.V \ gone a.val
    2 ≤ (gone a.val).card ∧
    (∃ sOut ∈ gone a.val, 1 < (q : ℝ) * realOutW X.D U z sOut) ∧
    (∃ sIn ∈ gone a.val, 1 < (q : ℝ) * realInW X.D U p sIn) ∧
    (∀ u ∈ gone a.val,
      (1 < (q : ℝ) * realInW X.D U p u →
        (q : ℝ) * realOutW E U z u +
          (q : ℝ) * realMass (U.filter (fun v => X.D u v = true ∧ E u v = false)) z ≤ 1) ∧
      (1 < (q : ℝ) * realOutW X.D U z u →
        (q : ℝ) * realInW E U p u +
          (q : ℝ) * realMass (U.filter (fun v => X.D v u = true ∧ E v u = false)) p ≤ 1)) := by
  classical
  intro E U
  have htwo := defect_forces_two_omissions X (by omega : 1 ≤ q) go join sat a ca cb mark hu0 hv0 harc hmiss
  have hgsub : gone a.val ⊆ X.V := sdiff_subset.trans ca.sub
  have hdiffU : X.V \ U = gone a.val := by
    ext i
    simp only [U, mem_sdiff]
    constructor
    · rintro ⟨hi, hnu⟩
      by_contra hng
      exact hnu ⟨hi, hng⟩
    · intro hg
      exact ⟨hgsub hg, fun h => h.2 hg⟩
  have hlaws := flat_child_native_D_laws X hq sdiff_subset (sat a) hp hflat hzm hzr hwm hwr hπm hπc
  have hexOut : ∃ sOut ∈ gone a.val, 1 < (q : ℝ) * realOutW X.D U z sOut := by
    by_contra! hle
    have hnonpos :
        (∑ i ∈ X.V \ U, π i * ((q : ℝ) * realOutW X.D U z i - 1)) ≤ 0 := by
      apply sum_nonpos
      intro i hi
      exact mul_nonpos_of_nonneg_of_nonpos (hπn i (mem_sdiff.mp hi).1)
        (sub_nonpos.mpr (hle i (hdiffU ▸ hi)))
    linarith [hlaws.2.2.2.2.2]
  have hexIn : ∃ sIn ∈ gone a.val, 1 < (q : ℝ) * realInW X.D U p sIn := by
    by_contra! hle
    have hnonpos :
        (∑ j ∈ X.V \ U, w j * ((q : ℝ) * realInW X.D U p j - 1)) ≤ 0 := by
      apply sum_nonpos
      intro j hj
      exact mul_nonpos_of_nonneg_of_nonpos (hwn j (mem_sdiff.mp hj).1)
        (sub_nonpos.mpr (hle j (hdiffU ▸ hj)))
    linarith [hlaws.2.2.2.2.1]
  refine ⟨htwo.1, hexOut, hexIn, ?_⟩
  intro u hu
  have hu' : u ∈ X.V \ U := hdiffU.symm ▸ hu
  have hcap := defect_heavy_in_out_cap X hq small sdiff_subset htwo.2 (sat a) hp hflat hzm hzp hzr hu'
  exact ⟨hcap.2.1, hcap.2.2⟩

/-! ### Section 5: Isomorphic Image Cycle `e(B)`, Exact Index Locking, and Defect Chain Bounds -/

private lemma chain_forward {E : CH.Digraph} {L : Finset ℕ} {f : ℕ → ℕ} (P : Chain E L f)
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.card) : Walk E L (f i) (f j) (j - i) := by
  apply walk_between (m := j) _ hij le_rfl
  intro r hr
  exact ⟨P.mem (by omega), (P.edge r (by omega) (r + 1) (by omega)).mpr rfl⟩

/-- When a `(q + 1)`-cycle `M` is partitioned into two disjoint nonempty chains `L₁` and `L₂`,
the tail of each chain beats the head of the other. -/
theorem cycle_chain_bridge {q : ℕ} {E : CH.Digraph} {V M L₁ L₂ : Finset ℕ} {f₁ f₂ : ℕ → ℕ}
    (cy : Cycle E V q M) (hdisj : Disjoint L₁ L₂) (hunion : L₁ ∪ L₂ = M)
    (hne₁ : L₁.Nonempty) (hne₂ : L₂.Nonempty)
    (P₁ : Chain E L₁ f₁) (P₂ : Chain E L₂ f₂) :
    E (f₁ (L₁.card - 1)) (f₂ 0) = true ∧ E (f₂ (L₂.card - 1)) (f₁ 0) = true := by
  classical
  have hsub₁ : L₁ ⊆ M := hunion ▸ subset_union_left
  have hsub₂ : L₂ ⊆ M := hunion ▸ subset_union_right
  have hc₁ : 0 < L₁.card := card_pos.mpr hne₁
  have hc₂ : 0 < L₂.card := card_pos.mpr hne₂
  have bridge (A B : Finset ℕ) (fA fB : ℕ → ℕ) (hd : Disjoint A B) (hu : A ∪ B = M)
      (hA : 0 < A.card) (hB : 0 < B.card) (PA : Chain E A fA) (PB : Chain E B fB) :
      E (fA (A.card - 1)) (fB 0) = true := by
    have hsA : A ⊆ M := hu ▸ subset_union_left
    have hsB : B ⊆ M := hu ▸ subset_union_right
    have hlastA : fA (A.card - 1) ∈ M := hsA (PA.mem (by omega))
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (outN E M (fA (A.card - 1))).card by
      rw [cy.heads _ hlastA]; decide)
    obtain ⟨hwM, hedge⟩ := mem_outN.mp hw
    have hwB : w ∈ B := by
      rcases mem_union.mp (hu.symm ▸ hwM) with hwA | hwB
      · obtain ⟨j, hj, rfl⟩ := PA.index hwA
        have hstep := (PA.edge (A.card - 1) (by omega) j hj).mp hedge
        omega
      · exact hwB
    obtain ⟨j, hj, rfl⟩ := PB.index hwB
    have hj0 : j = 0 := by
      by_contra hne0
      have hprev : E (fB (j - 1)) (fB j) = true :=
        (PB.edge (j - 1) (by omega) j hj).mpr (by omega)
      have heq := card_le_one.mp (cy.incoming (fB j) (hsB (PB.mem hj))).le
        _ (mem_inN.mpr ⟨hlastA, hedge⟩) _ (mem_inN.mpr ⟨hsB (PB.mem (by omega)), hprev⟩)
      exact disjoint_left.mp hd (PA.mem (by omega)) (heq ▸ PB.mem (by omega))
    simpa [hj0] using hedge
  exact ⟨bridge L₁ L₂ f₁ f₂ hdisj hunion hc₁ hc₂ P₁ P₂,
    bridge L₂ L₁ f₂ f₁ hdisj.symm (by rw [union_comm]; exact hunion) hc₂ hc₁ P₂ P₁⟩

/-- **Isomorphic image cycle `e(B)` and exact index locking on `(A \ B) ∩ (C \ B)`:**
when an overlap-fixing `E`-isomorphism `e : V \ (A \ B) ≃ V \ (B \ C)` maps the chain `f` of
`B \ C` to the chain `g` of `A \ B`, (1) `e(B) = (B ∩ C) ∪ (A \ B)` is itself a `(q + 1)`-cycle
of `E`, and (2) every vertex shared by `A \ B` and `C \ B` has the exact same index along `g`
and along the complementary chain `c` of `C \ B`. -/
theorem iso_image_cycle_and_index_lock {q : ℕ} {E : CH.Digraph} {V A B C : Finset ℕ}
    {f g p c : ℕ → ℕ} (hq : 2 ≤ q) (free : QFree E V q)
    (ca : Cycle E V q A) (cb : Cycle E V q B) (cc : Cycle E V q C)
    (hBC_ne : (B ∩ C).Nonempty) (hBC_comp_ne : (B \ C).Nonempty)
    (heq_sz : (A \ B).card = (B \ C).card)
    (e : ↥(V \ (A \ B)) ≃ ↥(V \ (B \ C)))
    (fix : ∀ i : ↥(V \ (A \ B)), (i : ℕ) ∈ V \ (B \ C) → (e i : ℕ) = i)
    (iso : ∀ i j : ↥(V \ (A \ B)), E i j = E (e i) (e j))
    (Pf : Chain E (B \ C) f) (Qg : Chain E (A \ B) g)
    (hmap : ∀ i, i < (B \ C).card → ∃ hs : f i ∈ V \ (A \ B), g i = (e ⟨f i, hs⟩ : ℕ))
    (Pp : Chain E (B ∩ C) p) (Pc : Chain E (C \ B) c) :
    let m := (B \ C).card
    let k := (B ∩ C).card
    (E (p (k - 1)) (f 0) = true ∧ E (f (m - 1)) (p 0) = true) ∧
    (E (p (k - 1)) (g 0) = true ∧ E (g (m - 1)) (p 0) = true) ∧
    (E (p (k - 1)) (c 0) = true ∧ E (c (m - 1)) (p 0) = true) ∧
    Cycle E V q ((B ∩ C) ∪ (A \ B)) ∧
    (∀ j < m, ∀ r < (C \ B).card, g j = c r → j = r) := by
  classical
  intro m k
  have hm_pos : 0 < m := card_pos.mpr hBC_comp_ne
  have hk_pos : 0 < k := card_pos.mpr hBC_ne
  have hkm : k + m = q + 1 := by
    have h := card_sdiff_add_card_inter B C
    rw [cb.size] at h
    dsimp only [m, k]
    omega
  have hCB_card : (C \ B).card = m := by
    have h := card_sdiff_add_card_inter C B
    rw [inter_comm C B, cc.size] at h
    dsimp only [m, k] at hkm ⊢
    omega
  have hCB_ne : (C \ B).Nonempty := card_pos.mp (by omega)
  have hdisjB : Disjoint (B ∩ C) (B \ C) := by
    rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hunionB : (B ∩ C) ∪ (B \ C) = B := by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hdisjC : Disjoint (B ∩ C) (C \ B) := by
    rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  have hunionC : (B ∩ C) ∪ (C \ B) = C := by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hbridgeB := cycle_chain_bridge cb hdisjB hunionB hBC_ne hBC_comp_ne Pp Pf
  have hbridgeC := cycle_chain_bridge cc hdisjC hunionC hBC_ne hCB_ne Pp Pc
  have hp_both (i : ℕ) (hi : i < k) : p i ∈ V \ (A \ B) ∧ p i ∈ V \ (B \ C) := by
    have hpBC : p i ∈ B ∩ C := Pp.mem hi
    have hpB : p i ∈ B := (mem_inter.mp hpBC).1
    have hpC : p i ∈ C := (mem_inter.mp hpBC).2
    exact ⟨mem_sdiff.mpr ⟨cb.sub hpB, fun h => (mem_sdiff.mp h).2 hpB⟩,
      mem_sdiff.mpr ⟨cb.sub hpB, fun h => (mem_sdiff.mp h).2 hpC⟩⟩
  have hbridgeG : E (p (k - 1)) (g 0) = true ∧ E (g (m - 1)) (p 0) = true := by
    obtain ⟨hpkS, hpkT⟩ := hp_both (k - 1) (by omega)
    obtain ⟨hp0S, hp0T⟩ := hp_both 0 (by omega)
    obtain ⟨hf0S, hg0⟩ := hmap 0 hm_pos
    obtain ⟨hfmS, hgm⟩ := hmap (m - 1) (by omega)
    have h1 := iso ⟨p (k - 1), hpkS⟩ ⟨f 0, hf0S⟩
    rw [fix ⟨p (k - 1), hpkS⟩ hpkT, ← hg0] at h1
    have h2 := iso ⟨f (m - 1), hfmS⟩ ⟨p 0, hp0S⟩
    rw [fix ⟨p 0, hp0S⟩ hp0T, ← hgm] at h2
    exact ⟨h1.symm.trans hbridgeB.1, h2.symm.trans hbridgeB.2⟩
  have hdisjG : Disjoint (B ∩ C) (A \ B) := by
    rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  have hGsub : (B ∩ C) ∪ (A \ B) ⊆ V :=
    union_subset (inter_subset_left.trans cb.sub) (sdiff_subset.trans ca.sub)
  have hGcard : ((B ∩ C) ∪ (A \ B)).card = q + 1 := by
    rw [card_union_of_disjoint hdisjG, heq_sz]
    exact hkm
  have hGcyc : Cycle E V q ((B ∩ C) ∪ (A \ B)) := by
    have hdeg : ∀ u ∈ (B ∩ C) ∪ (A \ B), 1 ≤ (outN E ((B ∩ C) ∪ (A \ B)) u).card := by
      intro u hu
      rcases mem_union.mp hu with huBC | huAB
      · obtain ⟨i, hi, rfl⟩ := Pp.index huBC
        by_cases hlast : i + 1 < k
        · exact card_pos.mpr ⟨p (i + 1), mem_outN.mpr
            ⟨mem_union_left _ (Pp.mem hlast), (Pp.edge i hi (i + 1) hlast).mpr rfl⟩⟩
        · have hi_eq : i = k - 1 := by omega
          subst hi_eq
          exact card_pos.mpr ⟨g 0, mem_outN.mpr
            ⟨mem_union_right _ (Qg.mem (by rw [heq_sz]; exact hm_pos)), hbridgeG.1⟩⟩
      · obtain ⟨i, hi, rfl⟩ := Qg.index huAB
        have him : i < m := by dsimp only [m]; omega
        by_cases hlast : i + 1 < m
        · exact card_pos.mpr ⟨g (i + 1), mem_outN.mpr
            ⟨mem_union_right _ (Qg.mem (by rw [heq_sz]; exact hlast)),
             (Qg.edge i hi (i + 1) (by rw [heq_sz]; exact hlast)).mpr rfl⟩⟩
        · have hi_eq : i = m - 1 := by omega
          subst hi_eq
          exact card_pos.mpr ⟨p 0, mem_outN.mpr
            ⟨mem_union_left _ (Pp.mem hk_pos), hbridgeG.2⟩⟩
    have hreg := dt_reg (by omega : 1 ≤ q) (ball_q_one q (by omega : 1 ≤ q))
      (free.mono_set hGsub) hdeg (by omega)
    exact ⟨hGsub, hGcard, hreg.1, hreg.2⟩
  have hlock : ∀ j < m, ∀ r < (C \ B).card, g j = c r → j = r := by
    intro j hj r hr hgc
    have hp_sub : B ∩ C ⊆ V := inter_subset_left.trans cb.sub
    have hg_sub : A \ B ⊆ V := sdiff_subset.trans ca.sub
    have hc_sub : C \ B ⊆ V := sdiff_subset.trans cc.sub
    have hwalkP : Walk E V (p 0) (p (k - 1)) (k - 1) := by
      simpa using (chain_forward Pp (Nat.zero_le (k - 1)) (by omega)).mono hp_sub
    have hr_le_j : r ≤ j := by
      by_contra hlt
      have hwalkG : Walk E V (g 0) (g j) j := by
        simpa using (chain_forward Qg (Nat.zero_le j) (by rw [heq_sz]; exact hj)).mono hg_sub
      have hwalkC : Walk E V (c r) (c ((C \ B).card - 1)) ((C \ B).card - 1 - r) :=
        (chain_forward Pc (by omega) (by omega)).mono hc_sub
      have hstep1 : Walk E V (p (k - 1)) (c r) (j + 1) :=
        Walk.step (hg_sub (Qg.mem (by rw [heq_sz]; exact hm_pos))) hbridgeG.1 (hgc ▸ hwalkG)
      have hstep2 : Walk E V (c r) (p 0) ((C \ B).card - 1 - r + 1) :=
        hwalkC.snoc (hp_sub (Pp.mem hk_pos)) hbridgeC.2
      have hcyc := (hwalkP.append hstep1).append hstep2
      exact free (p 0) _ (by omega) (by omega) hcyc
    have hj_le_r : j ≤ r := by
      by_contra hlt
      have hwalkC : Walk E V (c 0) (c r) r := by
        simpa using (chain_forward Pc (Nat.zero_le r) hr).mono hc_sub
      have hwalkG : Walk E V (g j) (g ((A \ B).card - 1)) ((A \ B).card - 1 - j) :=
        (chain_forward Qg (by omega) (by rw [heq_sz]; omega)).mono hg_sub
      have hstep1 : Walk E V (p (k - 1)) (g j) (r + 1) :=
        Walk.step (hc_sub (Pc.mem (by omega))) hbridgeC.1 (hgc.symm ▸ hwalkC)
      have hstep2 : Walk E V (g j) (p 0) ((A \ B).card - 1 - j + 1) :=
        hwalkG.snoc (hp_sub (Pp.mem hk_pos)) (by simpa [heq_sz] using hbridgeG.2)
      have hcyc := (hwalkP.append hstep1).append hstep2
      exact free (p 0) _ (by omega) (by omega) hcyc
    omega
  have hbridgeC' : E (p (k - 1)) (c 0) = true ∧ E (c (m - 1)) (p 0) = true := by
    simpa only [k, hCB_card] using hbridgeC
  exact ⟨hbridgeB, hbridgeG, hbridgeC', hGcyc, hlock⟩

/-- **Defect chain-index bounds on isomorphic periodic steps:**
at any periodic state `a` with an overlap-fixing `E`-isomorphism `e : U_a ≃ U_{go a}`,
every dropped native arc `(u → v) ∈ X.D \ E` locks one endpoint onto the identical index of
`A \ B` and `C \ B`, embeds `A ∩ B` as a contiguous sub-interval `{f t, ..., f (t + k - 1)}`
inside `B \ C`, produces the `(q + 1)`-cycle `e(B) = (B ∩ C) ∪ (A \ B)`, and enforces exact
`X.D`-girth index bounds both across `B ∩ C` and across `A ∩ B`. -/
theorem defect_iso_chain_bounds {q n} (X : Model q n) (hq : 2 ≤ q) {F : Family}
    (small : SmallerSmallRow q X.V.card)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, previous (go s) = current s)
    (sat : ∀ a : periodicPts go, BRsub.Sat q (graph X.D F) (X.V \ gone a.val))
    {x : ℕ → ℚ} (xp : ∀ i ∈ X.V, 0 ≤ x i)
    (strict : ∀ i ∈ X.V, mass X.V x < WeightedSD.row q (graph X.D F) X.V x i)
    (a : periodicPts go)
    (ca : Cycle (graph X.D F) X.V q (previous a.val))
    (cb : Cycle (graph X.D F) X.V q (current a.val))
    (cc : Cycle (graph X.D F) X.V q (current (go a.val)))
    {send : ↥(previous a.val) ≃ ↥(previous (go a.val))}
    (mark : previous (go a.val) = current a.val ∧ ∃ b, ∃ r : ↥(previous a.val),
      graph X.D F b r = false ∧ graph X.D F b (send r) = true ∧
      FullFamilySchedule.Mark q (graph X.D F) X.V x a.val (go a.val) send b (send r) r)
    (sz : (gone a.val).card = (gone (go a.val)).card)
    (e : ↥(X.V \ gone a.val) ≃ ↥(X.V \ gone (go a.val)))
    (fix : ∀ i : ↥(X.V \ gone a.val), (i : ℕ) ∈ X.V \ gone (go a.val) → (e i : ℕ) = i)
    (pattern : ExchangePattern (graph X.D F) e)
    (iso : ∀ i j : ↥(X.V \ gone a.val), graph X.D F i j = graph X.D F (e i) (e j))
    {u v : ℕ} (hu : u ∈ X.V) (hv : v ∈ X.V)
    (harc : X.D u v = true) (hmiss : graph X.D F u v = false) :
    let E := graph X.D F
    let A := previous a.val
    let B := current a.val
    let C := current (go a.val)
    let m := (B \ C).card
    let k := (B ∩ C).card
    ∃ f g p c : ℕ → ℕ, ∃ t : ℕ,
      Chain E (B \ C) f ∧ Chain E (A \ B) g ∧ Chain E (B ∩ C) p ∧ Chain E (C \ B) c ∧
      t + k ≤ m ∧ (∀ r < k, f (t + r) ∈ A ∩ B) ∧ (A ∩ B).card = k ∧ k + m = q + 1 ∧
      Cycle E X.V q ((B ∩ C) ∪ (A \ B)) ∧
      (∀ j < m, ∀ r < m, g j = c r → j = r) ∧
      ((∃ i < m, ∃ j < m, f i = u ∧ g j = v ∧ c j = v ∧
          j ≤ i + 1 ∧ (t + k ≤ i → j + k + t ≤ i + 1)) ∨
       (∃ i < m, ∃ j < m, f i = v ∧ g j = u ∧ c j = u ∧
          i ≤ j + 1 ∧ (i < t → m + i ≤ j + t + 1))) := by
  classical
  intro E A B C m k
  have hfree : QFree E X.V q := PrivateArcEndpoints.graph_free X F
  let b_pt : periodicPts go := CycleSlotOrbit.base go a
  have hgone_b : gone (go a.val) = B \ C := by simp only [gone, join a.val, B, C]
  have heq_sz : (A \ B).card = m := by
    have h := sz
    rw [hgone_b] at h
    exact h
  have hT_eq : X.V \ gone (go a.val) = X.V \ (B \ C) := by rw [hgone_b]
  have hoff := offset_on_mark hq hfree small xp strict ca cb mark sz (sat a) (sat b_pt) e fix pattern iso
  obtain ⟨hdisj_AB_BC_raw, _, ⟨hAB_fn, hP_AB_raw⟩, ⟨p, Pp_raw⟩⟩ := hoff
  have hdisj_AB_BC : Disjoint (A ∩ B) (B ∩ C) := hdisj_AB_BC_raw
  have hP_AB : Chain E (A ∩ B) hAB_fn := hP_AB_raw
  have Pp : Chain E (B ∩ C) p := Pp_raw
  rcases FlatExchangeChain.on_mark hq hfree small xp strict ca.sub cb mark sz (sat a) (sat b_pt) e fix pattern with
    ⟨⟨i, j, yes, no⟩, _⟩ | ⟨_, _, f, g, order, hmap_raw⟩
  · exfalso
    have bad : E i j = E (e i) (e j) := iso i j
    rw [yes, no] at bad
    exact Bool.noConfusion bad
  have hST_left : (X.V \ gone a.val) \ (X.V \ gone (go a.val)) = B \ C := by
    ext z
    have hzB := @cb.sub z
    simp only [gone, join a.val, B, C, mem_sdiff]
    tauto
  have hST_right : (X.V \ gone (go a.val)) \ (X.V \ gone a.val) = A \ B := by
    ext z
    have hzA := @ca.sub z
    simp only [gone, join a.val, A, B, mem_sdiff]
    tauto
  have Pf : Chain E (B \ C) f := hST_left ▸ order.leftPath
  have Qg : Chain E (A \ B) g := hST_right ▸ order.rightPath
  have hBC_ne : (B ∩ C).Nonempty := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hy, _⟩ := mark
    exact ⟨_, mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hy).2).1, (mem_inter.mp hy).1⟩⟩
  have hk_pos : 0 < k := card_pos.mpr hBC_ne
  have hkm : k + m = q + 1 := by
    have h := card_sdiff_add_card_inter B C
    rw [cb.size] at h
    dsimp only [m, k]
    omega
  have hm_pos : 0 < m := by
    have htwo := (defect_forces_two_omissions X (by omega : 1 ≤ q) go join sat a ca cb mark hu hv harc hmiss).1
    have h1 : (A \ B).card = (gone a.val).card := rfl
    omega
  have hBC_comp_ne : (B \ C).Nonempty := card_pos.mp hm_pos
  have hCB_card : (C \ B).card = m := by
    have h := card_sdiff_add_card_inter C B
    rw [inter_comm C B, cc.size] at h
    dsimp only [m, k] at hkm ⊢
    omega
  have hCB_ne : (C \ B).Nonempty := card_pos.mp (by omega)
  have hCB_eq_compl : C \ (B ∩ C) = C \ B := by ext z; simp only [mem_sdiff, mem_inter]; tauto
  have hconn_CB : FlatExchangeIntervals.Connected E (C \ B) :=
    hCB_eq_compl ▸ FlatExchangeOverlap.complement_connected hfree cc inter_subset_right hBC_ne Pp
  obtain ⟨c, Pc_raw⟩ := chain_of_connected hfree cc sdiff_subset (by omega : (C \ B).card ≤ q) hCB_ne hconn_CB
  have Pc : Chain E (C \ B) c := Pc_raw
  have hAB_card : (A ∩ B).card = k := by
    have h := card_sdiff_add_card_inter A B
    rw [ca.size] at h
    dsimp only [m, k] at heq_sz hkm ⊢
    omega
  have hAB_sub : A ∩ B ⊆ B \ C := fun z hz =>
    mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hC =>
      disjoint_left.mp hdisj_AB_BC hz (mem_inter.mpr ⟨(mem_inter.mp hz).2, hC⟩)⟩
  obtain ⟨t, ht_lt, ht_eq⟩ := Pf.index (hAB_sub (hP_AB.mem (show 0 < (A ∩ B).card by omega)))
  have hAB_shift : ∀ r < k, t + r < m ∧ f (t + r) = hAB_fn r := by
    intro r
    induction r with
    | zero =>
      intro _
      simpa using ⟨ht_lt, ht_eq⟩
    | succ r ih =>
      intro hr
      obtain ⟨htr_lt, htr_eq⟩ := ih (by omega)
      have hmem_succ : hAB_fn (r + 1) ∈ B \ C := hAB_sub (hP_AB.mem (by omega))
      obtain ⟨s, hs_lt, hs_eq⟩ := Pf.index hmem_succ
      have hedge : E (f (t + r)) (f s) = true := by
        rw [htr_eq, hs_eq]
        exact (hP_AB.edge r (by omega) (r + 1) (by omega)).mpr rfl
      have hs_val : s = t + r + 1 := (Pf.edge (t + r) htr_lt s hs_lt).mp hedge
      subst hs_val
      exact ⟨hs_lt, hs_eq⟩
  have htk_le : t + k ≤ m := by
    have := (hAB_shift (k - 1) (by omega)).1
    omega
  let e' : ↥(X.V \ (A \ B)) ≃ ↥(X.V \ (B \ C)) :=
    { toFun := fun z => ⟨(e z : ℕ), hT_eq ▸ (e z).property⟩
      invFun := fun z => e.symm ⟨(z : ℕ), hT_eq.symm ▸ z.property⟩
      left_inv := fun z => by
        apply Subtype.ext
        change (e.symm ⟨(e z : ℕ), _⟩ : ℕ) = (z : ℕ)
        have h : (⟨(e z : ℕ), (e z).property⟩ : ↥(X.V \ gone (go a.val))) = e z := Subtype.ext rfl
        rw [h]
        exact congrArg Subtype.val (e.symm_apply_apply z)
      right_inv := fun z => by
        apply Subtype.ext
        change (e (e.symm ⟨(z : ℕ), hT_eq.symm ▸ z.property⟩) : ℕ) = (z : ℕ)
        exact congrArg Subtype.val (e.apply_symm_apply ⟨(z : ℕ), hT_eq.symm ▸ z.property⟩) }
  have hfix' : ∀ z : ↥(X.V \ (A \ B)), (z : ℕ) ∈ X.V \ (B \ C) → (e' z : ℕ) = z := by
    intro z hz
    exact fix z (hT_eq.symm ▸ hz)
  have hiso' : ∀ z₁ z₂ : ↥(X.V \ (A \ B)), E z₁ z₂ = E (e' z₁) (e' z₂) := by
    intro z₁ z₂
    exact iso z₁ z₂
  have hmap' : ∀ i, i < m → ∃ hs : f i ∈ X.V \ (A \ B), g i = (e' ⟨f i, hs⟩ : ℕ) := by
    intro i hi
    obtain ⟨hs, hg⟩ := hmap_raw i (by rwa [hST_left])
    exact ⟨hs, hg⟩
  obtain ⟨hbridgeB, _, hbridgeC, hGcyc, hlock⟩ :=
    iso_image_cycle_and_index_lock hq hfree ca cb cc hBC_ne hBC_comp_ne heq_sz e' hfix' hiso' Pf Qg hmap' Pp Pc
  have hdisjA : Disjoint (A ∩ B) (A \ B) := by
    rw [disjoint_left]; intro z h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hunionA : (A ∩ B) ∪ (A \ B) = A := by
    ext z; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hAB_ne : (A ∩ B).Nonempty := card_pos.mp (by omega)
  have hA_comp_ne : (A \ B).Nonempty := card_pos.mp (by omega)
  have hbridgeA := cycle_chain_bridge ca hdisjA hunionA hAB_ne hA_comp_ne hP_AB Qg
  have hbridgeA_f : E (f (t + k - 1)) (g 0) = true ∧ E (g (m - 1)) (f t) = true := by
    have h1 := (hAB_shift (k - 1) (by omega)).2
    have h2 : f t = hAB_fn 0 := by simpa using (hAB_shift 0 hk_pos).2
    have hidx : t + (k - 1) = t + k - 1 := by omega
    rw [hidx] at h1
    refine ⟨?_, ?_⟩
    · rw [h1]
      have hb1 : E (hAB_fn ((A ∩ B).card - 1)) (g 0) = true := hbridgeA.1
      rwa [hAB_card] at hb1
    · rw [h2]
      have hb2 : E (g ((A \ B).card - 1)) (hAB_fn 0) = true := hbridgeA.2
      rwa [heq_sz] at hb2
  have hliftE {a₁ b₁ l : ℕ} (w : Walk E X.V a₁ b₁ l) : Walk X.D X.V a₁ b₁ l := by
    induction w with
    | refl => exact .refl _
    | step hv' edge _ ih =>
      obtain ⟨M, used⟩ := active.mp edge
      exact .step hv' (mem_col.mp used).2.2.2 ih
  have hp_sub : B ∩ C ⊆ X.V := inter_subset_left.trans cb.sub
  have hf_sub : B \ C ⊆ X.V := sdiff_subset.trans cb.sub
  have hg_sub : A \ B ⊆ X.V := sdiff_subset.trans ca.sub
  have hc_sub : C \ B ⊆ X.V := sdiff_subset.trans cc.sub
  have hwalkP_D : Walk X.D X.V (p 0) (p (k - 1)) (k - 1) :=
    hliftE (by simpa using (chain_forward Pp (Nat.zero_le (k - 1)) (by dsimp only [k]; omega)).mono hp_sub)
  have hpc_a := phase_cut X (by omega : 1 ≤ q) go join sat a hu hv harc hmiss
  have hpc_b := phase_cut X (by omega : 1 ≤ q) go join sat b_pt hu hv harc hmiss
  have hb_eq : b_pt.val = go a.val := rfl
  rw [hb_eq, join a.val] at hpc_b
  refine ⟨f, g, p, c, t, Pf, Qg, Pp, Pc, htk_le,
    fun r hr => (hAB_shift r hr).2 ▸ hP_AB.mem (by omega), hAB_card, hkm, hGcyc,
    fun j hj r hr => hlock j hj r (hCB_card.symm ▸ hr), ?_⟩
  by_cases huB : u ∈ B
  · left
    have hunA : u ∉ A := hpc_a.2.2.1.mp huB
    have hunC : u ∉ C := fun hC => (hpc_b.2.2.1.mp hC) huB
    have huBC : u ∈ B \ C := mem_sdiff.mpr ⟨huB, hunC⟩
    have hvA : v ∈ A := by_contra fun hnvA => hunA (hpc_a.1.mpr hnvA)
    have hvnB : v ∉ B := fun hvB => (hpc_a.2.2.2.mp hvB) hvA
    have hvC : v ∈ C := hpc_b.2.2.2.mpr hvnB
    have hvAB : v ∈ A \ B := mem_sdiff.mpr ⟨hvA, hvnB⟩
    have hvCB : v ∈ C \ B := mem_sdiff.mpr ⟨hvC, hvnB⟩
    obtain ⟨i, hi, hfi⟩ := Pf.index huBC
    obtain ⟨j, hj', hgj⟩ := Qg.index hvAB
    have hj : j < m := heq_sz ▸ hj'
    obtain ⟨r, hr', hcr⟩ := Pc.index hvCB
    have hr_eq : j = r := hlock j hj r hr' (hgj.trans hcr.symm)
    have hcj : c j = v := hr_eq ▸ hcr
    have hj_le : j ≤ i + 1 := by
      by_contra hlt
      have hwF : Walk X.D X.V (f 0) (f i) i :=
        hliftE (by simpa using (chain_forward Pf (Nat.zero_le i) hi).mono hf_sub)
      have hwC : Walk X.D X.V (c j) (c (m - 1)) (m - 1 - j) :=
        hliftE ((chain_forward Pc (by omega) (by omega)).mono hc_sub)
      have h1 : Walk X.D X.V (p (k - 1)) u (i + 1) :=
        Walk.step (hf_sub (Pf.mem hm_pos))
          (by obtain ⟨M, used⟩ := active.mp hbridgeB.1; exact (mem_col.mp used).2.2.2)
          (hfi ▸ hwF)
      have h2 : Walk X.D X.V u (p 0) (m - 1 - j + 1 + 1) :=
        Walk.step hv harc
          ((hcj ▸ hwC).snoc (hp_sub (Pp.mem hk_pos))
            (by obtain ⟨M, used⟩ := active.mp hbridgeC.2; exact (mem_col.mp used).2.2.2))
      have hcyc := (hwalkP_D.append h1).append h2
      exact X.free (p 0) _ (by omega) (by omega) hcyc
    have hA_bound : t + k ≤ i → j + k + t ≤ i + 1 := by
      intro hti
      by_contra hlt
      have hwG : Walk X.D X.V (g j) (g (m - 1)) (m - 1 - j) :=
        hliftE ((chain_forward Qg (by omega) (by omega)).mono hg_sub)
      have hwF : Walk X.D X.V (f t) (f i) (i - t) :=
        hliftE ((chain_forward Pf (by omega) hi).mono hf_sub)
      have h1 : Walk X.D X.V v (f t) (m - 1 - j + 1) :=
        (hgj ▸ hwG).snoc (hf_sub (Pf.mem (by omega)))
          (by obtain ⟨M, used⟩ := active.mp hbridgeA_f.2; exact (mem_col.mp used).2.2.2)
      have hcyc := Walk.step hv harc (h1.append (hfi ▸ hwF))
      exact X.free u _ (by omega) (by omega) hcyc
    exact ⟨i, hi, j, hj, hfi, hgj, hcj, hj_le, hA_bound⟩
  · right
    have huA : u ∈ A := by_contra fun hnuA => huB (hpc_a.2.2.1.mpr hnuA)
    have huC : u ∈ C := hpc_b.2.2.1.mpr huB
    have huAB : u ∈ A \ B := mem_sdiff.mpr ⟨huA, huB⟩
    have huCB : u ∈ C \ B := mem_sdiff.mpr ⟨huC, huB⟩
    have hvnA : v ∉ A := hpc_a.1.mp huA
    have hvB : v ∈ B := hpc_a.2.2.2.mpr hvnA
    have hvnC : v ∉ C := fun hC => (hpc_b.2.2.2.mp hC) hvB
    have hvBC : v ∈ B \ C := mem_sdiff.mpr ⟨hvB, hvnC⟩
    obtain ⟨i, hi, hfi⟩ := Pf.index hvBC
    obtain ⟨j, hj', hgj⟩ := Qg.index huAB
    have hj : j < m := heq_sz ▸ hj'
    obtain ⟨r, hr', hcr⟩ := Pc.index huCB
    have hr_eq : j = r := hlock j hj r hr' (hgj.trans hcr.symm)
    have hcj : c j = u := hr_eq ▸ hcr
    have hi_le : i ≤ j + 1 := by
      by_contra hlt
      have hwC : Walk X.D X.V (c 0) (c j) j :=
        hliftE (by simpa using (chain_forward Pc (Nat.zero_le j) (by omega)).mono hc_sub)
      have hwF : Walk X.D X.V (f i) (f (m - 1)) (m - 1 - i) :=
        hliftE ((chain_forward Pf (by omega) (by omega)).mono hf_sub)
      have h1 : Walk X.D X.V (p (k - 1)) u (j + 1) :=
        Walk.step (hc_sub (Pc.mem (by omega)))
          (by obtain ⟨M, used⟩ := active.mp hbridgeC.1; exact (mem_col.mp used).2.2.2)
          (hcj ▸ hwC)
      have h2 : Walk X.D X.V u (p 0) (m - 1 - i + 1 + 1) :=
        Walk.step hv harc
          ((hfi ▸ hwF).snoc (hp_sub (Pp.mem hk_pos))
            (by obtain ⟨M, used⟩ := active.mp hbridgeB.2; exact (mem_col.mp used).2.2.2))
      have hcyc := (hwalkP_D.append h1).append h2
      exact X.free (p 0) _ (by omega) (by omega) hcyc
    have hA_bound : i < t → m + i ≤ j + t + 1 := by
      intro hit
      by_contra hlt
      have hwF : Walk X.D X.V (f i) (f (t + k - 1)) (t + k - 1 - i) :=
        hliftE ((chain_forward Pf (by omega) (by omega)).mono hf_sub)
      have hwG : Walk X.D X.V (g 0) (g j) j :=
        hliftE (by simpa using (chain_forward Qg (Nat.zero_le j) (by rw [heq_sz]; exact hj)).mono hg_sub)
      have h1 : Walk X.D X.V v (g 0) (t + k - 1 - i + 1) :=
        (hfi ▸ hwF).snoc (hg_sub (Qg.mem (by rw [heq_sz]; exact hm_pos)))
          (by obtain ⟨M, used⟩ := active.mp hbridgeA_f.1; exact (mem_col.mp used).2.2.2)
      have hcyc := Walk.step hv harc (h1.append (hgj ▸ hwG))
      exact X.free u _ (by omega) (by omega) hcyc
    exact ⟨i, hi, j, hj, hfi, hgj, hcj, hi_le, hA_bound⟩

/-! ### Section 6: Standard Axiom Verification -/

/-- info: 'LeanCH.BR.FlatDefectCollapse.defectVerts_in_middle_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defectVerts_in_middle_block

/-- info: 'LeanCH.BR.FlatDefectCollapse.defect_mark_omission_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_mark_omission_bound

/-- info: 'LeanCH.BR.FlatDefectCollapse.defect_forces_two_omissions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_forces_two_omissions

/-- info: 'LeanCH.BR.FlatDefectCollapse.singleton_omission_forces_source_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singleton_omission_forces_source_eq

/-- info: 'LeanCH.BR.FlatDefectCollapse.singleton_defect_period_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singleton_defect_period_two

/-- info: 'LeanCH.BR.FlatDefectCollapse.defect_iso_size_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_iso_size_lower

/-- info: 'LeanCH.BR.FlatDefectCollapse.iso_balanced_forces_source_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iso_balanced_forces_source_eq

/-- info: 'LeanCH.BR.FlatDefectCollapse.flat_child_native_D_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flat_child_native_D_laws

/-- info: 'LeanCH.BR.FlatDefectCollapse.defect_heavy_in_out_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_heavy_in_out_cap

/-- info: 'LeanCH.BR.FlatDefectCollapse.periodic_defect_on_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms periodic_defect_on_child

/-- info: 'LeanCH.BR.FlatDefectCollapse.cycle_chain_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cycle_chain_bridge

/-- info: 'LeanCH.BR.FlatDefectCollapse.iso_image_cycle_and_index_lock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iso_image_cycle_and_index_lock

/-- info: 'LeanCH.BR.FlatDefectCollapse.defect_iso_chain_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_iso_chain_bounds

end LeanCH.BR.FlatDefectCollapse
