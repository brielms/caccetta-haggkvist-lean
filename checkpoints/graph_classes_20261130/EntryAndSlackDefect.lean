import checkpoints.graph_classes_20261130.FlatDefectCollapse
import checkpoints.shen_extension.SlackPairOrbit
import checkpoints.shen_extension.RawTransferBill

/-!
# Transient Entry-Gate Defect Transfer and Quantitative Slack-Branch Bounds

Extends `FlatDefectCollapse` across both halves of Factor 2 (`hRawFrontier`) in `Capstone.lean`
(zero `sorry`, zero `native_decide`, standard axioms only):

1. **Unconditional tight-state omission size (`tight_size_of_ge_two`, `entry_gate_defect_and_size`):**
   - Generalizes `FlatTransientReturn.tight_size` from `2 * m = q + 1` to **all** `2 ≤ m ≤ q`:
     every tight state `b` in the entire state space (including the transient first-flat entry
     gate `a₀ = go s_last` of `hFirstFlatChild`) has exact omission size `(gone b).card = m`
     and satisfies `BRsub.Sat q E (X.V \ gone b)`.
   - Combined with `FlatDefectCollapse.defect_forces_two_omissions`, whenever `D \ E ≠ ∅`:
     (i) `(gone a₀).card = (gone a_per).card ≥ 2` unconditionally,
     (ii) every dropped native arc `(u → v) ∈ X.D \ E` has at least one endpoint in
          `gone a₀ ⊆ X.V \ gone s_last` (inside the retained support of the slack predecessor!),
     (iii) `FlatDefectCollapse.defect_heavy_in_out_cap` holds on `U_{a₀} = X.V \ gone a₀`.
   - Also proves `flat_slack_non_iso`: no bijection `e : U_flat ≃ U_slack` preserves `E`-arcs.
2. **First quantitative bounds directly on the 8 `RawRepairAlternative` leaves
   (`slack_child_E_heavy_row`, `slack_child_native_heavy_row`, `raw_slack_strict_bill_floor`):**
   - Extracts the quantitative margin `δ = 1 - realCol q E U raw rawColumn > 0` at a slack
     periodic child `U = X.V \ gone s` (`hRawColumnSlack`), yielding:
     - an explicit row `u ∈ U` heavily feeding `gone s` in `E`:
       `(c - 1) + realMass (gone s) x + δ * x rawColumn ≤ q * realOutW E (gone s) x u`;
     - the native `X.D` + dropped-arc analogue against `(seedW, seedC)`;
     - the strict transfer-bill floor `(c - 1) + δ * x rawColumn ≤ bill` on `RawTransferBill.exact_bill`.
-/

namespace LeanCH.BR.EntryAndSlackDefect

open Finset Function BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open Closure Closure.ShortestCycleWeights Closure.FirstPacketBarrier Closure.MarkedCyclePeeling
open Closure.PairedFamilyLoop Closure.RawRepairAlternative
open Closure.FlatOrbitSaturation Closure.FlatChildClosure Closure.FlatTransientReturn
open Closure.SlackPairOrbit Closure.RawTransferBill Closure.FullCycleTransfer
open Closure.OpposedPairPrices Closure.CanonicalCycleLaw
open LeanCH.BR.FlatDefectCollapse

/-! ### Section 1: Unconditional Tight-State Omission Size & Transient Entry-Gate Defects -/

/-- **Generalization of `FlatTransientReturn.tight_size` to all `2 ≤ m ≤ q`:**
whenever a reference state `a` satisfies `(gone a).card = m` with `2 ≤ m ≤ q` and
`((V \ gone a).card : ZMod q) = 1`, *every* tight state `b` in the state space (whether
periodic or transient) has the exact same omission size `(gone b).card = m`. -/
theorem tight_size_on_family {F : Family} {q : ℕ} {E : CH.Digraph} {V : Finset ℕ} {m : ℕ}
    (hq : 2 ≤ q) (hm_lo : 2 ≤ m) (hm_hi : m ≤ q)
    (cycles : ∀ M ∈ F, Cycle E V q M)
    {a : PairedFamilyLoop.State F} (count : (gone a).card = m)
    (modOne : ((V \ gone a).card : ZMod q) = 1)
    {b : PairedFamilyLoop.State F} {p : ℕ → ℝ}
    (law : RealDual q E (V \ gone b) 1 p)
    (tight : ∀ z ∈ V \ gone b, realCol q E (V \ gone b) p z = 1) :
    (gone b).card = m := by
  have hprev (s : PairedFamilyLoop.State F) : Cycle E V q (previous s) :=
    cycles _ (mem_product.mp (mem_filter.mp s.property).1).1
  have hcurr (s : PairedFamilyLoop.State F) : Cycle E V q (current s) :=
    cycles _ (mem_product.mp (mem_filter.mp s.property).1).2
  have total (s : PairedFamilyLoop.State F) :
      ((V \ gone s).card : ZMod q) + ((gone s).card : ZMod q) = (V.card : ZMod q) := by
    have eq : (V \ gone s).card + (gone s).card = V.card :=
      card_sdiff_add_card_eq_card (sdiff_subset.trans (hprev s).sub : gone s ⊆ V)
    rw [← Nat.cast_add, eq]
  have hx := total a
  have hy := total b
  rw [modOne, count] at hx
  rw [(CanonicalCycleLaw.unit_columns hq tight).1 law.normalized] at hy
  have hmod : ((gone b).card : ZMod q) = (m : ZMod q) := add_left_cancel (hy.trans hx.symm)
  have hrem := (ZMod.natCast_eq_natCast_iff _ _ _).mp hmod
  change (gone b).card % q = m % q at hrem
  have hcap : (gone b).card ≤ q + 1 := by
    have hle := card_le_card (sdiff_subset : gone b ⊆ previous b)
    rw [(hprev b).size] at hle
    exact hle
  have hpos : 0 < (gone b).card := by
    by_contra! hzero
    have hemp : gone b = ∅ := card_eq_zero.mp (Nat.le_zero.mp hzero)
    have hsub : previous b ⊆ current b := sdiff_eq_empty_iff_subset.mp hemp
    have hne : previous b ≠ current b := (mem_filter.mp b.property).2
    exact hne (eq_of_subset_of_card_le hsub (by rw [(hprev b).size, (hcurr b).size]))
  by_cases hmq : m < q
  · rw [Nat.mod_eq_of_lt hmq] at hrem
    by_cases hbq : (gone b).card < q
    · rwa [Nat.mod_eq_of_lt hbq] at hrem
    · have hred := Nat.mod_eq_sub_mod (show q ≤ (gone b).card by omega)
      rw [hred, Nat.mod_eq_of_lt (by omega)] at hrem
      omega
  · have hm_eq : m = q := by omega
    rw [hm_eq, Nat.mod_self] at hrem
    by_cases hbq : (gone b).card < q
    · rw [Nat.mod_eq_of_lt hbq] at hrem
      omega
    · have hred := Nat.mod_eq_sub_mod (show q ≤ (gone b).card by omega)
      rw [hred, Nat.mod_eq_of_lt (by omega)] at hrem
      omega

/-- **Transient entry-gate defect transfer (`s_last → a₀`):**
whenever `D \ E` contains a dropped native arc `(u → v)` and `a_per` is a periodic flat state
on a `Mark`-scheduled orbit, *every* tight state `a₀ = go s_last` (in particular the first flat
state arriving from a slack predecessor `s_last`) automatically satisfies:
1. `(gone a₀).card = (gone a_per).card ≥ 2` and `(X.V \ gone a₀).card + 1 < X.V.card`,
2. `BRsub.Sat q E (X.V \ gone a₀)` and `E = X.D` on `(X.V \ gone a₀) × (X.V \ gone a₀)`,
3. at least one endpoint of `u → v` lies in `gone a₀ ∩ (X.V \ gone s_last)`. -/
theorem entry_gate_defect_and_size {q n : ℕ} (X : Model q n) (hq : 2 ≤ q) {F : Family}
    (small : SmallerSmallRow q X.V.card)
    (cycles : ∀ M ∈ F, Cycle (graph X.D F) X.V q M)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (sat : ∀ a : periodicPts go, BRsub.Sat q (graph X.D F) (X.V \ gone a.val))
    {x : ℕ → ℚ} {send : ∀ s, ↥(previous s) ≃ ↥(previous (go s))}
    (all_mark : ∀ s, previous (go s) = current s ∧ ∃ b, ∃ r : ↥(previous s),
      graph X.D F b r = false ∧ graph X.D F b (send s r) = true ∧
      FullFamilySchedule.Mark q (graph X.D F) X.V x s (go s) (send s) b (send s r) r)
    (a_per : periodicPts go)
    (modOne : ((X.V \ gone a_per.val).card : ZMod q) = 1)
    {u v : ℕ} (hu : u ∈ X.V) (hv : v ∈ X.V)
    (harc : X.D u v = true) (hmiss : graph X.D F u v = false)
    {s_last : PairedFamilyLoop.State F} {p0 : ℕ → ℝ}
    (law0 : RealDual q (graph X.D F) (X.V \ gone (go s_last)) 1 p0)
    (tight0 : ∀ z ∈ X.V \ gone (go s_last), realCol q (graph X.D F) (X.V \ gone (go s_last)) p0 z = 1) :
    let E := graph X.D F
    let a₀ := go s_last
    (gone a₀).card = (gone a_per.val).card ∧
    2 ≤ (gone a₀).card ∧
    (X.V \ gone a₀).card + 1 < X.V.card ∧
    BRsub.Sat q E (X.V \ gone a₀) ∧
    (∀ i ∈ X.V \ gone a₀, ∀ j ∈ X.V \ gone a₀, E i j = X.D i j) ∧
    ((u ∈ gone a₀ ∧ u ∈ X.V \ gone s_last) ∨ (v ∈ gone a₀ ∧ v ∈ X.V \ gone s_last)) := by
  classical
  intro E a₀
  have hjoin : ∀ s, previous (go s) = current s := fun s => (all_mark s).1
  have hprev (s : PairedFamilyLoop.State F) : Cycle E X.V q (previous s) :=
    cycles _ (mem_product.mp (mem_filter.mp s.property).1).1
  have hcurr (s : PairedFamilyLoop.State F) : Cycle E X.V q (current s) :=
    cycles _ (mem_product.mp (mem_filter.mp s.property).1).2
  have htwo := defect_forces_two_omissions X (by omega : 1 ≤ q) go hjoin sat a_per
    (hprev a_per.val) (hcurr a_per.val) (all_mark a_per.val) hu hv harc hmiss
  have hm_hi : (gone a_per.val).card ≤ q := by
    obtain ⟨t, ht⟩ := (CycleSlotOrbit.base go).surjective a_per
    have hstep : go t.val = a_per.val := congrArg Subtype.val ht
    obtain ⟨hjt, _, _, _, _, _, _, _, _, hy, _⟩ := all_mark t.val
    have hoverlap : (previous a_per.val ∩ current a_per.val).Nonempty := by
      rw [← hstep, hjt]
      exact ⟨_, mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hy).2).1, (mem_inter.mp hy).1⟩⟩
    have hcnt := card_sdiff_add_card_inter (previous a_per.val) (current a_per.val)
    rw [(hprev a_per.val).size] at hcnt
    have hpos := card_pos.mpr hoverlap
    change (gone a_per.val).card + (previous a_per.val ∩ current a_per.val).card = q + 1 at hcnt
    omega
  have hsize_eq : (gone a₀).card = (gone a_per.val).card :=
    tight_size_on_family hq htwo.1 hm_hi cycles rfl modOne law0 tight0
  have htwo0 : 2 ≤ (gone a₀).card := by omega
  have hgsub0 : gone a₀ ⊆ X.V := sdiff_subset.trans (hprev a₀).sub
  have hsplit0 := card_sdiff_add_card_eq_card hgsub0
  have hroom0 : (X.V \ gone a₀).card + 1 < X.V.card := by omega
  have hlive0 : (X.V \ gone a₀).Nonempty := by
    by_contra! hemp
    have hnorm := law0.normalized
    change realMass (X.V \ gone a₀) p0 = 1 at hnorm
    simp [hemp, realMass] at hnorm
  have hfree : QFree E X.V q := PrivateArcEndpoints.graph_free X F
  have hsat0 : BRsub.Sat q E (X.V \ gone a₀) :=
    FlatChildClosure.saturated hq small (by omega) (hfree.mono_set sdiff_subset) hlive0 law0 tight0
  have heq0 : ∀ i ∈ X.V \ gone a₀, ∀ j ∈ X.V \ gone a₀, E i j = X.D i j :=
    fun i hi j hj => FlatOrbitSaturation.child_eq X (by omega : 1 ≤ q) sdiff_subset hsat0 hi hj
  have hhit0 : u ∈ gone a₀ ∨ v ∈ gone a₀ := by
    by_contra! hboth
    have huU : u ∈ X.V \ gone a₀ := mem_sdiff.mpr ⟨hu, hboth.1⟩
    have hvU : v ∈ X.V \ gone a₀ := mem_sdiff.mpr ⟨hv, hboth.2⟩
    have hsame := heq0 u huU v hvU
    have hmissE : E u v = false := hmiss
    rw [harc, hmissE] at hsame
    exact Bool.noConfusion hsame
  have hdisj : Disjoint (gone s_last) (gone a₀) := by
    rw [disjoint_left]
    intro w h1 h2
    exact (mem_sdiff.mp h1).2 ((hjoin s_last) ▸ (mem_sdiff.mp h2).1)
  have hhit_in_prev :
      (u ∈ gone a₀ ∧ u ∈ X.V \ gone s_last) ∨ (v ∈ gone a₀ ∧ v ∈ X.V \ gone s_last) := by
    rcases hhit0 with hu0 | hv0
    · exact Or.inl ⟨hu0, mem_sdiff.mpr ⟨hu, fun hs => disjoint_left.mp hdisj hs hu0⟩⟩
    · exact Or.inr ⟨hv0, mem_sdiff.mpr ⟨hv, fun hs => disjoint_left.mp hdisj hs hv0⟩⟩
  exact ⟨hsize_eq, htwo0, hroom0, hsat0, heq0, hhit_in_prev⟩

/-- **Flat-to-slack non-isomorphism:**
no bijection between a flat child `U_flat` and a slack child `U_slack` can preserve all `E`-arcs. -/
theorem flat_slack_non_iso {q : ℕ} {E : CH.Digraph} {U_flat U_slack : Finset ℕ}
    {p_slack z_flat : ℕ → ℝ} {b : ℕ}
    (law_slack : RealDual q E U_slack 1 p_slack)
    (hb : b ∈ U_slack) (hslack : realCol q E U_slack p_slack b < 1)
    (hzm : realMass U_flat z_flat = 1) (hzp : ∀ i ∈ U_flat, 0 < z_flat i)
    (hzr : ∀ i ∈ U_flat, realRow q E U_flat z_flat i = 1)
    (e : ↥U_flat ≃ ↥U_slack) :
    ∃ i j : ↥U_flat, E i j = true ∧ E (e i) (e j) = false := by
  classical
  let f : ℕ → ℕ := fun x => if h : x ∈ U_flat then (e ⟨x, h⟩ : ℕ) else 0
  have hmaps : ∀ i ∈ U_flat, f i ∈ U_slack := fun i hi => by
    simp only [f, dite_eq_left hi]
    exact (e ⟨i, hi⟩).property
  have honto : ∀ u ∈ U_slack, ∃ t ∈ U_flat, f t = u := by
    intro u hu
    refine ⟨(e.symm ⟨u, hu⟩ : ℕ), (e.symm ⟨u, hu⟩).property, ?_⟩
    simp only [f, dite_eq_left (e.symm ⟨u, hu⟩).property]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
  obtain ⟨u, _, ⟨t, ht, hft⟩, hbroken⟩ :=
    SlackPairOrbit.broken_fiber law_slack hb hslack hzm hzp hzr f hmaps honto
  obtain ⟨j, hj, hetj, hne⟩ := hbroken t ht hft
  have hft' : (e ⟨t, ht⟩ : ℕ) = u := by simpa only [f, dite_eq_left ht] using hft
  have hfj' : f j = (e ⟨j, hj⟩ : ℕ) := by simp only [f, dite_eq_left hj]
  rw [← hft', hfj'] at hne
  exact ⟨⟨t, ht⟩, ⟨j, hj⟩, hetj, hne⟩

/-! ### Section 2: Quantitative Slack-Child & RawRepairAlternative Bounds -/

/-- **Quantitative `E`-omission concentration on a slack child (for the 8 `RawRepairAlternative` leaves):**
at any child `U = V \ G` (`G ⊆ V`) with a slack column `b ∈ U` (`realCol q E U raw b < 1`),
every strict equalized row law `(x, c)` on `(E, V)` has a vertex `u ∈ U` heavily feeding `G`:
`(c - 1) + realMass G x + (1 - realCol q E U raw b) * x b ≤ q * realOutW E G x u`. -/
theorem slack_child_E_heavy_row {q : ℕ} {E : CH.Digraph} {V G : Finset ℕ}
    (hsub : G ⊆ V) {raw x : ℕ → ℝ} {c : ℝ} {b : ℕ}
    (hxn : ∀ i ∈ V, 0 ≤ x i) (hxm : realMass V x = 1)
    (hrows : ∀ i ∈ V, realRow q E V x i = c)
    (hlaw : RealDual q E (V \ G) 1 raw)
    (hb : b ∈ V \ G) (hslack : realCol q E (V \ G) raw b < 1) :
    ∃ u ∈ V \ G,
      (c - 1) + realMass G x + (1 - realCol q E (V \ G) raw b) * x b ≤
        (q : ℝ) * realOutW E G x u := by
  classical
  let U := V \ G
  have hmargin : ∃ u ∈ U, realRow q E U x u + (1 - realCol q E U raw b) * x b ≤ realMass U x := by
    let δ₀ := 1 - realCol q E U raw b
    have hδ₀ : 0 < δ₀ := sub_pos.mpr hslack
    let loss := fun i => x i * (1 - realCol q E U raw i)
    have hsumLoss : δ₀ * x b ≤ ∑ i ∈ U, loss i := by
      rw [mul_comm]
      exact single_le_sum
        (fun i hi => mul_nonneg (hxn i (mem_sdiff.mp hi).1) (sub_nonneg.mpr (hlaw.columns i hi))) hb
    have hbal := real_cross_rows q E U x raw
    have hdef : (∑ i ∈ U, raw i * realRow q E U x i) + (∑ i ∈ U, loss i) = realMass U x := by
      rw [hbal, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by dsimp [loss]; ring
    by_contra! hhigh
    have hpos : ∃ i ∈ U, 0 < raw i := by
      by_contra! hnone
      have hzero : realMass U raw = 0 :=
        sum_eq_zero fun i hi => le_antisymm (hnone i hi) (hlaw.nonneg i hi)
      linarith [hlaw.normalized]
    obtain ⟨j, hjU, hjpos⟩ := hpos
    let target := realMass U x - δ₀ * x b
    have heach (i) (hi : i ∈ U) : target < realRow q E U x i := by
      dsimp only [target]; linarith [hhigh i hi]
    have htot := sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (heach i hi).le (hlaw.nonneg i hi))
      ⟨j, hjU, mul_lt_mul_of_pos_left (heach j hjU) hjpos⟩
    rw [← sum_mul] at htot
    change realMass U raw * target < _ at htot
    rw [hlaw.normalized, one_mul] at htot
    dsimp only [target] at htot
    linarith
  obtain ⟨u, huU, hlight⟩ := hmargin
  have hmassSplit : realMass U x + realMass G x = 1 := by
    have h := sum_sdiff hsub (f := x)
    change realMass U x + realMass G x = realMass V x at h
    rwa [hxm] at h
  have houtSplit : realOutW E U x u + realOutW E G x u = realOutW E V x u :=
    sum_sdiff hsub (f := fun j => if E u j = true then x j else 0)
  have hrowV := hrows u (mem_sdiff.mp huU).1
  unfold realRow at hrowV hlight
  rw [← houtSplit] at hrowV
  dsimp only [U] at hlight hmassSplit hrowV
  refine ⟨u, huU, ?_⟩
  linarith [hmassSplit, hrowV, hlight]

/-- **Quantitative native `X.D` + dropped-arc concentration on a slack child:**
combining `E ⊆ X.D` with `slack_child_E_heavy_row` against any strict equalized native row law
`(w, c_D)` on `(X.D, X.V)` (such as `seedW, seedC`) forces a vertex `u ∈ V \ G` whose native
omission heads plus dropped-arc heads in `V \ G` absorb `(c_D - 1) + realMass G w + δ * w b`. -/
theorem slack_child_native_heavy_row {q n : ℕ} (X : Model q n) {F : Family} {G : Finset ℕ}
    (hsub : G ⊆ X.V) {raw w : ℕ → ℝ} {c : ℝ} {b : ℕ}
    (hwn : ∀ i ∈ X.V, 0 ≤ w i) (hwm : realMass X.V w = 1)
    (hrows : ∀ i ∈ X.V, realRow q X.D X.V w i = c)
    (hlaw : RealDual q (graph X.D F) (X.V \ G) 1 raw)
    (hb : b ∈ X.V \ G) (hslack : realCol q (graph X.D F) (X.V \ G) raw b < 1) :
    let E := graph X.D F
    let U := X.V \ G
    0 < 1 - realCol q E U raw b ∧
    ∃ u ∈ U,
      (c - 1) + realMass G w + (1 - realCol q E U raw b) * w b ≤
        (q : ℝ) * realOutW X.D G w u +
        (q : ℝ) * realMass (U.filter (fun v => X.D u v = true ∧ E u v = false)) w := by
  classical
  intro E U
  let δ₀ := 1 - realCol q E U raw b
  have hmargin : ∃ u ∈ U, realRow q E U w u + δ₀ * w b ≤ realMass U w := by
    let loss := fun i => w i * (1 - realCol q E U raw i)
    have hsumLoss : δ₀ * w b ≤ ∑ i ∈ U, loss i := by
      rw [mul_comm]
      exact single_le_sum
        (fun i hi => mul_nonneg (hwn i (mem_sdiff.mp hi).1) (sub_nonneg.mpr (hlaw.columns i hi))) hb
    have hbal := real_cross_rows q E U w raw
    have hdef : (∑ i ∈ U, raw i * realRow q E U w i) + (∑ i ∈ U, loss i) = realMass U w := by
      rw [hbal, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by dsimp [loss]; ring
    by_contra! hhigh
    have hpos : ∃ i ∈ U, 0 < raw i := by
      by_contra! hnone
      have hzero : realMass U raw = 0 :=
        sum_eq_zero fun i hi => le_antisymm (hnone i hi) (hlaw.nonneg i hi)
      linarith [hlaw.normalized]
    obtain ⟨j, hjU, hjpos⟩ := hpos
    let target := realMass U w - δ₀ * w b
    have heach (i) (hi : i ∈ U) : target < realRow q E U w i := by
      dsimp only [target]; linarith [hhigh i hi]
    have htot := sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (heach i hi).le (hlaw.nonneg i hi))
      ⟨j, hjU, mul_lt_mul_of_pos_left (heach j hjU) hjpos⟩
    rw [← sum_mul] at htot
    change realMass U raw * target < _ at htot
    rw [hlaw.normalized, one_mul] at htot
    dsimp only [target] at htot
    linarith
  obtain ⟨u, huU, hlight⟩ := hmargin
  have hmassSplit : realMass U w + realMass G w = 1 := by
    have h := sum_sdiff hsub (f := w)
    change realMass U w + realMass G w = realMass X.V w at h
    rwa [hwm] at h
  have houtD_split : realOutW X.D U w u + realOutW X.D G w u = realOutW X.D X.V w u :=
    sum_sdiff hsub (f := fun j => if X.D u j = true then w j else 0)
  have houtE_split :
      realOutW X.D U w u =
        realOutW E U w u + realMass (U.filter (fun v => X.D u v = true ∧ E u v = false)) w := by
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
        · obtain ⟨M, used⟩ := active.mp he
          exact ⟨hv, (mem_col.mp used).2.2.2⟩
        · exact ⟨hv, hd⟩
      · rintro ⟨hv, hd⟩
        cases he : E u v
        · exact Or.inr ⟨hv, hd, rfl⟩
        · exact Or.inl ⟨hv, rfl⟩
    have hm : realMass (outN X.D U u) w = realMass S₁ w + realMass S₂ w := by
      rw [← hunion, realMass, sum_union hdisj]
      rfl
    simpa only [realMass, outN, sum_filter, realOutW, S₁, S₂] using hm
  have hrowV := hrows u (mem_sdiff.mp huU).1
  unfold realRow at hrowV hlight
  rw [← houtD_split, houtE_split] at hrowV
  dsimp only [δ₀] at hlight
  refine ⟨sub_pos.mpr hslack, u, huU, ?_⟩
  linarith [hmassSplit, hrowV, hlight]

/-- **Quantitative strict transfer-bill floor on `RawRepairAlternative`:**
whenever a child `U = V \ (A \ M)` has a slack column `b ∈ U` (`realCol q E U raw b < 1`),
the exact transfer bill of `RawTransferBill.exact_bill` strictly exceeds the baseline `c - 1`
by at least `(1 - realCol q E U raw b) * x b`. -/
theorem raw_slack_strict_bill_floor {q : ℕ} {E : CH.Digraph} {V A M : Finset ℕ}
    (hq : 2 ≤ q) (ca : Cycle E V q A) (cm : Cycle E V q M)
    {x : ℕ → ℝ} {c : ℝ} (xp : ∀ z ∈ V, 0 < x z) (xm : realMass V x = 1)
    (rows : ∀ z ∈ V, realRow q E V x z = c) {raw u : ℕ → ℝ}
    (hp : RealDual q E (V \ (A \ M)) 1 raw) (dp : 0 < realMass (V \ A) raw)
    (fromRaw : u = fun j => raw j / realMass (V \ A) raw)
    (P : Pairing E A M) {b : ℕ} (hb : b ∈ V \ (A \ M))
    (hslack : realCol q E (V \ (A \ M)) raw b < 1) :
    let U := V \ (A \ M)
    let T := V \ A
    0 < (1 - realCol q E U raw b) * x b ∧
    (c - 1) + (1 - realCol q E U raw b) * x b ≤
      realMass T raw * debit P x (price q E T u) := by
  classical
  intro U T
  have heq := (RawTransferBill.exact_bill hq ca cm xp xm rows hp dp fromRaw P).1
  let w := fun z => x z + P.deposit x z
  have hdep_nonneg (z : ℕ) : 0 ≤ P.deposit x z := by
    unfold Pairing.deposit
    exact sum_nonneg fun y hy => by
      split_ifs
      · exact (xp y (ca.sub (mem_sdiff.mp hy).1)).le
      · exact le_rfl
  have hwx (z : ℕ) (hz : z ∈ U) : x z ≤ w z := by
    dsimp only [w]
    linarith [hdep_nonneg z]
  have hwp (z : ℕ) (hz : z ∈ U) : 0 ≤ w z :=
    (xp z (mem_sdiff.mp hz).1).le.trans (hwx z hz)
  have hterm_le : w b * (1 - realCol q E U raw b) ≤ internalDefect q E U w raw :=
    single_le_sum (fun z hz => mul_nonneg (hwp z hz) (sub_nonneg.mpr (hp.columns z hz))) hb
  have hmul_le : x b * (1 - realCol q E U raw b) ≤ w b * (1 - realCol q E U raw b) :=
    mul_le_mul_of_nonneg_right (hwx b hb) (sub_nonneg.mpr (hp.columns b hb))
  have hpos_gap : 0 < (1 - realCol q E U raw b) * x b :=
    mul_pos (sub_pos.mpr hslack) (xp b (mem_sdiff.mp hb).1)
  dsimp only [U, T, w] at hterm_le hmul_le hpos_gap ⊢
  exact ⟨hpos_gap, by linarith [heq, hterm_le, hmul_le, mul_comm (1 - realCol q E (V \ (A \ M)) raw b) (x b)]⟩

/-! ### Section 3: Standard Axiom Verification -/

/-- info: 'LeanCH.BR.EntryAndSlackDefect.tight_size_on_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tight_size_on_family

/-- info: 'LeanCH.BR.EntryAndSlackDefect.entry_gate_defect_and_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_gate_defect_and_size

/-- info: 'LeanCH.BR.EntryAndSlackDefect.flat_slack_non_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flat_slack_non_iso

/-- info: 'LeanCH.BR.EntryAndSlackDefect.slack_child_E_heavy_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slack_child_E_heavy_row

/-- info: 'LeanCH.BR.EntryAndSlackDefect.slack_child_native_heavy_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slack_child_native_heavy_row

/-- info: 'LeanCH.BR.EntryAndSlackDefect.raw_slack_strict_bill_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raw_slack_strict_bill_floor

end LeanCH.BR.EntryAndSlackDefect
