import checkpoints.shen_extension.FlatPeelReach
import checkpoints.shen_extension.FlatExchangeChain

/-!
# Unified Factor 2a `ForwardMerge.NativeMergePays` Exits: All-`q` Arc / `m = 1` Trade & All-Odd-`q` `BalancedOffsetOrbit`

Complete, zero-`sorry`, zero-`native_decide`, zero-`nlinarith`, `autoImplicit=false` Lean 4.35.0
module unifying Factor 2a's two remaining structural subcases (`Trade` and `DisjointOffsetOrbit`
with arbitrary `P ≥ 3`, `r₀ ≥ 0`, odd `q = 2(m - r₀) - 1`) with `ForwardMerge.NativeMergePays`
and `FlatPeelReach.budget` — with ZERO `U₁`-flatness and ZERO `Sat` hypotheses!

## Section 1: All-`q` (`3 ≤ q`) Arc / `m = 1` Trade Bridge Criticality & Weight Floors
For ANY arc `E a b = true` (`a, b ∈ V`) in a `QFree E V q` (`3 ≤ q`) digraph with `W := (V.erase a).erase b`:
1. `arc_outW_heavy`: Every positive strict row weighting `w` satisfies `mass W w + w a < q * mass (outN E W b) w`.
2. `arc_escape_walk_characterization`: Every walk of length `≤ q - 1` from `u ∈ outN E W b` leaving `W`
   must have length `q - 1`, terminate at `a` (never `b`), stay inside `W` for `q - 2` steps to some
   `v ∈ inN E W a \ inN E W b`, and start at `u ∈ outN E W b \ outN E W a`.
3. `arc_inA_critical_native_merge` & `arc_smallRow_without_nonuniform_inA` (ALL `q ≥ 3`):
   Deleting `W`-to-`W` arcs entering `inN E W a \ inN E W b` yields `J ⊆ E` with
   `¬SmallRow q J V → NativeMergePays q D V`, hence unconditionally `SmallRow q J V`.
4. `arc_q3_bridge_critical_native_merge` & `arc_q3_smallRow_without_bridges` (SHARP `q = 3`):
   Deleting ONLY `(outN E W b \ outN E W a) → (inN E W a \ inN E W b)` yields `SmallRow 3 J_bridge V`.
5. `arc_bridge_tail_weight_floor` & `arc_bridge_head_weight_floor` (ALL `q ≥ 3`):
   `w a < q * mass (tradeBridgeTails q E W a b) w` and dually `p b < q * mass (tradeBridgeHeads q E W a b) p`.

## Section 2: All-Odd-`q` (`q = 2(m - r₀) - 1`, `P ≥ 3`, `r₀ ≥ 0`) `BalancedOffsetOrbit` Unification
For ANY `BalancedOffsetOrbit q P m k r₀ E V B f` (output of `OffsetOrbitSqueeze.offset_orbit_squeeze`):
1. `BalancedOffsetOrbit.reverse`: Exact self-dual graph reversal (`f t i ↦ f t (m - 1 - i)` preserves `r₀`!).
2. `BalancedOffsetOrbit.core_SP_symmetry`: Full `S_P` symmetry on `Core := (range P).biUnion B` and `W := V \ Core`.
3. `BalancedOffsetOrbit.no_cross_arc_prefix`: For ALL `i < M := m - 1 - r₀` (`q = 2M + 1`),
   ZERO cross-block arcs leave `f s i` (proved via a 2-block cycle for `j ≤ M` and a 3-block cycle for `j > M`).
4. `BalancedOffsetOrbit.exists_heavy_offset_outW`: For ALL odd `q`, ALL `P ≥ 3`, ALL `r₀ ≥ 0`,
   every `S_P`-symmetric positive strict row weighting `w` satisfies
   `∃ i < M, mass W w < q * mass (outN E W (f 0 i)) w`.
5. `BalancedOffsetOrbit.offset_no_module_native_merge`: Kills ALL module offset orbits (uniform `W → Core`
   exits) for ALL odd `q`, ALL `P ≥ 3`, ALL `r₀ ≥ 0` directly via `ForwardMerge.NativeMergePays q D V`!
6. `BalancedOffsetOrbit.offset_smallRow_without_nonuniform_exits`: Deleting `W`-to-`W` arcs entering
   non-uniform exit vertices plus mixed `W → Core` exit arcs `u → f t j` (`M < j < m`, `u ∈ ⋃_{i<M} outN_W(f 0 i)`)
   forces `SmallRow q J V` unconditionally for ALL odd `q`, ALL `P ≥ 3`, ALL `r₀ ≥ 0`!
7. `BalancedOffsetOrbit.offset_q3_m3_r1_ratio_window` & `offset_q3_m3_r1_dual_ratio_window`:
   At `q = 3, m = 3, r₀ = 1` (ALL `P ≥ 3`), `(P - 1) * w (f 0 0) < 3 * w (f 0 1)` and dually
   `(P - 1) * p (f 0 2) < 3 * p (f 0 1)` — even WITH optional `b_2 → b_0` arcs and mixed `b_0 → w → b_2` vertices!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.Factor2aUnifiedNativeMerge

open Finset BRq2 BRq3 BR45 WeightedSD ForwardMerge FlatPeelReach FlatExchangeChain

/-! ### Shared Walk Utilities -/

private lemma walk_trans {G : CH.Digraph} {S : Finset ℕ} {a b c k l : ℕ}
    (w1 : Walk G S a b k) (w2 : Walk G S b c l) : Walk G S a c (k + l) := by
  induction w1 with
  | refl => simpa using w2
  | @step x y _ _ hy hxy _ ih =>
    have := Walk.step hy hxy (ih w2)
    simpa [Nat.succ_add] using this

private lemma walk_sub_graph {G₁ G₂ : CH.Digraph} {S : Finset ℕ}
    (hsub : ∀ u v, G₁ u v = true → G₂ u v = true) {a b k : ℕ}
    (w : Walk G₁ S a b k) : Walk G₂ S a b k := by
  induction w with
  | refl => exact .refl _
  | step hv hed _ ih => exact .step hv (hsub _ _ hed) ih

private lemma first_exit_from_set {G : CH.Digraph} {V W : Finset ℕ} {a b k : ℕ}
    (w : Walk G V a b k) (ha : a ∈ W) (hb : b ∉ W) :
    ∃ l < k, ∃ v ∈ W, ∃ p ∈ V \ W, Walk G W a v l ∧ G v p = true := by
  induction w with
  | refl => exact (hb ha).elim
  | @step x y z n hyV hxy tail ih =>
    by_cases hyW : y ∈ W
    · obtain ⟨l, hlt, v, hvW, p, hpVW, wW, hvp⟩ := ih hyW hb
      exact ⟨l + 1, Nat.succ_lt_succ hlt, v, hvW, p, hpVW, .step hyW hxy wW, hvp⟩
    · exact ⟨0, Nat.zero_lt_succ n, x, ha, y, mem_sdiff.mpr ⟨hyV, hyW⟩, .refl _, hxy⟩

private lemma peel_last_walk {G : CH.Digraph} {S : Finset ℕ} {a b l : ℕ}
    (w : Walk G S a b (l + 1)) (ha : a ∈ S) :
    ∃ v ∈ S, Walk G S a v l ∧ G v b = true := by
  generalize hk : l + 1 = k at w
  induction w generalizing l with
  | refl => omega
  | @step x y z n hyS hxy tail ih =>
    have hn : n = l := by omega
    subst hn
    cases n with
    | zero =>
      cases tail
      exact ⟨x, ha, .refl _, hxy⟩
    | succ n' =>
      obtain ⟨v, hvS, wprev, hvb⟩ := ih hyS rfl
      exact ⟨v, hvS, .step hyS hxy wprev, hvb⟩

private lemma rounds_sub_V {q : ℕ} {G : CH.Digraph} {V U : Finset ℕ} (hU : U ⊆ V)
    (w : ℕ → ℚ) (l : ℕ) : rounds q G V w U l ⊆ V := by
  induction l with
  | zero => exact hU
  | succ _ prev => exact (filter_subset _ _).trans prev

private lemma nonempty_of_heavy {q : ℕ} {G : CH.Digraph} {W : Finset ℕ} {w : ℕ → ℚ} {u : ℕ}
    (hheavy : mass W w < (q : ℚ) * mass (outN G W u) w) : W.Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hout : outN G W u = ∅ := subset_empty.mp (hemp ▸ outN_subset)
  rw [hout, hemp] at hheavy
  simp [mass] at hheavy

/-! ============================================================================
### Section 1: All-`q` (`3 ≤ q`) Arc / `m = 1` Trade `NativeMergePays` Bridge Criticality
============================================================================ -/

section ArcTrade

variable {q : ℕ} {E : CH.Digraph} {V : Finset ℕ} {a b : ℕ}

/-- Delete every `W`-to-`W` arc entering `inN E W a \ inN E W b` (general `q ≥ 3`). -/
def delInA (E : CH.Digraph) (W : Finset ℕ) (a b : ℕ) : CH.Digraph :=
  fun u v => if u ∈ W ∧ v ∈ W ∧ E v a = true ∧ E v b = false then false else E u v

/-- Delete ONLY the sharp `q = 3` trade bridge arcs
`(outN E W b \ outN E W a) → (inN E W a \ inN E W b)` inside `W`. -/
def delTradeBridge (E : CH.Digraph) (W : Finset ℕ) (a b : ℕ) : CH.Digraph :=
  fun u v =>
    if u ∈ W ∧ v ∈ W ∧ E b u = true ∧ E a u = false ∧ E v a = true ∧ E v b = false
    then false else E u v

private lemma delInA_sub (E : CH.Digraph) (W : Finset ℕ) (a b : ℕ) :
    ∀ u v, delInA E W a b u v = true → E u v = true := by
  intro u v h
  unfold delInA at h
  split_ifs at h
  exact h

private lemma delTradeBridge_sub (E : CH.Digraph) (W : Finset ℕ) (a b : ℕ) :
    ∀ u v, delTradeBridge E W a b u v = true → E u v = true := by
  intro u v h
  unfold delTradeBridge at h
  split_ifs at h
  exact h

private lemma arc_W_props (hq : 3 ≤ q) (free : QFree E V q)
    (ha : a ∈ V) (hb : b ∈ V) (hab : E a b = true) :
    let W := (V.erase a).erase b
    a ≠ b ∧ b ∈ V.erase a ∧ W ⊆ V ∧ W.card + 2 = V.card ∧
      E b b = false ∧ E b a = false := by
  intro W
  have hne : a ≠ b := fun heq => loopfree free (by omega) ha (heq ▸ hab)
  have hb_er : b ∈ V.erase a := mem_erase.mpr ⟨hne.symm, hb⟩
  have hsub : W ⊆ V := (erase_subset _ _).trans (erase_subset _ _)
  have hca : (V.erase a).card + 1 = V.card := card_erase_add_one ha
  have hcb : W.card + 1 = (V.erase a).card := card_erase_add_one hb_er
  have hbb : E b b = false := Bool.eq_false_iff.mpr (loopfree free (by omega) hb)
  have hba : E b a = false := Bool.eq_false_iff.mpr fun h =>
    free a 2 (by decide) (by omega) (.step hb hab (.step ha h (.refl _)))
  exact ⟨hne, hb_er, hsub, by omega, hbb, hba⟩

/-- For ANY arc `a → b` in a `QFree E V q` digraph (`3 ≤ q`), every positive strict row
weighting `w` forces `mass W w + w a < q * mass (outN E W b) w` where `W = (V.erase a).erase b`. -/
theorem arc_outW_heavy (hq : 3 ≤ q) (free : QFree E V q)
    (ha : a ∈ V) (hb : b ∈ V) (hab : E a b = true)
    {w : ℕ → ℚ} (pos : ∀ v ∈ V, 0 < w v)
    (strict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    let W := (V.erase a).erase b
    mass W w + w a < (q : ℚ) * mass (outN E W b) w ∧ W.Nonempty := by
  intro W
  obtain ⟨_, hb_er, _, _, hbb, hba⟩ := arc_W_props hq free ha hb hab
  have hmass : mass V w = mass W w + w b + w a := by
    unfold mass
    rw [sum_erase_add _ _ hb_er, sum_erase_add _ _ ha]
  have hout : outW E V w b = outW E W w b := by
    unfold outW
    rw [← sum_erase_add V _ ha, ← sum_erase_add (V.erase a) _ hb_er]
    simp only [hbb, hba, Bool.false_eq_true, ite_false, add_zero]
    rfl
  have hrb := strict b hb
  rw [WeightedSD.row, hout, outW_eq_mass, hmass] at hrb
  have hheavy : mass W w + w a < (q : ℚ) * mass (outN E W b) w := by linarith only [hrb]
  have hwa : 0 < w a := pos a ha
  exact ⟨hheavy, nonempty_of_heavy (by linarith only [hheavy, hwa])⟩

/-- Exact characterization of any short walk (`≤ q - 1` steps) from `u ∈ outN E W b`
leaving `W = (V.erase a).erase b`: it MUST have length `q - 1`, hit `a`, travel `q - 2` steps
inside `W` to some `v ∈ inN E W a \ inN E W b`, and start at `u ∈ outN E W b \ outN E W a`. -/
theorem arc_escape_walk_characterization (hq : 3 ≤ q) (free : QFree E V q)
    (ha : a ∈ V) (hb : b ∈ V) (hab : E a b = true)
    {u x k : ℕ} (hu : u ∈ outN E ((V.erase a).erase b) b)
    (hk : k ≤ q - 1) (hx : x ∉ (V.erase a).erase b)
    (walk : Walk E V u x k) :
    let W := (V.erase a).erase b
    E a u = false ∧
      ∃ v ∈ W, E v a = true ∧ E v b = false ∧ Walk E W u v (q - 2) := by
  intro W
  have hsubW : W ⊆ V := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨huW, hbu⟩ := mem_outN.mp hu
  obtain ⟨l, hlt, v, hvW, p, hpVW, wW, hvp⟩ := first_exit_from_set walk huW hx
  have hpV : p ∈ V := (mem_sdiff.mp hpVW).1
  have hpnotW : p ∉ W := (mem_sdiff.mp hpVW).2
  have hpa_or_b : p = a ∨ p = b := by
    by_contra hneither
    push Not at hneither
    exact hpnotW (mem_erase.mpr ⟨hneither.2, mem_erase.mpr ⟨hneither.1, hpV⟩⟩)
  have hpb_false : p ≠ b := by
    intro hpb
    subst p
    have cyc : Walk E V b b (l + 2) :=
      .step (hsubW huW) hbu ((wW.mono hsubW).snoc hb hvp)
    exact free b (l + 2) (by omega) (by omega) cyc
  have hpa : p = a := hpa_or_b.resolve_right hpb_false
  subst p
  have hl_eq : l = q - 2 := by
    by_contra hne
    have cyc : Walk E V a a (l + 3) :=
      .step hb hab (.step (hsubW huW) hbu ((wW.mono hsubW).snoc ha hvp))
    exact free a (l + 3) (by omega) (by omega) cyc
  subst hl_eq
  have hau : E a u = false := Bool.eq_false_iff.mpr fun h => by
    have cyc : Walk E V a a (q - 2 + 1 + 1) :=
      .step (hsubW huW) h ((wW.mono hsubW).snoc ha hvp)
    exact free a (q - 2 + 1 + 1) (by omega) (by omega) cyc
  have hvb : E v b = false := Bool.eq_false_iff.mpr fun h => by
    have cyc : Walk E V b b (q - 2 + 1 + 1) :=
      .step (hsubW huW) hbu ((wW.mono hsubW).snoc hb h)
    exact free b (q - 2 + 1 + 1) (by omega) (by omega) cyc
  exact ⟨hau, v, hvW, hvp, hvb, wW⟩

/-- **All-`q` (`3 ≤ q`) Arc / `m = 1` Trade Non-Uniform `inA`-Arc Criticality:**
if deleting `W`-to-`W` arcs entering `inN E W a \ inN E W b` leaves `¬SmallRow q J V`, then
`ForwardMerge.NativeMergePays q D V` fires directly on `U = W`. -/
theorem arc_inA_critical_native_merge (hq : 3 ≤ q) {D : CH.Digraph}
    (hsub : ∀ u v, E u v = true → D u v = true)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (ha : a ∈ V) (hb : b ∈ V) (hab : E a b = true)
    (badJ : ¬SmallRow q (delInA E ((V.erase a).erase b) a b) V) :
    NativeMergePays q D V := by
  let W := (V.erase a).erase b
  let J := delInA E W a b
  have hJE : ∀ u v, J u v = true → E u v = true := delInA_sub E W a b
  have hJD : ∀ u v, J u v = true → D u v = true := fun u v h => hsub u v (hJE u v h)
  have freeJ : QFree J V q := qfree_sub hJE free
  have ha_notW : a ∉ W := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have hb_notW : b ∉ W := fun h => (mem_erase.mp h).1 rfl
  have hJab : J a b = true := by simp [J, delInA, ha_notW, hab]
  have hJ_outb : ∀ u ∈ W, J b u = E b u := fun u _ => by simp [J, delInA, hb_notW]
  obtain ⟨_, _, hsubW, hcardW, _, _⟩ := arc_W_props hq free ha hb hab
  obtain ⟨w, wnn, _, wstrict⟩ := strict_witness_of_not_smallRow badJ
  have wpos := strict_positive_of_proper_smallRow (fun S ss ne => small.induced freeJ S ss ne)
    w wnn wstrict
  obtain ⟨hheavy, hWlive⟩ := arc_outW_heavy hq freeJ ha hb hJab wpos wstrict
  have hsafe : outN J W b ⊆ interior J V W (q - 1) := by
    intro u hu
    obtain ⟨huW, hJbu⟩ := mem_outN.mp hu
    refine mem_filter.mpr ⟨hsubW huW, fun x hx => ?_⟩
    obtain ⟨_, k, hk, walkJ⟩ := mem_ball.mp hx
    by_contra hxW
    have hEbu : E b u = true := (hJ_outb u huW).symm.trans hJbu
    obtain ⟨l, hlt, v, hvW, p, hpVW, wW_J, hJvp⟩ := first_exit_from_set walkJ huW hxW
    have hpV : p ∈ V := (mem_sdiff.mp hpVW).1
    have hpnotW : p ∉ W := (mem_sdiff.mp hpVW).2
    have hpa_or_b : p = a ∨ p = b := by
      by_contra hneither
      push Not at hneither
      exact hpnotW (mem_erase.mpr ⟨hneither.2, mem_erase.mpr ⟨hneither.1, hpV⟩⟩)
    have hEvp : E v p = true := hJE v p hJvp
    have wW_E : Walk E W u v l := walk_sub_graph hJE wW_J
    have hpb_false : p ≠ b := by
      intro hpb; subst p
      exact free b (l + 2) (by omega) (by omega) (.step (hsubW huW) hEbu ((wW_E.mono hsubW).snoc hb hEvp))
    have hpa : p = a := hpa_or_b.resolve_right hpb_false
    subst p
    have hl_eq : l = q - 2 := by
      by_contra hne
      exact free a (l + 3) (by omega) (by omega)
        (.step hb hab (.step (hsubW huW) hEbu ((wW_E.mono hsubW).snoc ha hEvp)))
    have hvb : E v b = false := Bool.eq_false_iff.mpr fun h => by
      have cyc : Walk E V b b (l + 1 + 1) :=
        .step (hsubW huW) hEbu ((wW_E.mono hsubW).snoc hb h)
      exact free b (l + 1 + 1) (by omega) (by omega) cyc
    -- Since q ≥ 3, l = q - 2 ≥ 1, so peel the last W-to-W arc entering v!
    have hl_succ : l = (q - 3) + 1 := by omega
    rw [hl_succ] at wW_J
    obtain ⟨y, hyW, _, hJyv⟩ := peel_last_walk wW_J huW
    simp [J, delInA, hyW, hvW, hEvp, hvb] at hJyv
  have hsurv : outN J W b ⊆ rounds q J V w W (q - 1) :=
    hsafe.trans (FlatPeelReach.survives hsubW (fun i hi => (wstrict i hi).le) (q - 1))
  have hmono : mass (outN J W b) w ≤ mass (rounds q J V w W (q - 1)) w :=
    mass_mono hsurv fun i hi => (wpos i (rounds_sub_V hsubW w (q - 1) hi)).le
  have hwa : 0 < w a := wpos a ha
  have hbill : mass W w ≤ (q : ℚ) * mass (rounds q J V w W (q - 1)) w := by
    have h1 : mass W w < (q : ℚ) * mass (outN J W b) w := by linarith only [hheavy, hwa]
    exact h1.le.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg q))
  have hWroom : W.card + 1 < V.card := by dsimp only [W] at *; omega
  exact ⟨J, hJD, Or.inl ⟨W, hsubW, hWroom, hWlive, w, wpos, wstrict, hbill⟩⟩

/-- **All-`q` (`3 ≤ q`) Unconditional `SmallRow` Without Non-Uniform `inA` Arcs:**
deleting `W`-to-`W` arcs entering `inN E W a \ inN E W b` unconditionally forces `SmallRow q J V`. -/
theorem arc_smallRow_without_nonuniform_inA (hq : 3 ≤ q)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (ha : a ∈ V) (hb : b ∈ V) (hab : E a b = true) :
    SmallRow q (delInA E ((V.erase a).erase b) a b) V := by
  by_contra hbad
  exact ForwardMerge.no_native_merge (by omega) free small
    (arc_inA_critical_native_merge hq (fun _ _ h => h) free small ha hb hab hbad)

/-- **Sharp `q = 3` Arc / `m = 1` Trade Asymmetric Bridge Criticality:**
deleting ONLY `(outN E W b \ outN E W a) → (inN E W a \ inN E W b)` triggers
`ForwardMerge.NativeMergePays 3 D V` if `¬SmallRow 3 J_bridge V`. -/
theorem arc_q3_bridge_critical_native_merge {D : CH.Digraph}
    (hsub : ∀ u v, E u v = true → D u v = true)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    (ha : a ∈ V) (hb : b ∈ V) (hab : E a b = true)
    (badJ : ¬SmallRow 3 (delTradeBridge E ((V.erase a).erase b) a b) V) :
    NativeMergePays 3 D V := by
  let W := (V.erase a).erase b
  let J := delTradeBridge E W a b
  have hJE : ∀ u v, J u v = true → E u v = true := delTradeBridge_sub E W a b
  have hJD : ∀ u v, J u v = true → D u v = true := fun u v h => hsub u v (hJE u v h)
  have freeJ : QFree J V 3 := qfree_sub hJE free
  have ha_notW : a ∉ W := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have hb_notW : b ∉ W := fun h => (mem_erase.mp h).1 rfl
  have hJab : J a b = true := by simp [J, delTradeBridge, ha_notW, hab]
  have hJ_outb : ∀ u ∈ W, J b u = E b u := fun u _ => by simp [J, delTradeBridge, hb_notW]
  obtain ⟨_, _, hsubW, hcardW, _, _⟩ := arc_W_props (by decide : 3 ≤ 3) free ha hb hab
  obtain ⟨w, wnn, _, wstrict⟩ := strict_witness_of_not_smallRow badJ
  have wpos := strict_positive_of_proper_smallRow (fun S ss ne => small.induced freeJ S ss ne)
    w wnn wstrict
  obtain ⟨hheavy, hWlive⟩ := arc_outW_heavy (by decide : 3 ≤ 3) freeJ ha hb hJab wpos wstrict
  have hsafe : outN J W b ⊆ interior J V W 2 := by
    intro u hu
    obtain ⟨huW, hJbu⟩ := mem_outN.mp hu
    refine mem_filter.mpr ⟨hsubW huW, fun x hx => ?_⟩
    obtain ⟨_, k, hk, walkJ⟩ := mem_ball.mp hx
    by_contra hxW
    have hEbu : E b u = true := (hJ_outb u huW).symm.trans hJbu
    obtain ⟨l, hlt, v, hvW, p, hpVW, wW_J, hJvp⟩ := first_exit_from_set walkJ huW hxW
    have hpV : p ∈ V := (mem_sdiff.mp hpVW).1
    have hpnotW : p ∉ W := (mem_sdiff.mp hpVW).2
    have hpa_or_b : p = a ∨ p = b := by
      by_contra hneither
      push Not at hneither
      exact hpnotW (mem_erase.mpr ⟨hneither.2, mem_erase.mpr ⟨hneither.1, hpV⟩⟩)
    have hEvp : E v p = true := hJE v p hJvp
    have wW_E : Walk E W u v l := walk_sub_graph hJE wW_J
    have hpb_false : p ≠ b := by
      intro hpb; subst p
      exact free b (l + 2) (by omega) (by omega) (.step (hsubW huW) hEbu ((wW_E.mono hsubW).snoc hb hEvp))
    have hpa : p = a := hpa_or_b.resolve_right hpb_false
    subst p
    have hl_eq : l = 1 := by
      by_contra hne
      exact free a (l + 3) (by omega) (by omega)
        (.step hb hab (.step (hsubW huW) hEbu ((wW_E.mono hsubW).snoc ha hEvp)))
    subst hl_eq
    have hau : E a u = false := Bool.eq_false_iff.mpr fun h =>
      free a 3 (by decide) le_rfl (.step (hsubW huW) h ((wW_E.mono hsubW).snoc ha hEvp))
    have hvb : E v b = false := Bool.eq_false_iff.mpr fun h =>
      free b 3 (by decide) le_rfl (.step (hsubW huW) hEbu ((wW_E.mono hsubW).snoc hb h))
    rcases wW_J with _ | ⟨_, hJuv, tail⟩
    cases tail
    dsimp only [J, delTradeBridge] at hJuv
    rw [ite_eq_left ⟨huW, hvW, hEbu, hau, hEvp, hvb⟩] at hJuv
    exact Bool.noConfusion hJuv
  have hsurv : outN J W b ⊆ rounds 3 J V w W 2 :=
    hsafe.trans (FlatPeelReach.survives hsubW (fun i hi => (wstrict i hi).le) 2)
  have hmono : mass (outN J W b) w ≤ mass (rounds 3 J V w W 2) w :=
    mass_mono hsurv fun i hi => (wpos i (rounds_sub_V hsubW w 2 hi)).le
  have hwa : 0 < w a := wpos a ha
  have hbill : mass W w ≤ (3 : ℚ) * mass (rounds 3 J V w W 2) w := by
    norm_num at hheavy
    have h1 : mass W w < (3 : ℚ) * mass (outN J W b) w := by linarith only [hheavy, hwa]
    exact h1.le.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))
  have hWroom : W.card + 1 < V.card := by dsimp only [W] at *; omega
  exact ⟨J, hJD, Or.inl ⟨W, hsubW, hWroom, hWlive, w, wpos, wstrict, hbill⟩⟩

/-- **Sharp `q = 3` Unconditional `SmallRow` Without Asymmetric Trade Bridges:**
deleting ONLY `(outN E W b \ outN E W a) → (inN E W a \ inN E W b)` unconditionally forces
`SmallRow 3 J_bridge V`. -/
theorem arc_q3_smallRow_without_bridges (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    (ha : a ∈ V) (hb : b ∈ V) (hab : E a b = true) :
    SmallRow 3 (delTradeBridge E ((V.erase a).erase b) a b) V := by
  by_contra hbad
  exact ForwardMerge.no_native_merge (by decide) free small
    (arc_q3_bridge_critical_native_merge (fun _ _ h => h) free small ha hb hab hbad)

/-- All-`q` trade bridge tails: vertices `u ∈ outN E W b \ outN E W a` that reach
`inN E W a \ inN E W b` in `q - 2` steps inside `W`. -/
noncomputable def tradeBridgeTails (q : ℕ) (E : CH.Digraph) (W : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  open Classical in
  (outN E W b).filter (fun u =>
    E a u = false ∧ ∃ v ∈ W, E v a = true ∧ E v b = false ∧ Walk E W u v (q - 2))

/-- All-`q` trade bridge heads (exact dual of `tradeBridgeTails` under graph reversal). -/
noncomputable def tradeBridgeHeads (q : ℕ) (E : CH.Digraph) (W : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  tradeBridgeTails q (fun u v => E v u) W b a

/-- **All-`q` (`3 ≤ q`) Quantitative Trade Bridge Tail Weight Floor:**
for ANY arc `a → b` and ANY positive strict row weighting `w`,
`w a < q * mass (tradeBridgeTails q E W a b) w` (with ZERO `Sat` or `Flat` hypotheses!). -/
theorem arc_bridge_tail_weight_floor (hq : 3 ≤ q) (free : QFree E V q)
    (small : SmallerSmallRow q V.card)
    (ha : a ∈ V) (hb : b ∈ V) (hab : E a b = true)
    {w : ℕ → ℚ} (pos : ∀ v ∈ V, 0 < w v)
    (strict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    let W := (V.erase a).erase b
    w a < (q : ℚ) * mass (tradeBridgeTails q E W a b) w ∧
      (tradeBridgeTails q E W a b).Nonempty := by
  classical
  intro W
  obtain ⟨_, _, hsubW, hcardW, _, _⟩ := arc_W_props hq free ha hb hab
  obtain ⟨hheavy, hWlive⟩ := arc_outW_heavy hq free ha hb hab pos strict
  let T := tradeBridgeTails q E W a b
  have hT_sub : T ⊆ outN E W b := filter_subset _ _
  have hsafe : outN E W b \ T ⊆ interior E V W (q - 1) := by
    intro u hu
    obtain ⟨hu_out, hu_notT⟩ := mem_sdiff.mp hu
    have huW : u ∈ W := (mem_outN.mp hu_out).1
    refine mem_filter.mpr ⟨hsubW huW, fun x hx => ?_⟩
    obtain ⟨_, k, hk, walk⟩ := mem_ball.mp hx
    by_contra hxW
    obtain ⟨hau, v, hvW, hva, hvb, wW⟩ :=
      arc_escape_walk_characterization hq free ha hb hab hu_out hk hxW walk
    exact hu_notT (mem_filter.mpr ⟨hu_out, hau, v, hvW, hva, hvb, wW⟩)
  have hbud := FlatPeelReach.budget (by omega : 2 ≤ q) free small hsubW (by omega) hWlive pos strict
  have hmono : mass (outN E W b \ T) w ≤ mass (interior E V W (q - 1)) w :=
    mass_mono hsafe fun u hu => (pos u (mem_filter.mp hu).1).le
  have hsplit : mass (outN E W b \ T) w + mass T w = mass (outN E W b) w := sum_sdiff hT_sub
  have hqnn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  have hle : (q : ℚ) * mass (outN E W b \ T) w < mass W w :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmono hqnn) hbud
  have hmul_split : (q : ℚ) * mass (outN E W b \ T) w + (q : ℚ) * mass T w =
      (q : ℚ) * mass (outN E W b) w := by rw [← mul_add, hsplit]
  have hwa_lt : w a < (q : ℚ) * mass T w := by linarith only [hheavy, hle, hmul_split]
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hwa_lt
    simp only [mass, sum_empty, mul_zero] at hwa_lt
    linarith only [pos a ha, hwa_lt]
  exact ⟨hwa_lt, hTne⟩

/-- **All-`q` (`3 ≤ q`) Dual Quantitative Trade Bridge Head Weight Floor:**
for ANY arc `a → b` and ANY positive strict column weighting `p`,
`p b < q * mass (tradeBridgeHeads q E W a b) p`. -/
theorem arc_bridge_head_weight_floor (hq : 3 ≤ q) (free : QFree E V q)
    (small : SmallerSmallRow q V.card)
    (ha : a ∈ V) (hb : b ∈ V) (hab : E a b = true)
    {p : ℕ → ℚ} (pos : ∀ v ∈ V, 0 < p v)
    (strict : ∀ v ∈ V, mass V p < WeightedSD.row q (fun u v => E v u) V p v) :
    let W := (V.erase a).erase b
    p b < (q : ℚ) * mass (tradeBridgeHeads q E W a b) p ∧
      (tradeBridgeHeads q E W a b).Nonempty := by
  have hW_eq : (V.erase b).erase a = (V.erase a).erase b := by
    ext x; simp only [mem_erase]; tauto
  have h := arc_bridge_tail_weight_floor (E := fun u v => E v u) hq free.reverse small hb ha hab pos strict
  dsimp only at h ⊢
  rwa [tradeBridgeHeads, ← hW_eq]

end ArcTrade

/-! ============================================================================
### Section 2: All-Odd-`q` (`q = 2(m - r₀) - 1`, `P ≥ 3`, `r₀ ≥ 0`) `BalancedOffsetOrbit`
============================================================================ -/

/-- A balanced periodic offset orbit of `P ≥ 3` pairwise-disjoint twin blocks `B 0, …, B (P - 1)`
of size `m`, with constant offset `r₀` and `2 * r₀ + (q + 1) = 2 * m` (established directly from
`DisjointOffsetOrbit` by `OffsetOrbitSqueeze.offset_orbit_squeeze`). -/
structure BalancedOffsetOrbit (q P m k r₀ : ℕ) (E : CH.Digraph) (V : Finset ℕ)
    (B : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  hq : 3 ≤ q
  hP : 3 ≤ P
  hk : 1 ≤ k
  hkm : k ≤ m
  hsum : m + k = q + 1
  hbal : 2 * r₀ + (q + 1) = 2 * m
  B_per : ∀ t, B (t + P) = B t
  f_per : ∀ t i, f (t + P) i = f t i
  sub : ∀ t, B t ⊆ V
  card : ∀ t, (B t).card = m
  chain : ∀ t, Chain E (B t) (f t)
  bridge_out : ∀ t, E (f t (m - 1)) (f (t + 1) r₀) = true
  bridge_in : ∀ t, E (f (t + 1) (r₀ + k - 1)) (f t 0) = true
  disj : ∀ s < P, ∀ t < P, s ≠ t → Disjoint (B s) (B t)
  twin : ∀ t z, z ∈ V → z ∉ B t → z ∉ B (t + 1) → ∀ i < m,
    E (f t i) z = E (f (t + 1) i) z ∧ E z (f t i) = E z (f (t + 1) i)

namespace BalancedOffsetOrbit

variable {q P m k r₀ : ℕ} {E : CH.Digraph} {V : Finset ℕ} {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}

/-- The prefix cutoff `M := m - 1 - r₀`, satisfying `q = 2 * M + 1`, `1 ≤ M`, `r₀ ≤ M`, `r₀ + k - 1 = M`. -/
def prefM (m r₀ : ℕ) : ℕ := m - 1 - r₀

/-- The union of all `P` pairwise-disjoint blocks. -/
def Core (P : ℕ) (B : ℕ → Finset ℕ) : Finset ℕ := (range P).biUnion B

/-- The exterior `W := V \ Core`. -/
def Ext (V : Finset ℕ) (P : ℕ) (B : ℕ → Finset ℕ) : Finset ℕ := V \ Core P B

lemma prefM_props (O : BalancedOffsetOrbit q P m k r₀ E V B f) :
    let M := prefM m r₀
    q = 2 * M + 1 ∧ 1 ≤ M ∧ r₀ ≤ M ∧ M < m ∧ r₀ + k - 1 = M ∧ k = m - 2 * r₀ := by
  have := O.hq; have := O.hk; have := O.hkm; have := O.hsum; have := O.hbal
  dsimp only [prefM]
  omega

lemma f_mem (O : BalancedOffsetOrbit q P m k r₀ E V B f) (t : ℕ) {i : ℕ} (hi : i < m) :
    f t i ∈ B t :=
  (O.chain t).mem ((O.card t).symm ▸ hi)

lemma f_mem_V (O : BalancedOffsetOrbit q P m k r₀ E V B f) (t : ℕ) {i : ℕ} (hi : i < m) :
    f t i ∈ V :=
  O.sub t (O.f_mem t hi)

lemma core_sub_V (O : BalancedOffsetOrbit q P m k r₀ E V B f) : Core P B ⊆ V := by
  intro x hx
  obtain ⟨t, _, hxt⟩ := mem_biUnion.mp hx
  exact O.sub t hxt

lemma f_mem_core (O : BalancedOffsetOrbit q P m k r₀ E V B f) {t i : ℕ} (ht : t < P) (hi : i < m) :
    f t i ∈ Core P B :=
  mem_biUnion.mpr ⟨t, mem_range.mpr ht, O.f_mem t hi⟩

lemma ext_sub_V : Ext V P B ⊆ V := sdiff_subset

lemma disj_core_ext : Disjoint (Core P B) (Ext V P B) := disjoint_sdiff

lemma cover_V (O : BalancedOffsetOrbit q P m k r₀ E V B f) :
    Core P B ∪ Ext V P B = V := union_sdiff_of_subset O.core_sub_V

lemma card_core (O : BalancedOffsetOrbit q P m k r₀ E V B f) :
    (Core P B).card = P * m := by
  unfold Core
  rw [card_biUnion (fun s hs t ht hne => O.disj s (mem_range.mp hs) t (mem_range.mp ht) hne)]
  simp only [O.card, sum_const, card_range, smul_eq_mul]

lemma card_V_eq (O : BalancedOffsetOrbit q P m k r₀ E V B f) :
    V.card = P * m + (Ext V P B).card := by
  have h := card_sdiff_add_card_eq_card O.core_sub_V
  rw [O.card_core] at h
  dsimp only [Ext]
  omega

lemma card_ext_add_one_lt (O : BalancedOffsetOrbit q P m k r₀ E V B f) :
    (Ext V P B).card + 1 < V.card := by
  have hV := O.card_V_eq; have hP := O.hP; have hm : 1 ≤ m := le_trans O.hk O.hkm
  have hPm : 3 ≤ P * m := Nat.le_mul_of_pos_right 3 (by omega) |>.trans (Nat.mul_le_mul_right m hP)
  omega

lemma B_mod (O : BalancedOffsetOrbit q P m k r₀ E V B f) (t : ℕ) : B (t % P) = B t := by
  have hP0 : 0 < P := by have := O.hP; omega
  have hdiv : ∀ n, B (t % P + n * P) = B (t % P) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, O.B_per, ih]
  have h := hdiv (t / P)
  rw [Nat.mul_comm, Nat.mod_add_div] at h
  exact h.symm

lemma f_mod (O : BalancedOffsetOrbit q P m k r₀ E V B f) (t i : ℕ) : f (t % P) i = f t i := by
  have hdiv : ∀ n, f (t % P + n * P) i = f (t % P) i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, O.f_per, ih]
  have h := hdiv (t / P)
  rw [Nat.mul_comm, Nat.mod_add_div] at h
  exact h.symm

/-- Cyclic shift of a `BalancedOffsetOrbit` by `1` step. -/
lemma shift (O : BalancedOffsetOrbit q P m k r₀ E V B f) :
    BalancedOffsetOrbit q P m k r₀ E V (fun t => B (t + 1)) (fun t => f (t + 1)) where
  hq := O.hq
  hP := O.hP
  hk := O.hk
  hkm := O.hkm
  hsum := O.hsum
  hbal := O.hbal
  B_per := fun t => by rw [show t + P + 1 = (t + 1) + P by omega, O.B_per]
  f_per := fun t i => by rw [show t + P + 1 = (t + 1) + P by omega, O.f_per]
  sub := fun t => O.sub (t + 1)
  card := fun t => O.card (t + 1)
  chain := fun t => O.chain (t + 1)
  bridge_out := fun t => O.bridge_out (t + 1)
  bridge_in := fun t => O.bridge_in (t + 1)
  disj := by
    intro s hs t ht hne
    have hP := O.hP
    by_cases hs1 : s + 1 < P
    · by_cases ht1 : t + 1 < P
      · exact O.disj (s + 1) hs1 (t + 1) ht1 (by omega)
      · have hteq : t + 1 = P := by omega
        rw [hteq, show P = 0 + P by omega, O.B_per]
        exact O.disj (s + 1) hs1 0 (by omega) (by omega)
    · have hseq : s + 1 = P := by omega
      have ht1 : t + 1 < P := by omega
      rw [hseq, show P = 0 + P by omega, O.B_per]
      exact O.disj 0 (by omega) (t + 1) ht1 (by omega)
  twin := fun t z hz h1 h2 i hi => O.twin (t + 1) z hz h1 h2 i hi

lemma shift_iter (O : BalancedOffsetOrbit q P m k r₀ E V B f) (d : ℕ) :
    BalancedOffsetOrbit q P m k r₀ E V (fun t => B (t + d)) (fun t => f (t + d)) := by
  induction d with
  | zero => simpa using O
  | succ d ih =>
    have h := ih.shift
    simpa only [Nat.add_assoc, Nat.add_comm 1 d] using h

private lemma chain_reverse_aux {L : Finset ℕ} {fn : ℕ → ℕ} (hc : Chain E L fn) (hcard : L.card = m) :
    Chain (fun u v => E v u) L (fun i => fn (m - 1 - i)) where
  span := by
    ext x
    simp only [mem_image, mem_range, hcard]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hc.mem (hcard.symm ▸ (by omega : m - 1 - i < m))
    · intro hx
      obtain ⟨j, hj, rfl⟩ := hc.index hx
      rw [hcard] at hj
      exact ⟨m - 1 - j, by omega, by congr 1; omega⟩
  injective := by
    intro i hi j hj heq
    have hi' : i < m := by rw [mem_coe, mem_range, hcard] at hi; exact hi
    have hj' : j < m := by rw [mem_coe, mem_range, hcard] at hj; exact hj
    have hsub := hc.injective (mem_coe.mpr (mem_range.mpr (hcard.symm ▸ (by omega : m - 1 - i < m))))
      (mem_coe.mpr (mem_range.mpr (hcard.symm ▸ (by omega : m - 1 - j < m)))) heq
    omega
  edge := by
    intro i hi j hj
    rw [hcard] at hi hj
    rw [hc.edge (m - 1 - j) (hcard.symm ▸ (by omega)) (m - 1 - i) (hcard.symm ▸ (by omega))]
    omega

/-- **Exact Self-Dual Graph Reversal on `BalancedOffsetOrbit`:**
reversing all arcs and inverting each block chain `i ↦ m - 1 - i` preserves `P, m, k`,
AND the exact offset `r₀`! -/
theorem reverse (O : BalancedOffsetOrbit q P m k r₀ E V B f) :
    BalancedOffsetOrbit q P m k r₀ (fun u v => E v u) V B (fun t i => f t (m - 1 - i)) := by
  obtain ⟨_, _, _, _, hM_eq, hk_eq⟩ := O.prefM_props
  have h1 : m - 1 - (m - 1) = 0 := by omega
  have h2 : m - 1 - r₀ = r₀ + k - 1 := by
    have := O.hq; have := O.hk; have := O.hsum; have := O.hbal; omega
  have h3 : m - 1 - (r₀ + k - 1) = r₀ := by
    have := O.hq; have := O.hk; have := O.hsum; have := O.hbal; omega
  exact
    { hq := O.hq
      hP := O.hP
      hk := O.hk
      hkm := O.hkm
      hsum := O.hsum
      hbal := O.hbal
      B_per := O.B_per
      f_per := fun t i => O.f_per t (m - 1 - i)
      sub := O.sub
      card := O.card
      chain := fun t => chain_reverse_aux (O.chain t) (O.card t)
      bridge_out := fun t => by
        rw [h1, h2]; exact O.bridge_in t
      bridge_in := fun t => by
        rw [Nat.sub_zero, h3]; exact O.bridge_out t
      disj := O.disj
      twin := fun t z hz h1' h2' i hi => by
        have ht := O.twin t z hz h1' h2' (m - 1 - i) (by omega)
        exact ⟨ht.2, ht.1⟩ }

/-- Any vertex `z ∈ B 0` has identical contacts with `f s i` for all `1 ≤ s < P`. -/
lemma twin_prop_from_zero (O : BalancedOffsetOrbit q P m k r₀ E V B f)
    {z : ℕ} (hz : z ∈ B 0) :
    ∀ s, 1 ≤ s → s < P → ∀ i < m,
      E (f s i) z = E (f 1 i) z ∧ E z (f s i) = E z (f 1 i) := by
  intro s hs1 hsP
  induction s with
  | zero => omega
  | succ s ih =>
    intro i hi
    by_cases hs0 : s = 0
    · subst hs0; exact ⟨rfl, rfl⟩
    · have hprev := ih (by omega) (by omega) i hi
      have hns : z ∉ B s := disjoint_left.mp (O.disj 0 (by omega) s (by omega) (by omega)) hz
      have hns1 : z ∉ B (s + 1) :=
        disjoint_left.mp (O.disj 0 (by omega) (s + 1) hsP (by omega)) hz
      have hstep := O.twin s z (O.sub 0 hz) hns hns1 i hi
      exact ⟨hstep.1.symm.trans hprev.1, hstep.2.symm.trans hprev.2⟩

/-- For any `t₀ < P` and any `z ∈ B t₀`, all blocks `s ≠ t₀` (`s < P`) have identical contacts with `z`. -/
lemma twin_prop_general (O : BalancedOffsetOrbit q P m k r₀ E V B f)
    {t₀ s₁ s₂ : ℕ} (ht₀ : t₀ < P) (hs₁ : s₁ < P) (hs₂ : s₂ < P)
    (hne₁ : s₁ ≠ t₀) (hne₂ : s₂ ≠ t₀) {z : ℕ} (hz : z ∈ B t₀) {i : ℕ} (hi : i < m) :
    E (f s₁ i) z = E (f s₂ i) z ∧ E z (f s₁ i) = E z (f s₂ i) := by
  have hP := O.hP
  let O' := O.shift_iter t₀
  have hz' : z ∈ (fun t => B (t + t₀)) 0 := by simpa using hz
  let d₁ := (s₁ + P - t₀) % P
  let d₂ := (s₂ + P - t₀) % P
  have hd₁_lt : d₁ < P := Nat.mod_lt _ (by omega)
  have hd₂_lt : d₂ < P := Nat.mod_lt _ (by omega)
  have hd₁_pos : 1 ≤ d₁ := by
    by_contra h0
    have hmod0 : (s₁ + P - t₀) % P = 0 := by omega
    by_cases hle : t₀ ≤ s₁
    · have : s₁ + P - t₀ = (s₁ - t₀) + P := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod0
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod0
      omega
  have hd₂_pos : 1 ≤ d₂ := by
    by_contra h0
    have hmod0 : (s₂ + P - t₀) % P = 0 := by omega
    by_cases hle : t₀ ≤ s₂
    · have : s₂ + P - t₀ = (s₂ - t₀) + P := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod0
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod0
      omega
  have hf₁ : f (d₁ + t₀) i = f s₁ i := by
    rw [← O.f_mod (d₁ + t₀), ← O.f_mod s₁]
    congr 1
    have hmod : (d₁ + t₀) % P = ((s₁ + P - t₀) + t₀) % P := by
      dsimp only [d₁]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod, show s₁ + P - t₀ + t₀ = s₁ + P by omega, Nat.add_mod_right]
  have hf₂ : f (d₂ + t₀) i = f s₂ i := by
    rw [← O.f_mod (d₂ + t₀), ← O.f_mod s₂]
    congr 1
    have hmod : (d₂ + t₀) % P = ((s₂ + P - t₀) + t₀) % P := by
      dsimp only [d₂]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod, show s₂ + P - t₀ + t₀ = s₂ + P by omega, Nat.add_mod_right]
  have h1 := O'.twin_prop_from_zero hz' d₁ hd₁_pos hd₁_lt i hi
  have h2 := O'.twin_prop_from_zero hz' d₂ hd₂_pos hd₂_lt i hi
  rw [hf₁] at h1; rw [hf₂] at h2
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- Every exterior vertex `u ∈ Ext V P B` has identical contacts with `f t i` for ALL `t`. -/
lemma ext_contacts_eq (O : BalancedOffsetOrbit q P m k r₀ E V B f)
    {u : ℕ} (hu : u ∈ Ext V P B) {i : ℕ} (hi : i < m) (t : ℕ) :
    E (f t i) u = E (f 0 i) u ∧ E u (f t i) = E u (f 0 i) := by
  have huV : u ∈ V := (mem_sdiff.mp hu).1
  have huNotB : ∀ s, u ∉ B s := by
    intro s hs
    have hP0 : 0 < P := by have := O.hP; omega
    rw [← O.B_mod s] at hs
    exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨s % P, mem_range.mpr (Nat.mod_lt s hP0), hs⟩)
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have hstep := O.twin t u huV (huNotB t) (huNotB (t + 1)) i hi
    exact ⟨hstep.1.symm.trans ih.1, hstep.2.symm.trans ih.2⟩

private lemma exists_third_block (hP : 3 ≤ P) {s t : ℕ} (_hs : s < P) (_ht : t < P) :
    ∃ u < P, u ≠ s ∧ u ≠ t := by
  by_cases h0 : s ≠ 0 ∧ t ≠ 0
  · exact ⟨0, by omega, h0.1.symm, h0.2.symm⟩
  · by_cases h1 : s ≠ 1 ∧ t ≠ 1
    · exact ⟨1, by omega, h1.1.symm, h1.2.symm⟩
    · exact ⟨2, by omega, by omega, by omega⟩

/-- **Full `S_P` Symmetry of `Core`:** every cross-block arc `E (f s i) (f t j)` (`s ≠ t < P`)
equals `E (f 0 i) (f 1 j)`. -/
theorem core_SP_symmetry (O : BalancedOffsetOrbit q P m k r₀ E V B f)
    {s t i j : ℕ} (hs : s < P) (ht : t < P) (hne : s ≠ t) (hi : i < m) (hj : j < m) :
    E (f s i) (f t j) = E (f 0 i) (f 1 j) := by
  have hP := O.hP
  -- Step 1: Move (s, t) to (s, 1) or via a third block u distinct from s, t, 0, 1.
  by_cases ht1 : t = 1
  · subst ht1
    by_cases hs0 : s = 0
    · subst hs0; rfl
    · exact (O.twin_prop_general (by omega : 1 < P) hs (by omega : 0 < P) hne (by omega)
        (O.f_mem 1 hj) hi).1
  · by_cases hs1 : s = 1
    · subst hs1
      -- Need E (f 1 i) (f t j) = E (f 0 i) (f 1 j), with t ≠ 1.
      obtain ⟨u, hu, hu1, hut⟩ := exists_third_block hP (by omega : 1 < P) ht
      -- E (f 1 i) (f t j) = E (f u i) (f t j) = E (f u i) (f 1 j) = E (f 0 i) (f 1 j)
      have h1 : E (f 1 i) (f t j) = E (f u i) (f t j) :=
        (O.twin_prop_general ht (by omega : 1 < P) hu hne hut (O.f_mem t hj) hi).1
      have h2 : E (f u i) (f t j) = E (f u i) (f 1 j) :=
        (O.twin_prop_general hu ht (by omega : 1 < P) hut.symm hu1.symm (O.f_mem u hi) hj).2
      have h3 : E (f u i) (f 1 j) = E (f 0 i) (f 1 j) := by
        by_cases hu0 : u = 0
        · subst hu0; rfl
        · exact (O.twin_prop_general (by omega : 1 < P) hu (by omega : 0 < P) hu1 (by omega)
            (O.f_mem 1 hj) hi).1
      exact h1.trans (h2.trans h3)
    · -- s ≠ 1 and t ≠ 1! Just move t -> 1 (fixing s), then s -> 0 (fixing 1)!
      have h1 : E (f s i) (f t j) = E (f s i) (f 1 j) :=
        (O.twin_prop_general hs ht (by omega : 1 < P) hne.symm (Ne.symm hs1) (O.f_mem s hi) hj).2
      have h2 : E (f s i) (f 1 j) = E (f 0 i) (f 1 j) := by
        by_cases hs0 : s = 0
        · subst hs0; rfl
        · exact (O.twin_prop_general (by omega : 1 < P) hs (by omega : 0 < P) hs1 (by omega)
            (O.f_mem 1 hj) hi).1
      exact h1.trans h2

/-- Universal cross-block bridges for EVERY pair of distinct blocks `s ≠ t` (`s, t < P`). -/
lemma cross_bridges_all (O : BalancedOffsetOrbit q P m k r₀ E V B f)
    {s t : ℕ} (hs : s < P) (ht : t < P) (hne : s ≠ t) :
    E (f s (m - 1)) (f t r₀) = true ∧ E (f s (prefM m r₀)) (f t 0) = true := by
  obtain ⟨_, hM1, hrM, hMm, hM_eq, _⟩ := O.prefM_props
  have hP := O.hP
  constructor
  · rw [O.core_SP_symmetry hs ht hne (by omega) (by omega)]
    exact O.bridge_out 0
  · have h10 : E (f 1 (prefM m r₀)) (f 0 0) = true := by
      rw [← hM_eq]; exact O.bridge_in 0
    rw [O.core_SP_symmetry hs ht hne hMm (by omega)]
    rw [← O.core_SP_symmetry (by omega : 1 < P) (by omega : 0 < P) (by omega) hMm (by omega)]
    exact h10

private lemma block_walk (O : BalancedOffsetOrbit q P m k r₀ E V B f) (t : ℕ) {a b : ℕ}
    (hab : a ≤ b) (hb : b < m) : Walk E V (f t a) (f t b) (b - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  clear hab
  induction d with
  | zero => simp only [Nat.add_zero]; exact .refl _
  | succ d ih =>
    have hstep : Walk E V (f t (a + d)) (f t (a + d + 1)) 1 :=
      .step (O.f_mem_V t (by omega))
        (((O.chain t).edge (a + d) ((O.card t).symm ▸ (by omega)) (a + d + 1)
          ((O.card t).symm ▸ (by omega))).mpr rfl) (.refl _)
    have := walk_trans (ih (by omega)) hstep
    simpa [Nat.add_assoc] using this

/-- **All-Odd-`q` Prefix Cross-Arc Exclusion:**
for EVERY `i < M := m - 1 - r₀`, EVERY `s ≠ t < P`, and EVERY `j < m`,
there is NO cross-block arc `f s i → f t j`!
(Proved by a 2-block cycle for `j ≤ M` and a 3-block cycle for `j > M` — ZERO case split on `r₀`!) -/
theorem no_cross_arc_prefix (O : BalancedOffsetOrbit q P m k r₀ E V B f) (free : QFree E V q)
    {s t i j : ℕ} (hs : s < P) (ht : t < P) (hne : s ≠ t)
    (hi : i < prefM m r₀) (hj : j < m) :
    E (f s i) (f t j) = false := by
  obtain ⟨hqM, hM1, hrM, hMm, _, _⟩ := O.prefM_props
  let M := prefM m r₀
  change i < M at hi
  apply Bool.eq_false_iff.mpr
  intro harc
  by_cases hjM : j ≤ M
  · -- 2-block cycle: f s i → f t j →* f t M → f s 0 →* f s i
    have hbr := (O.cross_bridges_all ht hs hne.symm).2
    have w1 : Walk E V (f t j) (f t M) (M - j) := O.block_walk t hjM hMm
    have w2 : Walk E V (f s 0) (f s i) i := by
      simpa only [Nat.sub_zero] using O.block_walk s (Nat.zero_le i) (by omega)
    have cyc : Walk E V (f s i) (f s i) (1 + (M - j) + 1 + i) := by
      have wA : Walk E V (f s i) (f t M) (1 + (M - j)) := by
        simpa [Nat.add_comm] using Walk.step (O.f_mem_V t hj) harc w1
      have wB : Walk E V (f t M) (f s i) (1 + i) := by
        simpa [Nat.add_comm] using Walk.step (O.f_mem_V s (by omega)) hbr w2
      have := walk_trans wA wB
      simpa [Nat.add_assoc] using this
    exact free (f s i) (1 + (M - j) + 1 + i) (by omega) (by omega) cyc
  · -- 3-block cycle: f s i → f t j →* f t (m-1) → f u r₀ →* f u M → f s 0 →* f s i
    obtain ⟨u, hu, hus, hut⟩ := exists_third_block O.hP hs ht
    have hbr_tu := (O.cross_bridges_all ht hu hut.symm).1
    have hbr_us := (O.cross_bridges_all hu hs hus).2
    have w1 : Walk E V (f t j) (f t (m - 1)) (m - 1 - j) := O.block_walk t (by omega) (by omega)
    have w2 : Walk E V (f u r₀) (f u M) (M - r₀) := O.block_walk u hrM hMm
    have w3 : Walk E V (f s 0) (f s i) i := by
      simpa only [Nat.sub_zero] using O.block_walk s (Nat.zero_le i) (by omega)
    have wA : Walk E V (f s i) (f t (m - 1)) (1 + (m - 1 - j)) := by
      simpa [Nat.add_comm] using Walk.step (O.f_mem_V t hj) harc w1
    have wB : Walk E V (f t (m - 1)) (f u M) (1 + (M - r₀)) := by
      simpa [Nat.add_comm] using Walk.step (O.f_mem_V u (by omega)) hbr_tu w2
    have wC : Walk E V (f u M) (f s i) (1 + i) := by
      simpa [Nat.add_comm] using Walk.step (O.f_mem_V s (by omega)) hbr_us w3
    have cyc := walk_trans (walk_trans wA wB) wC
    have hlen : 1 + (m - 1 - j) + (1 + (M - r₀)) + (1 + i) ≤ q := by
      dsimp only [M, prefM] at *; omega
    exact free (f s i) _ (by omega) hlen cyc

/-! #### `S_P`-Symmetrization & All-Odd-`q` Heavy Exterior Mass Pigeonhole -/

private lemma sum_block (O : BalancedOffsetOrbit q P m k r₀ E V B f) (t : ℕ) (φ : ℕ → ℚ) :
    ∑ u ∈ B t, φ u = ∑ i ∈ range m, φ (f t i) := by
  have hc := O.chain t
  have hcard := O.card t
  conv_lhs => rw [← hc.span, hcard]
  exact sum_image (fun i hi j hj heq => hc.injective (hcard.symm ▸ hi) (hcard.symm ▸ hj) heq)

private lemma sum_core (O : BalancedOffsetOrbit q P m k r₀ E V B f) (φ : ℕ → ℚ) :
    ∑ u ∈ Core P B, φ u = ∑ t ∈ range P, ∑ i ∈ range m, φ (f t i) := by
  unfold Core
  rw [sum_biUnion (fun s hs t ht hne => O.disj s (mem_range.mp hs) t (mem_range.mp ht) hne)]
  exact sum_congr rfl fun t _ => O.sum_block t φ

private lemma sum_V_split (O : BalancedOffsetOrbit q P m k r₀ E V B f) (φ : ℕ → ℚ) :
    ∑ u ∈ V, φ u = (∑ t ∈ range P, ∑ i ∈ range m, φ (f t i)) + ∑ u ∈ Ext V P B, φ u := by
  conv_lhs => rw [← O.cover_V]
  rw [sum_union disj_core_ext, O.sum_core]

/-- Symmetrize any weighting `w` across all `P` blocks, scaling `Ext V P B` by `P`. -/
noncomputable def symWeight (O : BalancedOffsetOrbit q P m k r₀ E V B f) (w : ℕ → ℚ) (u : ℕ) : ℚ :=
  open Classical in
  if hC : u ∈ Core P B then
    let t := (mem_biUnion.mp hC).choose
    let htB := (mem_biUnion.mp hC).choose_spec.2
    let i := ((O.chain t).index htB).choose
    ∑ s ∈ range P, w (f s i)
  else
    (P : ℚ) * w u

lemma symWeight_f (O : BalancedOffsetOrbit q P m k r₀ E V B f) (w : ℕ → ℚ)
    {t i : ℕ} (ht : t < P) (hi : i < m) :
    O.symWeight w (f t i) = ∑ s ∈ range P, w (f s i) := by
  classical
  have hC : f t i ∈ Core P B := O.f_mem_core ht hi
  simp only [symWeight, dite_eq_left hC]
  set t' := (mem_biUnion.mp hC).choose
  have ht'spec := (mem_biUnion.mp hC).choose_spec
  have ht'_lt : t' < P := mem_range.mp ht'spec.1
  have ht'_mem : f t i ∈ B t' := ht'spec.2
  have ht_eq : t' = t := by
    by_contra hne
    exact disjoint_left.mp (O.disj t' ht'_lt t ht hne) ht'_mem (O.f_mem t hi)
  have hidx := ((O.chain t').index ht'_mem).choose_spec
  have hi_eq : ((O.chain t').index ht'_mem).choose = i := by
    have hmem1 : ((O.chain t').index ht'_mem).choose < (B t').card := hidx.1
    have hfeq : f t' ((O.chain t').index ht'_mem).choose = f t' i := by rw [hidx.2, ht_eq]
    exact (O.chain t').injective (mem_coe.mpr (mem_range.mpr hmem1))
      (mem_coe.mpr (mem_range.mpr ((O.card t').symm ▸ hi))) hfeq
  rw [hi_eq]

lemma symWeight_ext (O : BalancedOffsetOrbit q P m k r₀ E V B f) (w : ℕ → ℚ)
    {u : ℕ} (hu : u ∈ Ext V P B) :
    O.symWeight w u = (P : ℚ) * w u := by
  classical
  have hnotC : u ∉ Core P B := (mem_sdiff.mp hu).2
  simp only [symWeight, dite_eq_right hnotC]

lemma symWeight_pos (O : BalancedOffsetOrbit q P m k r₀ E V B f) {w : ℕ → ℚ}
    (hw : ∀ u ∈ V, 0 < w u) : ∀ u ∈ V, 0 < O.symWeight w u := by
  intro u hu
  rw [← O.cover_V] at hu
  rcases mem_union.mp hu with hC | hW
  · obtain ⟨t, ht, huB⟩ := mem_biUnion.mp hC
    obtain ⟨i, hi, rfl⟩ := (O.chain t).index huB
    rw [O.card t] at hi
    rw [O.symWeight_f w (mem_range.mp ht) hi]
    exact sum_pos (fun s _ => hw (f s i) (O.f_mem_V s hi))
      ⟨0, mem_range.mpr (by have := O.hP; omega)⟩
  · rw [O.symWeight_ext w hW]
    exact mul_pos (by exact_mod_cast (show 0 < P by have := O.hP; omega)) (hw u (ext_sub_V hW))

lemma symWeight_mass (O : BalancedOffsetOrbit q P m k r₀ E V B f) (w : ℕ → ℚ) :
    mass V (O.symWeight w) = (P : ℚ) * mass V w := by
  simp only [mass, O.sum_V_split]
  have hCore : ∑ t ∈ range P, ∑ i ∈ range m, O.symWeight w (f t i) =
      (P : ℚ) * ∑ t ∈ range P, ∑ i ∈ range m, w (f t i) := by
    calc ∑ t ∈ range P, ∑ i ∈ range m, O.symWeight w (f t i)
        = ∑ _t ∈ range P, ∑ i ∈ range m, ∑ s ∈ range P, w (f s i) :=
          sum_congr rfl fun t ht => sum_congr rfl fun i hi =>
            O.symWeight_f w (mem_range.mp ht) (mem_range.mp hi)
      _ = (P : ℚ) * ∑ i ∈ range m, ∑ s ∈ range P, w (f s i) := by
          simp only [sum_const, card_range, nsmul_eq_mul]
      _ = (P : ℚ) * ∑ s ∈ range P, ∑ i ∈ range m, w (f s i) := by rw [sum_comm]
  have hExt : ∑ u ∈ Ext V P B, O.symWeight w u = (P : ℚ) * ∑ u ∈ Ext V P B, w u := by
    rw [mul_sum]
    exact sum_congr rfl fun u hu => O.symWeight_ext w hu
  rw [hCore, hExt, mul_add]

lemma symWeight_row_strict (O : BalancedOffsetOrbit q P m k r₀ E V B f) {w : ℕ → ℚ}
    (hstrict : ∀ u ∈ V, mass V w < WeightedSD.row q E V w u) :
    ∀ u ∈ V, mass V (O.symWeight w) < WeightedSD.row q E V (O.symWeight w) u := by
  have hP0 : (0 : ℚ) < (P : ℚ) := by exact_mod_cast (show 0 < P by have := O.hP; omega)
  intro u hu
  rw [O.symWeight_mass]
  rw [← O.cover_V] at hu
  rcases mem_union.mp hu with hC | hW
  · obtain ⟨t, ht, huB⟩ := mem_biUnion.mp hC
    have ht' : t < P := mem_range.mp ht
    obtain ⟨i, hi, rfl⟩ := (O.chain t).index huB
    rw [O.card t] at hi
    -- Show row(f t i, symWeight w) = ∑ s ∈ range P, row(f s i, w)
    have hrow_eq : WeightedSD.row q E V (O.symWeight w) (f t i) =
        ∑ s ∈ range P, WeightedSD.row q E V w (f s i) := by
      rw [WeightedSD.row, outW, O.sum_V_split, O.symWeight_f w ht' hi]
      have hRHS_expand : ∑ s ∈ range P, WeightedSD.row q E V w (f s i) =
          (∑ s ∈ range P, w (f s i)) + (q : ℚ) *
            ((∑ s ∈ range P, ∑ r ∈ range P, ∑ j ∈ range m,
                (if E (f s i) (f r j) = true then w (f r j) else 0)) +
              ∑ s ∈ range P, ∑ v ∈ Ext V P B, (if E (f s i) v = true then w v else 0)) := by
        simp only [WeightedSD.row, outW, O.sum_V_split, sum_add_distrib, ← mul_sum]
      rw [hRHS_expand]
      congr 1
      congr 1
      -- Split Core + Ext sums
      have hExt_eq : ∑ v ∈ Ext V P B, (if E (f t i) v = true then O.symWeight w v else 0) =
          ∑ s ∈ range P, ∑ v ∈ Ext V P B, (if E (f s i) v = true then w v else 0) := by
        calc ∑ v ∈ Ext V P B, (if E (f t i) v = true then O.symWeight w v else 0)
            = ∑ v ∈ Ext V P B, (P : ℚ) * (if E (f 0 i) v = true then w v else 0) :=
              sum_congr rfl fun v hv => by
                rw [(O.ext_contacts_eq hv hi t).1, O.symWeight_ext w hv]
                split_ifs <;> ring
          _ = (P : ℚ) * ∑ v ∈ Ext V P B, (if E (f 0 i) v = true then w v else 0) := by
              rw [← mul_sum]
          _ = ∑ _s ∈ range P, ∑ v ∈ Ext V P B, (if E (f 0 i) v = true then w v else 0) := by
              simp only [sum_const, card_range, nsmul_eq_mul]
          _ = ∑ s ∈ range P, ∑ v ∈ Ext V P B, (if E (f s i) v = true then w v else 0) :=
              sum_congr rfl fun s _ => sum_congr rfl fun v hv => by
                rw [(O.ext_contacts_eq hv hi s).1]
      have hCore_eq : ∑ r ∈ range P, ∑ j ∈ range m,
            (if E (f t i) (f r j) = true then O.symWeight w (f r j) else 0) =
          ∑ s ∈ range P, ∑ r ∈ range P, ∑ j ∈ range m,
            (if E (f s i) (f r j) = true then w (f r j) else 0) := by
        -- Swap j outside on both sides and compare per j < m!
        rw [sum_comm]
        have hRHS : ∑ s ∈ range P, ∑ r ∈ range P, ∑ j ∈ range m,
              (if E (f s i) (f r j) = true then w (f r j) else 0) =
            ∑ j ∈ range m, ∑ s ∈ range P, ∑ r ∈ range P,
              (if E (f s i) (f r j) = true then w (f r j) else 0) := by
          trans ∑ s ∈ range P, ∑ j ∈ range m, ∑ r ∈ range P,
              (if E (f s i) (f r j) = true then w (f r j) else 0)
          · exact sum_congr rfl fun s _ => sum_comm
          · exact sum_comm
        rw [hRHS]
        apply sum_congr rfl
        intro j hj
        have hj' : j < m := mem_range.mp hj
        have hsame_diag : ∀ r < P, E (f r i) (f r j) = E (f t i) (f t j) := by
          intro r _
          by_cases heq : j = i + 1
          · rw [((O.chain r).edge i ((O.card r).symm ▸ hi) j ((O.card r).symm ▸ hj')).mpr heq,
                ((O.chain t).edge i ((O.card t).symm ▸ hi) j ((O.card t).symm ▸ hj')).mpr heq]
          · have h1 : E (f r i) (f r j) = false := Bool.eq_false_iff.mpr fun h =>
              heq (((O.chain r).edge i ((O.card r).symm ▸ hi) j ((O.card r).symm ▸ hj')).mp h)
            have h2 : E (f t i) (f t j) = false := Bool.eq_false_iff.mpr fun h =>
              heq (((O.chain t).edge i ((O.card t).symm ▸ hi) j ((O.card t).symm ▸ hj')).mp h)
            rw [h1, h2]
        have hLHS_j : ∑ r ∈ range P, (if E (f t i) (f r j) = true then O.symWeight w (f r j) else 0) =
            (∑ r ∈ range P, (if E (f t i) (f r j) = true then (1 : ℚ) else 0)) *
              (∑ s ∈ range P, w (f s j)) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro r hr
          rw [O.symWeight_f w (mem_range.mp hr) hj']
          split_ifs <;> ring
        have hRHS_j : ∑ s ∈ range P, ∑ r ∈ range P, (if E (f s i) (f r j) = true then w (f r j) else 0) =
            (∑ r ∈ range P, (if E (f t i) (f r j) = true then (1 : ℚ) else 0)) *
              (∑ r ∈ range P, w (f r j)) := by
          rw [sum_comm, mul_sum]
          apply sum_congr rfl
          intro r hr
          have hr' : r < P := mem_range.mp hr
          have hcnt : ∑ s ∈ range P, (if E (f s i) (f r j) = true then (1 : ℚ) else 0) =
              ∑ r' ∈ range P, (if E (f t i) (f r' j) = true then (1 : ℚ) else 0) := by
            rw [← add_sum_erase _ _ hr, ← add_sum_erase _ _ ht]
            rw [hsame_diag r hr']
            congr 1
            have hL : ∑ s ∈ (range P).erase r, (if E (f s i) (f r j) = true then (1 : ℚ) else 0) =
                ∑ _s ∈ (range P).erase r, (if E (f 0 i) (f 1 j) = true then (1 : ℚ) else 0) :=
              sum_congr rfl fun s hs => by
                rw [O.core_SP_symmetry (mem_range.mp (mem_erase.mp hs).2) hr' (mem_erase.mp hs).1 hi hj']
            have hR : ∑ r' ∈ (range P).erase t, (if E (f t i) (f r' j) = true then (1 : ℚ) else 0) =
                ∑ _r' ∈ (range P).erase t, (if E (f 0 i) (f 1 j) = true then (1 : ℚ) else 0) :=
              sum_congr rfl fun r' hr'm => by
                rw [O.core_SP_symmetry ht' (mem_range.mp (mem_erase.mp hr'm).2) (mem_erase.mp hr'm).1.symm hi hj']
            rw [hL, hR, sum_const, sum_const, card_erase_of_mem hr, card_erase_of_mem ht]
          calc ∑ s ∈ range P, (if E (f s i) (f r j) = true then w (f r j) else 0)
              = (∑ s ∈ range P, (if E (f s i) (f r j) = true then (1 : ℚ) else 0)) * w (f r j) := by
                rw [sum_mul]; exact sum_congr rfl fun s _ => by split_ifs <;> ring
            _ = (∑ r' ∈ range P, (if E (f t i) (f r' j) = true then (1 : ℚ) else 0)) * w (f r j) := by
                rw [hcnt]
        rw [hLHS_j, hRHS_j]
      rw [hCore_eq, hExt_eq]
    rw [hrow_eq]
    calc (P : ℚ) * mass V w
        = ∑ _s ∈ range P, mass V w := by simp only [sum_const, card_range, nsmul_eq_mul]
      _ < ∑ s ∈ range P, WeightedSD.row q E V w (f s i) :=
          sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (by have := O.hP; omega)⟩
            fun s _ => hstrict (f s i) (O.f_mem_V s hi)
  · -- Exterior vertex u ∈ Ext V P B
    have huV : u ∈ V := ext_sub_V hW
    have hrow_eq : WeightedSD.row q E V (O.symWeight w) u = (P : ℚ) * WeightedSD.row q E V w u := by
      simp only [WeightedSD.row, outW, O.sum_V_split, O.symWeight_ext w hW]
      have hCore_u : ∑ t ∈ range P, ∑ i ∈ range m,
            (if E u (f t i) = true then O.symWeight w (f t i) else 0) =
          (P : ℚ) * ∑ t ∈ range P, ∑ i ∈ range m,
            (if E u (f t i) = true then w (f t i) else 0) := by
        calc ∑ t ∈ range P, ∑ i ∈ range m, (if E u (f t i) = true then O.symWeight w (f t i) else 0)
            = ∑ _t ∈ range P, ∑ i ∈ range m, (if E u (f 0 i) = true then ∑ s ∈ range P, w (f s i) else 0) :=
              sum_congr rfl fun t ht => sum_congr rfl fun i hi => by
                rw [(O.ext_contacts_eq hW (mem_range.mp hi) t).2,
                    O.symWeight_f w (mem_range.mp ht) (mem_range.mp hi)]
          _ = (P : ℚ) * ∑ i ∈ range m, (if E u (f 0 i) = true then ∑ s ∈ range P, w (f s i) else 0) := by
              simp only [sum_const, card_range, nsmul_eq_mul]
          _ = (P : ℚ) * ∑ i ∈ range m, ∑ s ∈ range P, (if E u (f s i) = true then w (f s i) else 0) := by
              congr 1; apply sum_congr rfl; intro i hi
              by_cases h0 : E u (f 0 i) = true
              · simp only [h0, ↓reduceIte]
                exact sum_congr rfl fun s _ => by rw [(O.ext_contacts_eq hW (mem_range.mp hi) s).2, ite_eq_left h0]
              · rw [ite_eq_right h0]
                exact (sum_eq_zero fun s _ => by rw [(O.ext_contacts_eq hW (mem_range.mp hi) s).2, ite_eq_right h0]).symm
          _ = (P : ℚ) * ∑ s ∈ range P, ∑ i ∈ range m, (if E u (f s i) = true then w (f s i) else 0) := by
              rw [sum_comm]
      have hExt_u : ∑ v ∈ Ext V P B, (if E u v = true then O.symWeight w v else 0) =
          (P : ℚ) * ∑ v ∈ Ext V P B, (if E u v = true then w v else 0) := by
        rw [mul_sum]
        exact sum_congr rfl fun v hv => by rw [O.symWeight_ext w hv]; split_ifs <;> ring
      rw [hCore_u, hExt_u]
      ring
    rw [hrow_eq]
    exact mul_lt_mul_of_pos_left (hstrict u huV) hP0

/-- **All-Odd-`q` Heavy Exterior Mass Pigeonhole on `BalancedOffsetOrbit`:**
for EVERY odd `q = 2(m - r₀) - 1`, EVERY `P ≥ 3`, EVERY `r₀ ≥ 0`, and EVERY block-symmetric
positive strict row weighting `w` on `V`, there exists `i < M := m - 1 - r₀` with
`mass (Ext V P B) w < q * mass (outN E (Ext V P B) (f 0 i)) w`! -/
theorem exists_heavy_offset_outW (O : BalancedOffsetOrbit q P m k r₀ E V B f) (free : QFree E V q)
    {w : ℕ → ℚ}
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hpos : ∀ u ∈ V, 0 < w u)
    (hstrict : ∀ u ∈ V, mass V w < WeightedSD.row q E V w u) :
    ∃ i < prefM m r₀, mass (Ext V P B) w < (q : ℚ) * mass (outN E (Ext V P B) (f 0 i)) w := by
  obtain ⟨hqM, hM1, _, hMm, _, _⟩ := O.prefM_props
  let M := prefM m r₀
  let W := Ext V P B
  let a : ℕ → ℚ := fun i => w (f 0 i)
  have hP3 : 3 ≤ P := O.hP
  have ha_pos : ∀ i < m, 0 < a i := fun i hi => hpos (f 0 i) (O.f_mem_V 0 hi)
  have hmassV : mass V w = (P : ℚ) * (∑ j ∈ range m, a j) + mass W w := by
    simp only [mass, O.sum_V_split, W]
    congr 1
    calc ∑ t ∈ range P, ∑ j ∈ range m, w (f t j)
        = ∑ _t ∈ range P, ∑ j ∈ range m, a j :=
          sum_congr rfl fun t ht => sum_congr rfl fun j hj =>
            hsym t (mem_range.mp ht) j (mem_range.mp hj)
      _ = (P : ℚ) * ∑ j ∈ range m, a j := by simp only [sum_const, card_range, nsmul_eq_mul]
  -- Exact row formula for f 0 i (i < M): no cross-block arcs leave f 0 i!
  have hrow_i : ∀ i < M,
      (P : ℚ) * (∑ j ∈ range m, a j) - a i - (q : ℚ) * a (i + 1) <
        (q : ℚ) * mass (outN E W (f 0 i)) w - mass W w := by
    intro i hi
    have hi_m : i < m := by omega
    have hi1_m : i + 1 < m := by omega
    have hstr := hstrict (f 0 i) (O.f_mem_V 0 hi_m)
    rw [WeightedSD.row, outW, O.sum_V_split, hmassV] at hstr
    -- Core out-weight from f 0 i is ONLY a (i + 1)!
    have hCore_out : ∑ t ∈ range P, ∑ j ∈ range m,
          (if E (f 0 i) (f t j) = true then w (f t j) else 0) = a (i + 1) := by
      rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < P))]
      have hother : ∑ t ∈ (range P).erase 0, ∑ j ∈ range m,
            (if E (f 0 i) (f t j) = true then w (f t j) else 0) = 0 :=
        sum_eq_zero fun t ht => sum_eq_zero fun j hj => by
          have hno := O.no_cross_arc_prefix free (by omega : 0 < P)
            (mem_range.mp (mem_erase.mp ht).2) (mem_erase.mp ht).1.symm hi (mem_range.mp hj)
          simp [hno]
      rw [hother, add_zero]
      rw [← add_sum_erase _ _ (mem_range.mpr hi1_m)]
      have hself : E (f 0 i) (f 0 (i + 1)) = true :=
        ((O.chain 0).edge i ((O.card 0).symm ▸ hi_m) (i + 1) ((O.card 0).symm ▸ hi1_m)).mpr rfl
      have hrest : ∑ j ∈ (range m).erase (i + 1),
            (if E (f 0 i) (f 0 j) = true then w (f 0 j) else 0) = 0 :=
        sum_eq_zero fun j hj => by
          have hj_m : j < m := mem_range.mp (mem_erase.mp hj).2
          have hj_ne : j ≠ i + 1 := (mem_erase.mp hj).1
          have hfalse : E (f 0 i) (f 0 j) = false := Bool.eq_false_iff.mpr fun h =>
            hj_ne (((O.chain 0).edge i ((O.card 0).symm ▸ hi_m) j ((O.card 0).symm ▸ hj_m)).mp h)
          simp [hfalse]
      rw [ite_eq_left hself, hrest, add_zero]
    have hW_out : ∑ u ∈ Ext V P B, (if E (f 0 i) u = true then w u else 0) =
        mass (outN E W (f 0 i)) w := by
      rw [← outW_eq_mass]; rfl
    rw [hCore_out, hW_out] at hstr
    change (P : ℚ) * (∑ j ∈ range m, a j) + mass W w <
      a i + (q : ℚ) * (a (i + 1) + mass (outN E W (f 0 i)) w) at hstr
    linarith only [hstr]
  -- Sum over i ∈ range M!
  have hsum_strict : ∑ i ∈ range M, ((P : ℚ) * (∑ j ∈ range m, a j) - a i - (q : ℚ) * a (i + 1)) <
      ∑ i ∈ range M, ((q : ℚ) * mass (outN E W (f 0 i)) w - mass W w) :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (by omega)⟩ fun i hi => hrow_i i (mem_range.mp hi)
  -- Show the LHS sum is ≥ 0!
  have hLHS_nonneg : 0 ≤ ∑ i ∈ range M, ((P : ℚ) * (∑ j ∈ range m, a j) - a i - (q : ℚ) * a (i + 1)) := by
    have hsplit_sum : ∑ i ∈ range M, ((P : ℚ) * (∑ j ∈ range m, a j) - a i - (q : ℚ) * a (i + 1)) =
        (M : ℚ) * (P : ℚ) * (∑ j ∈ range m, a j) - (∑ i ∈ range M, a i) -
          (q : ℚ) * (∑ i ∈ range M, a (i + 1)) := by
      simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, mul_assoc]
    rw [hsplit_sum]
    -- Compare ∑_{i < M} a i + q * ∑_{i < M} a (i + 1) ≤ (M * P) * ∑_{j < m} a j termwise!
    have hshift : ∑ i ∈ range M, a (i + 1) = (∑ j ∈ range (M + 1), a j) - a 0 := by
      rw [sum_range_succ']
      ring
    have hsplitM : ∑ j ∈ range (M + 1), a j = (∑ i ∈ range M, a i) + a M := sum_range_succ a M
    have hsub_le : ∑ j ∈ range (M + 1), a j ≤ ∑ j ∈ range m, a j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega : M + 1 ≤ m))
        fun j hj _ => (ha_pos j (mem_range.mp hj)).le
    have hM_split0 : ∑ i ∈ range M, a i = a 0 + ∑ i ∈ (range M).erase 0, a i :=
      (add_sum_erase (range M) a (mem_range.mpr (by omega : 0 < M))).symm
    have hsum_core_split : ∑ j ∈ range (M + 1), a j =
        a 0 + (∑ i ∈ (range M).erase 0, a i) + a M := by
      rw [hsplitM, hM_split0]
    have hMP_q : (q : ℚ) ≤ (M : ℚ) * (P : ℚ) := by
      have hnat : q ≤ M * P := by
        have h3M : 3 * M ≤ M * P := by
          rw [Nat.mul_comm 3 M]; exact Nat.mul_le_mul_left M hP3
        omega
      exact_mod_cast hnat
    have hMP_1 : (1 : ℚ) ≤ (M : ℚ) * (P : ℚ) := by
      have hnat : 1 ≤ M * P := by
        have h3M : 3 * M ≤ M * P := by
          rw [Nat.mul_comm 3 M]; exact Nat.mul_le_mul_left M hP3
        omega
      exact_mod_cast hnat
    have hmid_bound : ((q : ℚ) + 1) * (∑ i ∈ (range M).erase 0, a i) ≤
        (M : ℚ) * (P : ℚ) * (∑ i ∈ (range M).erase 0, a i) := by
      by_cases hM1_eq : M = 1
      · have hemp : (range M).erase 0 = ∅ := by rw [hM1_eq]; decide
        simp [hemp]
      · have hnat : q + 1 ≤ M * P := by
          have h3M : 3 * M ≤ M * P := by
            rw [Nat.mul_comm 3 M]; exact Nat.mul_le_mul_left M hP3
          omega
        have hrat : (q : ℚ) + 1 ≤ (M : ℚ) * (P : ℚ) := by exact_mod_cast hnat
        have hnn : 0 ≤ ∑ i ∈ (range M).erase 0, a i :=
          sum_nonneg fun i hi => (ha_pos i (by have := mem_range.mp (mem_erase.mp hi).2; omega)).le
        exact mul_le_mul_of_nonneg_right hrat hnn
    have hMP_nn : (0 : ℚ) ≤ (M : ℚ) * (P : ℚ) := by positivity
    have hstep1 : (M : ℚ) * (P : ℚ) * (∑ j ∈ range (M + 1), a j) ≤
        (M : ℚ) * (P : ℚ) * (∑ j ∈ range m, a j) :=
      mul_le_mul_of_nonneg_left hsub_le hMP_nn
    have ha0_nn : 0 ≤ a 0 := (ha_pos 0 (by omega)).le
    have haM_nn : 0 ≤ a M := (ha_pos M hMm).le
    have hc0 : a 0 ≤ (M : ℚ) * (P : ℚ) * a 0 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hMP_1 ha0_nn
    have hcM : (q : ℚ) * a M ≤ (M : ℚ) * (P : ℚ) * a M :=
      mul_le_mul_of_nonneg_right hMP_q haM_nn
    set S_mid : ℚ := ∑ i ∈ (range M).erase 0, a i
    have hexp : (M : ℚ) * (P : ℚ) * (a 0 + S_mid + a M) =
        (M : ℚ) * (P : ℚ) * a 0 + (M : ℚ) * (P : ℚ) * S_mid + (M : ℚ) * (P : ℚ) * a M := by ring
    have hmid_exp : ((q : ℚ) + 1) * S_mid = (q : ℚ) * S_mid + S_mid := by ring
    have hq_exp : (q : ℚ) * (a 0 + S_mid + a M - a 0) = (q : ℚ) * S_mid + (q : ℚ) * a M := by ring
    rw [hsum_core_split] at hstep1
    rw [hshift, hsum_core_split, hM_split0, hq_exp]
    linarith only [hstep1, hexp, hmid_exp, hc0, hmid_bound, hcM]
  have hRHS_pos : 0 < ∑ i ∈ range M, ((q : ℚ) * mass (outN E W (f 0 i)) w - mass W w) :=
    lt_of_le_of_lt hLHS_nonneg hsum_strict
  by_contra hnone
  push Not at hnone
  have hle : ∑ i ∈ range M, ((q : ℚ) * mass (outN E W (f 0 i)) w - mass W w) ≤ 0 :=
    sum_nonpos fun i hi => sub_nonpos.mpr (hnone i (mem_range.mp hi))
  linarith only [hRHS_pos, hle]

/-! #### Direct All-Odd-`q` `ForwardMerge.NativeMergePays` Exits, Module Kill & Non-Uniform Exit Criticality -/

/-- **All-Odd-`q` Direct `ForwardMerge.NativeMergePays` Trigger on `BalancedOffsetOrbit`:**
whenever every `outN E W (f 0 i)` (`i < M := m - 1 - r₀`) stays in `interior E V W (q - 1)`,
`¬SmallRow q E V` directly fires `ForwardMerge.NativeMergePays q D V` on `U = W`. -/
theorem offset_native_merge_of_safe_outW (O : BalancedOffsetOrbit q P m k r₀ E V B f)
    {D : CH.Digraph} (hsub : ∀ u v, E u v = true → D u v = true)
    (free : QFree E V q) (small : SmallerSmallRow q V.card) (bad : ¬SmallRow q E V)
    (hsafe : ∀ i < prefM m r₀, outN E (Ext V P B) (f 0 i) ⊆ interior E V (Ext V P B) (q - 1)) :
    NativeMergePays q D V := by
  let W := Ext V P B
  obtain ⟨x, xnn, _, xstrict⟩ := strict_witness_of_not_smallRow bad
  have xpos := strict_positive_of_proper_smallRow (fun S ss ne => small.induced free S ss ne)
    x xnn xstrict
  let w := O.symWeight x
  have wpos : ∀ u ∈ V, 0 < w u := O.symWeight_pos xpos
  have wstrict : ∀ u ∈ V, mass V w < WeightedSD.row q E V w u := O.symWeight_row_strict xstrict
  have wsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i) := fun t ht i hi => by
    dsimp only [w]
    rw [O.symWeight_f x ht hi, O.symWeight_f x (by have := O.hP; omega) hi]
  obtain ⟨i, hi, hheavy⟩ := O.exists_heavy_offset_outW free wsym wpos wstrict
  have hWlive : W.Nonempty := nonempty_of_heavy hheavy
  have hsurv : outN E W (f 0 i) ⊆ rounds q E V w W (q - 1) :=
    (hsafe i hi).trans (FlatPeelReach.survives ext_sub_V (fun u hu => (wstrict u hu).le) (q - 1))
  have hmono : mass (outN E W (f 0 i)) w ≤ mass (rounds q E V w W (q - 1)) w :=
    mass_mono hsurv fun u hu => (wpos u (rounds_sub_V ext_sub_V w (q - 1) hu)).le
  have hbill : mass W w ≤ (q : ℚ) * mass (rounds q E V w W (q - 1)) w :=
    hheavy.le.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg q))
  exact ⟨E, hsub, Or.inl ⟨W, ext_sub_V, O.card_ext_add_one_lt, hWlive, w, wpos, wstrict, hbill⟩⟩

private lemma core_in_index (O : BalancedOffsetOrbit q P m k r₀ E V B f)
    {v p : ℕ} (hv : v ∈ Ext V P B) (hp : p ∈ V \ Ext V P B) (hvp : E v p = true) :
    ∃ t < P, ∃ j < m, p = f t j ∧ E v (f 0 j) = true := by
  have hpV := (mem_sdiff.mp hp).1
  have hpNotW := (mem_sdiff.mp hp).2
  rw [← O.cover_V] at hpV
  have hpC : p ∈ Core P B := (mem_union.mp hpV).resolve_right hpNotW
  obtain ⟨t, ht, hpB⟩ := mem_biUnion.mp hpC
  have ht' : t < P := mem_range.mp ht
  obtain ⟨j, hj, rfl⟩ := (O.chain t).index hpB
  rw [O.card t] at hj
  exact ⟨t, ht', j, hj, rfl, (O.ext_contacts_eq hv hj t).2.symm.trans hvp⟩

/-- **All-Odd-`q` Module Offset Orbit Kill (`NativeMergePays`):**
if every exit vertex `v ∈ W` has uniform exits to `B 0` (covering every module offset orbit
for ALL odd `q = 2(m - r₀) - 1`, ALL `P ≥ 3`, ALL `r₀ ≥ 0`!), then `¬SmallRow q E V` directly
triggers `ForwardMerge.NativeMergePays q D V` on `U = W`. -/
theorem offset_no_module_native_merge (O : BalancedOffsetOrbit q P m k r₀ E V B f)
    {D : CH.Digraph} (hsub : ∀ u v, E u v = true → D u v = true)
    (free : QFree E V q) (small : SmallerSmallRow q V.card) (bad : ¬SmallRow q E V)
    (hunif : ∀ v ∈ Ext V P B, (∃ j < m, E v (f 0 j) = true) → ∀ j < m, E v (f 0 j) = true) :
    NativeMergePays q D V := by
  apply O.offset_native_merge_of_safe_outW hsub free small bad
  intro i hi u hu
  obtain ⟨_, _, _, hMm, _, _⟩ := O.prefM_props
  obtain ⟨huW, hiu⟩ := mem_outN.mp hu
  refine mem_filter.mpr ⟨ext_sub_V huW, fun x hx => ?_⟩
  obtain ⟨_, l, hl, walk⟩ := mem_ball.mp hx
  by_contra hxW
  obtain ⟨l', hlt, v, hvW, p, hpVW, wW, hvp⟩ := first_exit_from_set walk huW hxW
  obtain ⟨_, _, j, hj, _, hvj⟩ := O.core_in_index hvW hpVW hvp
  have hvi : E v (f 0 i) = true := hunif v hvW ⟨j, hj, hvj⟩ i (by omega)
  have cyc : Walk E V (f 0 i) (f 0 i) (l' + 2) :=
    .step (ext_sub_V huW) hiu ((wW.mono ext_sub_V).snoc (O.f_mem_V 0 (by omega)) hvi)
  exact free (f 0 i) (l' + 2) (by omega) (by omega) cyc

/-- Computable Boolean subgraph deleting:
1. All `W`-to-`W` arcs entering non-uniform exit vertices (`∃ j < m, E v (f 0 j) = true` AND
   `∃ j < m, E v (f 0 j) = false`), AND
2. All mixed `W → Core` exit arcs `u → p` from prefix targets `u ∈ ⋃_{i < M} outN_W(f 0 i)`
   (note: for `r₀ = 0`, no such arc exists in `E`, so (2) is vacuous!). -/
def delOffsetNonUnif (m r₀ : ℕ) (E : CH.Digraph) (W : Finset ℕ) (f : ℕ → ℕ → ℕ) : CH.Digraph :=
  fun u v =>
    if u ∈ W ∧ v ∈ W ∧ (∃ j ∈ range m, E v (f 0 j) = true) ∧ (∃ j ∈ range m, E v (f 0 j) = false)
    then false
    else if u ∈ W ∧ v ∉ W ∧ (∃ i ∈ range (prefM m r₀), E (f 0 i) u = true)
    then false
    else E u v

private lemma delOffsetNonUnif_sub (m r₀ : ℕ) (E : CH.Digraph) (W : Finset ℕ) (f : ℕ → ℕ → ℕ) :
    ∀ u v, delOffsetNonUnif m r₀ E W f u v = true → E u v = true := by
  intro u v h
  unfold delOffsetNonUnif at h
  split_ifs at h
  exact h

/-- Deleting non-uniform exit `W`-arcs and mixed prefix-target exits preserves `BalancedOffsetOrbit`. -/
lemma delete_nonunif_preserves (O : BalancedOffsetOrbit q P m k r₀ E V B f) :
    BalancedOffsetOrbit q P m k r₀ (delOffsetNonUnif m r₀ E (Ext V P B) f) V B f := by
  have hnotW : ∀ t, ∀ u ∈ B t, u ∉ Ext V P B := by
    intro t u hu hW
    have hP0 : 0 < P := by have := O.hP; omega
    rw [← O.B_mod t] at hu
    exact (mem_sdiff.mp hW).2 (mem_biUnion.mpr ⟨t % P, mem_range.mpr (Nat.mod_lt t hP0), hu⟩)
  have hJ_of_notW_left : ∀ {u v}, u ∉ Ext V P B → delOffsetNonUnif m r₀ E (Ext V P B) f u v = E u v := fun hu => by
    unfold delOffsetNonUnif
    rw [ite_eq_right (fun h => hu h.1), ite_eq_right (fun h => hu h.1)]
  exact
    { hq := O.hq
      hP := O.hP
      hk := O.hk
      hkm := O.hkm
      hsum := O.hsum
      hbal := O.hbal
      B_per := O.B_per
      f_per := O.f_per
      sub := O.sub
      card := O.card
      chain := fun t =>
        { span := (O.chain t).span
          injective := (O.chain t).injective
          edge := fun i hi j hj => by
            rw [hJ_of_notW_left (hnotW t _ ((O.chain t).mem hi))]
            exact (O.chain t).edge i hi j hj }
      bridge_out := fun t => by
        have hm : 1 ≤ m := le_trans O.hk O.hkm
        rw [hJ_of_notW_left (hnotW t _ (O.f_mem t (by omega)))]
        exact O.bridge_out t
      bridge_in := fun t => by
        obtain ⟨_, _, _, hMm, hM_eq, _⟩ := O.prefM_props
        rw [hJ_of_notW_left (hnotW (t + 1) _ (O.f_mem (t + 1) (by omega)))]
        exact O.bridge_in t
      disj := O.disj
      twin := fun t z hz hnt hnt1 i hi => by
        constructor
        · rw [hJ_of_notW_left (hnotW t _ (O.f_mem t hi)),
              hJ_of_notW_left (hnotW (t + 1) _ (O.f_mem (t + 1) hi))]
          exact (O.twin t z hz hnt hnt1 i hi).1
        · by_cases hzW : z ∈ Ext V P B
          · have hf1 := hnotW t _ (O.f_mem t hi)
            have hf2 := hnotW (t + 1) _ (O.f_mem (t + 1) hi)
            by_cases hex : ∃ i' ∈ range (prefM m r₀), E (f 0 i') z = true
            · unfold delOffsetNonUnif
              rw [ite_eq_right (fun h => hf1 h.2.1), ite_eq_left ⟨hzW, hf1, hex⟩,
                  ite_eq_right (fun h => hf2 h.2.1), ite_eq_left ⟨hzW, hf2, hex⟩]
            · unfold delOffsetNonUnif
              rw [ite_eq_right (fun h => hf1 h.2.1), ite_eq_right (fun h => hex h.2.2),
                  ite_eq_right (fun h => hf2 h.2.1), ite_eq_right (fun h => hex h.2.2)]
              exact (O.twin t z hz hnt hnt1 i hi).2
          · rw [hJ_of_notW_left hzW, hJ_of_notW_left hzW]
            exact (O.twin t z hz hnt hnt1 i hi).2 }

/-- **All-Odd-`q` Non-Uniform Exit Criticality on `BalancedOffsetOrbit`:**
if `¬SmallRow q (delOffsetNonUnif m r₀ E W f) V`, then `ForwardMerge.NativeMergePays q D V` fires! -/
theorem offset_nonuniform_critical_native_merge (O : BalancedOffsetOrbit q P m k r₀ E V B f)
    {D : CH.Digraph} (hsub : ∀ u v, E u v = true → D u v = true)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (badJ : ¬SmallRow q (delOffsetNonUnif m r₀ E (Ext V P B) f) V) :
    NativeMergePays q D V := by
  let W := Ext V P B
  let J := delOffsetNonUnif m r₀ E W f
  have hJE : ∀ u v, J u v = true → E u v = true := delOffsetNonUnif_sub m r₀ E W f
  have hJD : ∀ u v, J u v = true → D u v = true := fun u v h => hsub u v (hJE u v h)
  have OJ : BalancedOffsetOrbit q P m k r₀ J V B f := O.delete_nonunif_preserves
  have freeJ : QFree J V q := qfree_sub hJE free
  obtain ⟨_, _, _, hMm, _, _⟩ := O.prefM_props
  apply OJ.offset_native_merge_of_safe_outW hJD freeJ small badJ
  intro i hi u hu
  obtain ⟨huW, hJiu⟩ := mem_outN.mp hu
  have hEiu : E (f 0 i) u = true := hJE _ _ hJiu
  refine mem_filter.mpr ⟨ext_sub_V huW, fun x hx => ?_⟩
  obtain ⟨_, l, hl, walkJ⟩ := mem_ball.mp hx
  by_contra hxW
  obtain ⟨l', hlt, v, hvW, p, hpVW, wW_J, hJvp⟩ := first_exit_from_set walkJ huW hxW
  have hpNotW : p ∉ W := (mem_sdiff.mp hpVW).2
  cases l' with
  | zero =>
    cases wW_J
    -- Direct exit u → p with u ∈ outN_W(f 0 i), i < M: deleted by branch 2 of delOffsetNonUnif!
    have hex : ∃ i' ∈ range (prefM m r₀), E (f 0 i') u = true := ⟨i, mem_range.mpr hi, hEiu⟩
    dsimp only [J, delOffsetNonUnif] at hJvp
    rw [ite_eq_right (fun h => hpNotW h.2.1), ite_eq_left ⟨huW, hpNotW, hex⟩] at hJvp
    exact Bool.noConfusion hJvp
  | succ l'' =>
    -- Peel last W-to-W arc y → v!
    obtain ⟨y, hyW, _, hJyv⟩ := peel_last_walk wW_J huW
    have hEvp : E v p = true := hJE v p hJvp
    obtain ⟨_, _, j, hj, _, hEvj⟩ := O.core_in_index hvW hpVW hEvp
    -- v cannot point to f 0 i (else cycle f 0 i → u →* v → f 0 i of length l'' + 3 ≤ q!)
    have hEvi : E v (f 0 i) = false := Bool.eq_false_iff.mpr fun h =>
      free (f 0 i) (l'' + 3) (by omega) (by omega)
        (.step (ext_sub_V huW) hEiu (((walk_sub_graph hJE wW_J).mono ext_sub_V).snoc (O.f_mem_V 0 (by omega)) h))
    have hexT : ∃ j' ∈ range m, E v (f 0 j') = true := ⟨j, mem_range.mpr hj, hEvj⟩
    have hexF : ∃ j' ∈ range m, E v (f 0 j') = false := ⟨i, mem_range.mpr (by omega), hEvi⟩
    dsimp only [J, delOffsetNonUnif] at hJyv
    rw [ite_eq_left ⟨hyW, hvW, hexT, hexF⟩] at hJyv
    exact Bool.noConfusion hJyv

/-- **All-Odd-`q` Unconditional `SmallRow` Without Non-Uniform Exits on `BalancedOffsetOrbit`:**
holds for ALL odd `q`, ALL `P ≥ 3`, ALL `r₀ ≥ 0`, with ZERO `U₁`-flatness and ZERO `Sat`! -/
theorem offset_smallRow_without_nonuniform_exits (O : BalancedOffsetOrbit q P m k r₀ E V B f)
    (free : QFree E V q) (small : SmallerSmallRow q V.card) :
    SmallRow q (delOffsetNonUnif m r₀ E (Ext V P B) f) V := by
  by_contra hbad
  exact ForwardMerge.no_native_merge (by have := O.hq; omega) free small
    (O.offset_nonuniform_critical_native_merge (fun _ _ h => h) free small hbad)

/-! #### Sharp `q = 3, m = 3, r₀ = 1` (`P ≥ 3`) Unconditional Ratio Squeeze -/

/-- **Sharp `q = 3, m = 3, r₀ = 1` (`P ≥ 3`) Primal Ratio Squeeze:**
even WITH optional `b_2 → b_0` cross arcs AND mixed `b_0 → w → b_2` vertices,
`outN E W (f 0 0) ⊆ interior E V (V \ L_0) 2` holds unconditionally, forcing
`(P - 1 : ℚ) * w (f 0 0) < 3 * w (f 0 1)` for EVERY block-symmetric positive strict row weighting!
(For `P = 3`: `2 a₀ < 3 a₁`; for `P ≥ 4`: `a₀ < a₁` strictly!) -/
theorem offset_q3_m3_r1_ratio_window (O : BalancedOffsetOrbit 3 P 3 1 1 E V B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ}
    (hsym : ∀ t < P, ∀ i < 3, w (f t i) = w (f 0 i))
    (hpos : ∀ u ∈ V, 0 < w u)
    (hstrict : ∀ u ∈ V, mass V w < WeightedSD.row 3 E V w u) :
    ((P : ℚ) - 1) * w (f 0 0) < 3 * w (f 0 1) := by
  have hP3 : 3 ≤ P := O.hP
  let W := Ext V P B
  let L0 : Finset ℕ := (range P).image (fun t => f t 0)
  let U : Finset ℕ := V \ L0
  have hL0_sub : L0 ⊆ V := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    exact O.f_mem_V t (by omega)
  have hL0_inj : Set.InjOn (fun t => f t 0) (range P) := by
    intro s hs t ht heq
    by_contra hne
    have hmem_t : f s 0 ∈ B t := by dsimp only at heq; rw [heq]; exact O.f_mem t (by decide)
    exact disjoint_left.mp (O.disj s (mem_range.mp hs) t (mem_range.mp ht) hne)
      (O.f_mem s (by decide)) hmem_t
  have hL0_card : L0.card = P := by
    rw [card_image_of_injOn hL0_inj, card_range]
  have hU_sub : U ⊆ V := sdiff_subset
  have hU_card : U.card + P = V.card := by
    have h := card_sdiff_add_card_eq_card hL0_sub
    rwa [hL0_card] at h
  have hU_room : U.card + 1 < V.card := by omega
  have hU_live : U.Nonempty := by
    refine ⟨f 0 1, mem_sdiff.mpr ⟨O.f_mem_V 0 (by omega), fun hmem => ?_⟩⟩
    obtain ⟨t, ht, heq⟩ := mem_image.mp hmem
    by_cases ht0 : t = 0
    · subst ht0
      have := (O.chain 0).injective (mem_coe.mpr (mem_range.mpr ((O.card 0).symm ▸ (by omega : 0 < 3))))
        (mem_coe.mpr (mem_range.mpr ((O.card 0).symm ▸ (by omega : 1 < 3)))) heq
      omega
    · exact disjoint_left.mp (O.disj t (mem_range.mp ht) 0 (by omega) ht0)
        (O.f_mem t (by omega)) (heq ▸ O.f_mem 0 (by omega))
  -- Key inclusion: outN E W (f 0 0) ⊆ interior E V U 2!
  have hsafe : outN E W (f 0 0) ⊆ interior E V U 2 := by
    intro u hu
    obtain ⟨huW, h0u⟩ := mem_outN.mp hu
    refine mem_filter.mpr ⟨ext_sub_V huW, fun x hx => ?_⟩
    obtain ⟨hxV, l, hl, walk⟩ := mem_ball.mp hx
    refine mem_sdiff.mpr ⟨hxV, fun hxL0 => ?_⟩
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hxL0
    have ht' : t < P := mem_range.mp ht
    cases walk with
    | refl =>
      exact (mem_sdiff.mp huW).2 (O.f_mem_core ht' (by omega))
    | @step _ y _ l1 hyV huy tail =>
      cases tail with
      | refl =>
        -- 1-step: u → f t 0 ⇒ u → f 0 0 ⇒ 2-cycle f 0 0 → u → f 0 0!
        have hu0 : E u (f 0 0) = true := (O.ext_contacts_eq huW (by omega) t).2.symm.trans huy
        exact free (f 0 0) 2 (by decide) (by decide)
          (.step (ext_sub_V huW) h0u (.step (O.f_mem_V 0 (by omega)) hu0 (.refl _)))
      | @step _ z _ l2 hzV hyz tail2 =>
        cases tail2 with
        | refl =>
          -- 2-step: u → y → f t 0!
          by_cases hyW : y ∈ W
          · -- y ∈ W ⇒ E y (f 0 0) = true ⇒ 3-cycle f 0 0 → u → y → f 0 0!
            have hy0 : E y (f 0 0) = true := (O.ext_contacts_eq hyW (by omega) t).2.symm.trans hyz
            exact free (f 0 0) 3 (by decide) le_rfl
              (.step (ext_sub_V huW) h0u (.step (ext_sub_V hyW) huy (.step (O.f_mem_V 0 (by omega)) hy0 (.refl _))))
          · -- y ∈ Core: y = f s j, so E (f s j) (f t 0) = true ⇒ s ≠ t ⇒ E (f 1 j) (f 0 0) = true
            -- and E u (f 1 j) = E u (f s j) = true ⇒ 3-cycle f 0 0 → u → f 1 j → f 0 0!
            have hyC : y ∈ Core P B := by
              rw [← O.cover_V] at hyV
              exact (mem_union.mp hyV).resolve_right hyW
            obtain ⟨s, hs, hyBs⟩ := mem_biUnion.mp hyC
            have hs' : s < P := mem_range.mp hs
            obtain ⟨j, hj, rfl⟩ := (O.chain s).index hyBs
            rw [O.card s] at hj
            have hst : s ≠ t := by
              intro hst; subst hst
              have := ((O.chain s).edge j ((O.card s).symm ▸ hj) 0 ((O.card s).symm ▸ (by omega))).mp hyz
              omega
            have h1j0 : E (f 1 j) (f 0 0) = true := by
              rw [O.core_SP_symmetry (by omega : 1 < P) (by omega : 0 < P) (by omega) hj (by omega)]
              rw [← O.core_SP_symmetry hs' ht' hst hj (by omega)]
              exact hyz
            have hu1j : E u (f 1 j) = true :=
              (O.ext_contacts_eq huW hj 1).2.trans ((O.ext_contacts_eq huW hj s).2.symm.trans huy)
            exact free (f 0 0) 3 (by decide) le_rfl
              (.step (ext_sub_V huW) h0u (.step (O.f_mem_V 1 hj) hu1j (.step (O.f_mem_V 0 (by omega)) h1j0 (.refl _))))
        | step _ _ _ => omega
  have hbud := FlatPeelReach.budget (by decide : 2 ≤ 3) free small hU_sub hU_room hU_live hpos hstrict
  have hmono : mass (outN E W (f 0 0)) w ≤ mass (interior E V U 2) w :=
    mass_mono hsafe fun u hu => (hpos u (mem_filter.mp hu).1).le
  have h3out : (3 : ℚ) * mass (outN E W (f 0 0)) w < mass U w :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmono (by norm_num)) hbud
  -- Exact mass split: mass V w = mass U w + P * w (f 0 0)
  have hL0_mass : mass L0 w = (P : ℚ) * w (f 0 0) := by
    unfold mass L0
    rw [sum_image hL0_inj]
    calc ∑ t ∈ range P, w (f t 0)
        = ∑ _t ∈ range P, w (f 0 0) := sum_congr rfl fun t ht => hsym t (mem_range.mp ht) 0 (by omega)
      _ = (P : ℚ) * w (f 0 0) := by simp only [sum_const, card_range, nsmul_eq_mul]
  have hmass_split : mass U w + (P : ℚ) * w (f 0 0) = mass V w := by
    rw [← hL0_mass]; exact sum_sdiff hL0_sub
  -- Row of f 0 0: mass V w < w (f 0 0) + 3 * (w (f 0 1) + mass (outN E W (f 0 0)) w)
  have hrow0 := hstrict (f 0 0) (O.f_mem_V 0 (by omega))
  rw [WeightedSD.row, outW, O.sum_V_split] at hrow0
  have hCore0 : ∑ t ∈ range P, ∑ j ∈ range 3, (if E (f 0 0) (f t j) = true then w (f t j) else 0) =
      w (f 0 1) := by
    rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < P))]
    have hother : ∑ t ∈ (range P).erase 0, ∑ j ∈ range 3,
          (if E (f 0 0) (f t j) = true then w (f t j) else 0) = 0 :=
      sum_eq_zero fun t ht => sum_eq_zero fun j hj => by
        have hno := O.no_cross_arc_prefix free (by omega : 0 < P)
          (mem_range.mp (mem_erase.mp ht).2) (mem_erase.mp ht).1.symm
          (show 0 < prefM 3 1 by decide) (mem_range.mp hj)
        simp [hno]
    rw [hother, add_zero]
    rw [← add_sum_erase _ _ (mem_range.mpr (by decide : 1 < 3))]
    have h01 : E (f 0 0) (f 0 1) = true :=
      ((O.chain 0).edge 0 ((O.card 0).symm ▸ (by decide)) 1 ((O.card 0).symm ▸ (by decide))).mpr rfl
    have hrest : ∑ j ∈ (range 3).erase 1, (if E (f 0 0) (f 0 j) = true then w (f 0 j) else 0) = 0 :=
      sum_eq_zero fun j hj => by
        have hfalse : E (f 0 0) (f 0 j) = false := Bool.eq_false_iff.mpr fun h =>
          (mem_erase.mp hj).1 (((O.chain 0).edge 0 ((O.card 0).symm ▸ (by decide)) j
            ((O.card 0).symm ▸ (mem_range.mp (mem_erase.mp hj).2))).mp h)
        simp [hfalse]
    rw [ite_eq_left h01, hrest, add_zero]
  have hW0 : ∑ u ∈ Ext V P B, (if E (f 0 0) u = true then w u else 0) =
      mass (outN E W (f 0 0)) w := by
    rw [← outW_eq_mass]; rfl
  rw [hCore0, hW0] at hrow0
  norm_num at hrow0
  linarith only [h3out, hmass_split, hrow0]

/-- **Sharp `q = 3, m = 3, r₀ = 1` (`P ≥ 3`) Dual Ratio Squeeze:**
for EVERY block-symmetric positive strict column weighting `p`,
`(P - 1 : ℚ) * p (f 0 2) < 3 * p (f 0 1)`. -/
theorem offset_q3_m3_r1_dual_ratio_window (O : BalancedOffsetOrbit 3 P 3 1 1 E V B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    {p : ℕ → ℚ}
    (hsym : ∀ t < P, ∀ i < 3, p (f t i) = p (f 0 i))
    (hpos : ∀ u ∈ V, 0 < p u)
    (hstrict : ∀ u ∈ V, mass V p < WeightedSD.row 3 (fun u v => E v u) V p u) :
    ((P : ℚ) - 1) * p (f 0 2) < 3 * p (f 0 1) := by
  have h := O.reverse.offset_q3_m3_r1_ratio_window free.reverse small
    (fun t ht i hi => hsym t ht (3 - 1 - i) (by omega)) hpos hstrict
  simpa using h

/-! #### Section 2.5: All-Odd-`q` (`r₀ = 0`, `P ≥ 3`) Primal Collapse Surplus Caps & Period Upper Bound -/

private lemma no_cross_arc_last_pos (O : BalancedOffsetOrbit q P m m 0 E V B f) (free : QFree E V q)
    {s t j : ℕ} (hs : s < P) (ht : t < P) (hne : s ≠ t) (hj1 : 1 ≤ j) (hj : j < m) :
    E (f s (m - 1)) (f t j) = false := by
  have hm : 2 ≤ m := by have := O.hq; have := O.hsum; omega
  have hq : 2 * m = q + 1 := by have := O.hsum; omega
  apply Bool.eq_false_iff.mpr
  intro harc
  have hbr := (O.cross_bridges_all ht hs hne.symm).1
  have w1 : Walk E V (f t j) (f t (m - 1)) (m - 1 - j) := O.block_walk t (by omega) (by omega)
  have w2 : Walk E V (f s 0) (f s (m - 1)) (m - 1) := by
    simpa only [Nat.sub_zero] using O.block_walk s (Nat.zero_le _) (by omega)
  have wA : Walk E V (f s (m - 1)) (f t (m - 1)) (1 + (m - 1 - j)) := by
    simpa [Nat.add_comm] using Walk.step (O.f_mem_V t hj) harc w1
  have wB : Walk E V (f t (m - 1)) (f s (m - 1)) (1 + (m - 1)) := by
    simpa [Nat.add_comm] using Walk.step (O.f_mem_V s (by omega)) hbr w2
  have cyc := walk_trans wA wB
  exact free (f s (m - 1)) _ (by omega) (by omega) cyc

/-- **All-Odd-`q`, All-`P ≥ 3` Primal Collapse on `U₁ = V \ B (P - 1)` (`r₀ = 0`):**
collapsing `P` petals into `P - 1` petals with scale `P / (P - 1)` preserves `mass` and every
exterior row identically, strictly raises every `i < m - 1` row, and forces `SmallRow q E U₁`
onto `f 0 (m - 1)`, proving
`((P : ℚ) - 1) * (row_V(f 0 (m - 1), w) - mass V w) ≤ q * w (f 0 0) - w (f 0 (m - 1))`,
and hence `w (f 0 (m - 1)) < q * w (f 0 0)`! -/
theorem petal_last_surplus_cap (O : BalancedOffsetOrbit q P m m 0 E V B f)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    {w : ℕ → ℚ}
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hpos : ∀ u ∈ V, 0 < w u)
    (hstrict : ∀ u ∈ V, mass V w < WeightedSD.row q E V w u) :
    ((P : ℚ) - 1) * (WeightedSD.row q E V w (f 0 (m - 1)) - mass V w) ≤
        (q : ℚ) * w (f 0 0) - w (f 0 (m - 1)) ∧
      w (f 0 (m - 1)) < (q : ℚ) * w (f 0 0) := by
  classical
  have hP3 : 3 ≤ P := O.hP
  have hm2 : 2 ≤ m := by have := O.hq; have := O.hsum; omega
  have hPm1_pos : (0 : ℚ) < (P : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP3
    linarith only [this]
  let W := Ext V P B
  let C' : Finset ℕ := (range (P - 1)).biUnion B
  let U : Finset ℕ := C' ∪ W
  have hC'_sub_C : C' ⊆ Core P B := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨t, mem_range.mpr (by have := mem_range.mp ht; omega), hxt⟩
  have hU_sub : U ⊆ V := union_subset (hC'_sub_C.trans O.core_sub_V) ext_sub_V
  have hdisj_C'W : Disjoint C' W := disj_core_ext.mono_left hC'_sub_C
  have hU_lt : U.card < V.card := by
    have hdisj_last : Disjoint U (B (P - 1)) := by
      refine disjoint_union_left.mpr ⟨?_, disj_core_ext.symm.mono_right (fun x hx =>
        mem_biUnion.mpr ⟨P - 1, mem_range.mpr (by omega), hx⟩)⟩
      refine disjoint_left.mpr fun x hx hlast => ?_
      obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
      have ht' := mem_range.mp ht
      exact disjoint_left.mp (O.disj t (by omega) (P - 1) (by omega) (by omega)) hxt hlast
    have hmem_last : f (P - 1) 0 ∈ B (P - 1) := O.f_mem (P - 1) (by omega)
    have hss : U ⊂ V := Finset.ssubset_iff_subset_ne.mpr ⟨hU_sub, fun heq =>
      disjoint_left.mp hdisj_last (heq ▸ O.f_mem_V (P - 1) (by omega)) hmem_last⟩
    exact card_lt_card hss
  have hU_live : U.Nonempty := ⟨f 0 0, mem_union_left _ (mem_biUnion.mpr ⟨0, mem_range.mpr (by omega), O.f_mem 0 (by omega)⟩)⟩
  let lam : ℚ := (P : ℚ) / ((P : ℚ) - 1)
  have hlam_pos : 0 < lam := div_pos (by linarith only [hPm1_pos]) hPm1_pos
  have hlam_gt1 : 1 < lam := by
    dsimp only [lam]; rw [one_lt_div hPm1_pos]; linarith only [hPm1_pos]
  have hlam_mul : ((P : ℚ) - 1) * lam = (P : ℚ) := mul_div_cancel₀ _ hPm1_pos.ne'
  let w' : ℕ → ℚ := fun u => if u ∈ C' then lam * w u else w u
  have hw'_nn : ∀ u ∈ U, 0 ≤ w' u := by
    intro u hu
    by_cases hC' : u ∈ C'
    · simp only [w', ite_eq_left hC']; exact mul_nonneg hlam_pos.le (hpos u (hU_sub hu)).le
    · simp only [w', ite_eq_right hC']; exact (hpos u (hU_sub hu)).le
  have hsum_U : ∀ φ : ℕ → ℚ, ∑ u ∈ U, φ u = (∑ t ∈ range (P - 1), ∑ i ∈ range m, φ (f t i)) + ∑ u ∈ W, φ u := by
    intro φ
    rw [sum_union hdisj_C'W]
    congr 1
    unfold C'
    rw [sum_biUnion (fun s hs t ht hne =>
      O.disj s (by have := mem_range.mp hs; omega) t (by have := mem_range.mp ht; omega) hne)]
    exact sum_congr rfl fun t _ => O.sum_block t φ
  have hf_in_C' : ∀ t < P - 1, ∀ i < m, f t i ∈ C' := fun t ht i hi =>
    mem_biUnion.mpr ⟨t, mem_range.mpr ht, O.f_mem t hi⟩
  have hW_not_C' : ∀ u ∈ W, u ∉ C' := fun u hu hC' => disjoint_right.mp hdisj_C'W hu hC'
  have hmass_eq : mass U w' = mass V w := by
    simp only [mass, hsum_U, O.sum_V_split]
    have hC'_sum : ∑ t ∈ range (P - 1), ∑ i ∈ range m, w' (f t i) =
        ∑ t ∈ range P, ∑ i ∈ range m, w (f t i) := by
      calc ∑ t ∈ range (P - 1), ∑ i ∈ range m, w' (f t i)
          = ∑ _t ∈ range (P - 1), ∑ i ∈ range m, lam * w (f 0 i) :=
            sum_congr rfl fun t ht => sum_congr rfl fun i hi => by
              have ht' := mem_range.mp ht; have hi' := mem_range.mp hi
              simp only [w', ite_eq_left (hf_in_C' t ht' i hi'), hsym t (by omega) i hi']
        _ = ((P - 1 : ℕ) : ℚ) * (lam * ∑ i ∈ range m, w (f 0 i)) := by
            simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
        _ = ((P : ℚ) - 1) * lam * ∑ i ∈ range m, w (f 0 i) := by
            rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one, ← mul_assoc]
        _ = (P : ℚ) * ∑ i ∈ range m, w (f 0 i) := by rw [hlam_mul]
        _ = ∑ _t ∈ range P, ∑ i ∈ range m, w (f 0 i) := by
            simp only [sum_const, card_range, nsmul_eq_mul]
        _ = ∑ t ∈ range P, ∑ i ∈ range m, w (f t i) :=
            sum_congr rfl fun t ht => sum_congr rfl fun i hi =>
              (hsym t (mem_range.mp ht) i (mem_range.mp hi)).symm
    have hW_sum : ∑ u ∈ W, w' u = ∑ u ∈ W, w u :=
      sum_congr rfl fun u hu => by simp only [w', ite_eq_right (hW_not_C' u hu)]
    rw [hC'_sum, hW_sum]
  obtain ⟨v, hvU, hvlow⟩ := small E U hU_lt (free.mono_set hU_sub) w' hw'_nn hU_live
  rw [hmass_eq] at hvlow
  -- Exterior vertices u ∈ W have row_U(u, w') = row_V(u, w) > mass V w!
  have hnot_W : v ∉ W := by
    intro hvW
    have hrow_eq : WeightedSD.row q E U w' v = WeightedSD.row q E V w v := by
      simp only [WeightedSD.row, outW, hsum_U, O.sum_V_split, w', ite_eq_right (hW_not_C' v hvW)]
      congr 1; congr 1
      have hC_out : ∑ t ∈ range (P - 1), ∑ i ∈ range m, (if E v (f t i) = true then if f t i ∈ C' then lam * w (f t i) else w (f t i) else 0) =
          ∑ t ∈ range P, ∑ i ∈ range m, (if E v (f t i) = true then w (f t i) else 0) := by
        calc _ = ∑ _t ∈ range (P - 1), ∑ i ∈ range m, lam * (if E v (f 0 i) = true then w (f 0 i) else 0) :=
              sum_congr rfl fun t ht => sum_congr rfl fun i hi => by
                have ht' := mem_range.mp ht; have hi' := mem_range.mp hi
                simp only [ite_eq_left (hf_in_C' t ht' i hi'), (O.ext_contacts_eq hvW hi' t).2, hsym t (by omega) i hi']
                split_ifs <;> ring
          _ = ((P : ℚ) - 1) * lam * ∑ i ∈ range m, (if E v (f 0 i) = true then w (f 0 i) else 0) := by
              simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum, Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one, ← mul_assoc]
          _ = (P : ℚ) * ∑ i ∈ range m, (if E v (f 0 i) = true then w (f 0 i) else 0) := by rw [hlam_mul]
          _ = ∑ _t ∈ range P, ∑ i ∈ range m, (if E v (f 0 i) = true then w (f 0 i) else 0) := by
              simp only [sum_const, card_range, nsmul_eq_mul]
          _ = ∑ t ∈ range P, ∑ i ∈ range m, (if E v (f t i) = true then w (f t i) else 0) :=
              sum_congr rfl fun t ht => sum_congr rfl fun i hi => by
                rw [(O.ext_contacts_eq hvW (mem_range.mp hi) t).2, hsym t (mem_range.mp ht) i (mem_range.mp hi)]
      have hW_out : ∑ u ∈ W, (if E v u = true then if u ∈ C' then lam * w u else w u else 0) =
          ∑ u ∈ W, (if E v u = true then w u else 0) :=
        sum_congr rfl fun u hu => by simp only [ite_eq_right (hW_not_C' u hu)]
      rw [hC_out, hW_out]
    linarith only [hvlow, hrow_eq, hstrict v (ext_sub_V hvW)]
  have hvC' : v ∈ C' := (mem_union.mp hvU).resolve_right hnot_W
  obtain ⟨t, ht, hvBt⟩ := mem_biUnion.mp hvC'
  have ht' : t < P - 1 := mem_range.mp ht
  obtain ⟨i, hi, rfl⟩ := (O.chain t).index hvBt
  rw [O.card t] at hi
  -- Show i = m - 1 (since any i < m - 1 has strictly larger row in U than in V!)
  have hi_last : i = m - 1 := by
    by_contra hne
    have hiM : i < prefM m 0 := by dsimp only [prefM]; omega
    have hi1 : i + 1 < m := by omega
    have hrow_V := hstrict (f t i) (O.f_mem_V t hi)
    -- Compute row_U(f t i, w') ≥ lam * w(f t i) + q * (lam * w(f t (i + 1)) + outW_W(f t i, w))
    have hrow_U_ge : WeightedSD.row q E V w (f t i) < WeightedSD.row q E U w' (f t i) := by
      simp only [WeightedSD.row, outW, hsum_U, O.sum_V_split, w', ite_eq_left (hf_in_C' t ht' i hi)]
      -- Core outW in V is just w (f t (i + 1)), and in U is lam * w (f t (i + 1))!
      have hV_core : ∑ s ∈ range P, ∑ j ∈ range m, (if E (f t i) (f s j) = true then w (f s j) else 0) = w (f t (i + 1)) := by
        rw [← add_sum_erase _ _ (mem_range.mpr (by omega : t < P))]
        have hoth : ∑ s ∈ (range P).erase t, ∑ j ∈ range m, (if E (f t i) (f s j) = true then w (f s j) else 0) = 0 :=
          sum_eq_zero fun s hs => sum_eq_zero fun j hj => by
            simp [O.no_cross_arc_prefix free (by omega) (mem_range.mp (mem_erase.mp hs).2) (mem_erase.mp hs).1.symm hiM (mem_range.mp hj)]
        rw [hoth, add_zero, ← add_sum_erase _ _ (mem_range.mpr hi1)]
        have hedge : E (f t i) (f t (i + 1)) = true :=
          ((O.chain t).edge i ((O.card t).symm ▸ hi) (i + 1) ((O.card t).symm ▸ hi1)).mpr rfl
        have hrest : ∑ j ∈ (range m).erase (i + 1), (if E (f t i) (f t j) = true then w (f t j) else 0) = 0 :=
          sum_eq_zero fun j hj => by
            have hfalse : E (f t i) (f t j) = false := Bool.eq_false_iff.mpr fun h =>
              (mem_erase.mp hj).1 (((O.chain t).edge i ((O.card t).symm ▸ hi) j ((O.card t).symm ▸ (mem_range.mp (mem_erase.mp hj).2))).mp h)
            simp [hfalse]
        rw [ite_eq_left hedge, hrest, add_zero]
      have hU_core : ∑ s ∈ range (P - 1), ∑ j ∈ range m,
            (if E (f t i) (f s j) = true then if f s j ∈ C' then lam * w (f s j) else w (f s j) else 0) =
          lam * w (f t (i + 1)) := by
        rw [← add_sum_erase _ _ ht]
        have hoth : ∑ s ∈ (range (P - 1)).erase t, ∑ j ∈ range m,
            (if E (f t i) (f s j) = true then if f s j ∈ C' then lam * w (f s j) else w (f s j) else 0) = 0 :=
          sum_eq_zero fun s hs => sum_eq_zero fun j hj => by
            simp [O.no_cross_arc_prefix free (by omega) (by have := mem_range.mp (mem_erase.mp hs).2; omega) (mem_erase.mp hs).1.symm hiM (mem_range.mp hj)]
        rw [hoth, add_zero, ← add_sum_erase _ _ (mem_range.mpr hi1)]
        have hedge : E (f t i) (f t (i + 1)) = true :=
          ((O.chain t).edge i ((O.card t).symm ▸ hi) (i + 1) ((O.card t).symm ▸ hi1)).mpr rfl
        have hrest : ∑ j ∈ (range m).erase (i + 1),
            (if E (f t i) (f t j) = true then if f t j ∈ C' then lam * w (f t j) else w (f t j) else 0) = 0 :=
          sum_eq_zero fun j hj => by
            have hfalse : E (f t i) (f t j) = false := Bool.eq_false_iff.mpr fun h =>
              (mem_erase.mp hj).1 (((O.chain t).edge i ((O.card t).symm ▸ hi) j ((O.card t).symm ▸ (mem_range.mp (mem_erase.mp hj).2))).mp h)
            simp [hfalse]
        rw [ite_eq_left hedge, ite_eq_left (hf_in_C' t ht' (i + 1) hi1), hrest, add_zero]
      have hW_eq : ∑ u ∈ W, (if E (f t i) u = true then if u ∈ C' then lam * w u else w u else 0) =
          ∑ u ∈ W, (if E (f t i) u = true then w u else 0) :=
        sum_congr rfl fun u hu => by simp only [ite_eq_right (hW_not_C' u hu)]
      rw [hV_core, hU_core, hW_eq]
      have h1 : w (f t i) < lam * w (f t i) := lt_mul_of_one_lt_left (hpos _ (O.f_mem_V t hi)) hlam_gt1
      have h2 : w (f t (i + 1)) ≤ lam * w (f t (i + 1)) := le_mul_of_one_le_left (hpos _ (O.f_mem_V t hi1)).le hlam_gt1.le
      have hqnn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
      have hq2 := mul_le_mul_of_nonneg_left h2 hqnn
      linarith only [h1, hq2]
    linarith only [hvlow, hrow_V, hrow_U_ge]
  subst hi_last
  -- Now compare exact row_U(f t (m - 1), w') with row_V(f 0 (m - 1), w)!
  have hrow_diff : WeightedSD.row q E U w' (f t (m - 1)) - WeightedSD.row q E V w (f 0 (m - 1)) =
      (w (f 0 (m - 1)) - (q : ℚ) * w (f 0 0)) / ((P : ℚ) - 1) := by
    simp only [WeightedSD.row, outW, hsum_U, O.sum_V_split, w', ite_eq_left (hf_in_C' t ht' (m - 1) (by omega)),
      hsym t (by omega) (m - 1) (by omega)]
    -- Core outW of f 0 (m - 1) in V is (P - 1) * w (f 0 0)!
    have hV_core : ∑ s ∈ range P, ∑ j ∈ range m, (if E (f 0 (m - 1)) (f s j) = true then w (f s j) else 0) =
        ((P : ℚ) - 1) * w (f 0 0) := by
      rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < P))]
      have hself : ∑ j ∈ range m, (if E (f 0 (m - 1)) (f 0 j) = true then w (f 0 j) else 0) = 0 :=
        sum_eq_zero fun j hj => by
          have hj' : j < m := mem_range.mp hj
          have hfalse : E (f 0 (m - 1)) (f 0 j) = false := Bool.eq_false_iff.mpr fun h => by
            have := ((O.chain 0).edge (m - 1) ((O.card 0).symm ▸ (by omega)) j ((O.card 0).symm ▸ hj')).mp h
            omega
          simp [hfalse]
      have hoth : ∑ s ∈ (range P).erase 0, ∑ j ∈ range m, (if E (f 0 (m - 1)) (f s j) = true then w (f s j) else 0) =
          ∑ _s ∈ (range P).erase 0, w (f 0 0) :=
        sum_congr rfl fun s hs => by
          have hsP : s < P := mem_range.mp (mem_erase.mp hs).2
          have hs0 : s ≠ 0 := (mem_erase.mp hs).1
          rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < m))]
          have hbr := (O.cross_bridges_all (by omega : 0 < P) hsP hs0.symm).1
          have hrest : ∑ j ∈ (range m).erase 0, (if E (f 0 (m - 1)) (f s j) = true then w (f s j) else 0) = 0 :=
            sum_eq_zero fun j hj => by
              have hj1 : 1 ≤ j := by have := (mem_erase.mp hj).1; omega
              simp [O.no_cross_arc_last_pos free (by omega : 0 < P) hsP hs0.symm hj1 (mem_range.mp (mem_erase.mp hj).2)]
          rw [ite_eq_left hbr, hrest, add_zero, hsym s hsP 0 (by omega)]
      rw [hself, zero_add, hoth, sum_const, card_erase_of_mem (mem_range.mpr (by omega : 0 < P)),
        card_range, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
    -- Core outW of f t (m - 1) in U is (P - 2) * lam * w (f 0 0)!
    have hU_core : ∑ s ∈ range (P - 1), ∑ j ∈ range m,
          (if E (f t (m - 1)) (f s j) = true then if f s j ∈ C' then lam * w (f s j) else w (f s j) else 0) =
        ((P : ℚ) - 2) * lam * w (f 0 0) := by
      rw [← add_sum_erase _ _ ht]
      have hself : ∑ j ∈ range m, (if E (f t (m - 1)) (f t j) = true then if f t j ∈ C' then lam * w (f t j) else w (f t j) else 0) = 0 :=
        sum_eq_zero fun j hj => by
          have hj' : j < m := mem_range.mp hj
          have hfalse : E (f t (m - 1)) (f t j) = false := Bool.eq_false_iff.mpr fun h => by
            have := ((O.chain t).edge (m - 1) ((O.card t).symm ▸ (by omega)) j ((O.card t).symm ▸ hj')).mp h
            omega
          simp [hfalse]
      have hoth : ∑ s ∈ (range (P - 1)).erase t, ∑ j ∈ range m,
            (if E (f t (m - 1)) (f s j) = true then if f s j ∈ C' then lam * w (f s j) else w (f s j) else 0) =
          ∑ _s ∈ (range (P - 1)).erase t, lam * w (f 0 0) :=
        sum_congr rfl fun s hs => by
          have hs' : s < P - 1 := mem_range.mp (mem_erase.mp hs).2
          have hst : s ≠ t := (mem_erase.mp hs).1
          rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < m))]
          have hbr := (O.cross_bridges_all (by omega : t < P) (by omega : s < P) hst.symm).1
          have hrest : ∑ j ∈ (range m).erase 0,
              (if E (f t (m - 1)) (f s j) = true then if f s j ∈ C' then lam * w (f s j) else w (f s j) else 0) = 0 :=
            sum_eq_zero fun j hj => by
              have hj1 : 1 ≤ j := by have := (mem_erase.mp hj).1; omega
              simp [O.no_cross_arc_last_pos free (by omega : t < P) (by omega : s < P) hst.symm hj1 (mem_range.mp (mem_erase.mp hj).2)]
          rw [ite_eq_left hbr, ite_eq_left (hf_in_C' s hs' 0 (by omega)), hrest, add_zero, hsym s (by omega) 0 (by omega)]
      rw [hself, zero_add, hoth, sum_const, card_erase_of_mem ht, card_range, nsmul_eq_mul,
        show P - 1 - 1 = P - 2 by omega, Nat.cast_sub (by omega : 2 ≤ P), Nat.cast_ofNat, ← mul_assoc]
    have hW_eq : ∑ u ∈ W, (if E (f t (m - 1)) u = true then if u ∈ C' then lam * w u else w u else 0) =
        ∑ u ∈ W, (if E (f 0 (m - 1)) u = true then w u else 0) :=
      sum_congr rfl fun u hu => by
        simp only [ite_eq_right (hW_not_C' u hu), (O.ext_contacts_eq hu (by omega) t).1]
    rw [hV_core, hU_core, hW_eq]
    dsimp only [lam]
    field_simp [hPm1_pos.ne']
    ring
  have hcap_div : WeightedSD.row q E V w (f 0 (m - 1)) - mass V w ≤
      ((q : ℚ) * w (f 0 0) - w (f 0 (m - 1))) / ((P : ℚ) - 1) := by
    have hneg : (w (f 0 (m - 1)) - (q : ℚ) * w (f 0 0)) / ((P : ℚ) - 1) =
        -(((q : ℚ) * w (f 0 0) - w (f 0 (m - 1))) / ((P : ℚ) - 1)) := by ring
    linarith only [hvlow, hrow_diff, hneg]
  have hcap : ((P : ℚ) - 1) * (WeightedSD.row q E V w (f 0 (m - 1)) - mass V w) ≤
      (q : ℚ) * w (f 0 0) - w (f 0 (m - 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hcap_div hPm1_pos.le
    rwa [mul_div_cancel₀ _ hPm1_pos.ne'] at hmul
  have hstr_last := hstrict (f 0 (m - 1)) (O.f_mem_V 0 (by omega))
  have hpos_lhs : 0 < ((P : ℚ) - 1) * (WeightedSD.row q E V w (f 0 (m - 1)) - mass V w) :=
    mul_pos hPm1_pos (sub_pos.mpr hstr_last)
  exact ⟨hcap, by linarith only [hcap, hpos_lhs]⟩

/-- **All-Odd-`q`, All-`P ≥ 3` Primal Collapse on `S_cut r := {f 0 0, …, f 0 r, f 1 (r+1), …, f 1 (m-1)} ⊔ W`:**
for EVERY odd `q = 2 * m - 1`, EVERY `P ≥ 3`, and EVERY `r < m - 1`:
`row_V(f 0 r, w) - mass V w ≤ q * w (f 0 (r + 1)) - (P - 1) * w (f 0 r)`,
and hence `((P : ℚ) - 1) * w (f 0 r) < q * w (f 0 (r + 1))`!
(Generalizes `S_bridge = {f 0, h 1} ⊔ W` at `q = 3` to ALL odd `q` and ALL `P ≥ 3`!) -/
theorem petal_step_surplus_cap (O : BalancedOffsetOrbit q P m m 0 E V B f)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    {w : ℕ → ℚ}
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hpos : ∀ u ∈ V, 0 < w u)
    (hstrict : ∀ u ∈ V, mass V w < WeightedSD.row q E V w u)
    {r : ℕ} (hr : r < m - 1) :
    WeightedSD.row q E V w (f 0 r) - mass V w ≤
        (q : ℚ) * w (f 0 (r + 1)) - ((P : ℚ) - 1) * w (f 0 r) ∧
      ((P : ℚ) - 1) * w (f 0 r) < (q : ℚ) * w (f 0 (r + 1)) := by
  classical
  have hP3 : 3 ≤ P := O.hP
  have hm2 : 2 ≤ m := by have := O.hq; have := O.hsum; omega
  let W := Ext V P B
  let g : ℕ → ℕ := fun i => if i ≤ r then f 0 i else f 1 i
  let C_cut : Finset ℕ := (range m).image g
  let S : Finset ℕ := C_cut ∪ W
  have hg_mem_core : ∀ i < m, g i ∈ Core P B := fun i hi => by
    dsimp only [g]
    split_ifs
    · exact O.f_mem_core (by omega) hi
    · exact O.f_mem_core (by omega) hi
  have hg_inj : Set.InjOn g (range m) := by
    intro i hi j hj heq
    have hi' : i < m := mem_range.mp hi; have hj' : j < m := mem_range.mp hj
    dsimp only [g] at heq
    split_ifs at heq with h1 h2 h2
    · exact (O.chain 0).injective (mem_coe.mpr (mem_range.mpr ((O.card 0).symm ▸ hi')))
        (mem_coe.mpr (mem_range.mpr ((O.card 0).symm ▸ hj'))) heq
    · exact (disjoint_left.mp (O.disj 0 (by omega) 1 (by omega) (by decide))
        (O.f_mem 0 hi') (heq ▸ O.f_mem 1 hj')).elim
    · exact (disjoint_left.mp (O.disj 1 (by omega) 0 (by omega) (by decide))
        (O.f_mem 1 hi') (heq ▸ O.f_mem 0 hj')).elim
    · exact (O.chain 1).injective (mem_coe.mpr (mem_range.mpr ((O.card 1).symm ▸ hi')))
        (mem_coe.mpr (mem_range.mpr ((O.card 1).symm ▸ hj'))) heq
  have hC_sub_C : C_cut ⊆ Core P B := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact hg_mem_core i (mem_range.mp hi)
  have hdisj_CW : Disjoint C_cut W := disj_core_ext.mono_left hC_sub_C
  have hS_sub : S ⊆ V := union_subset (hC_sub_C.trans O.core_sub_V) ext_sub_V
  have hS_lt : S.card < V.card := by
    have hdisj2 : Disjoint S (B 2) := by
      refine disjoint_union_left.mpr ⟨?_, disj_core_ext.symm.mono_right (fun x hx =>
        mem_biUnion.mpr ⟨2, mem_range.mpr (by omega), hx⟩)⟩
      refine disjoint_left.mpr fun x hx hx2 => ?_
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hi' := mem_range.mp hi
      dsimp only [g] at hx2
      split_ifs at hx2
      · exact disjoint_left.mp (O.disj 0 (by omega) 2 (by omega) (by decide)) (O.f_mem 0 hi') hx2
      · exact disjoint_left.mp (O.disj 1 (by omega) 2 (by omega) (by decide)) (O.f_mem 1 hi') hx2
    have hm0 : 0 < m := by omega
    have hss : S ⊂ V := Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub, fun heq =>
      disjoint_left.mp hdisj2 (by rw [heq]; exact O.f_mem_V 2 hm0) (O.f_mem 2 hm0)⟩
    exact card_lt_card hss
  have hS_live : S.Nonempty := ⟨g 0, mem_union_left _ (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩)⟩
  let w' : ℕ → ℚ := fun u => if u ∈ C_cut then (P : ℚ) * w u else w u
  have hP0 : (0 : ℚ) < (P : ℚ) := by exact_mod_cast (show 0 < P by omega)
  have hw'_nn : ∀ u ∈ S, 0 ≤ w' u := fun u hu => by
    dsimp only [w']
    split_ifs
    · exact mul_nonneg hP0.le (hpos u (hS_sub hu)).le
    · exact (hpos u (hS_sub hu)).le
  have hsum_S : ∀ φ : ℕ → ℚ, ∑ u ∈ S, φ u = (∑ i ∈ range m, φ (g i)) + ∑ u ∈ W, φ u := by
    intro φ; rw [sum_union hdisj_CW, sum_image hg_inj]
  have hg_in_C : ∀ i < m, g i ∈ C_cut := fun i hi => mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
  have hW_not_C : ∀ u ∈ W, u ∉ C_cut := fun u hu hC => disjoint_right.mp hdisj_CW hu hC
  have hw_g : ∀ i < m, w (g i) = w (f 0 i) := fun i hi => by
    dsimp only [g]; split_ifs
    · rfl
    · exact hsym 1 (by omega) i hi
  have hmass_eq : mass S w' = mass V w := by
    simp only [mass, hsum_S, O.sum_V_split]
    have hC_sum : ∑ i ∈ range m, w' (g i) = ∑ t ∈ range P, ∑ i ∈ range m, w (f t i) := by
      calc ∑ i ∈ range m, w' (g i)
          = (P : ℚ) * ∑ i ∈ range m, w (f 0 i) := by
            rw [mul_sum]
            exact sum_congr rfl fun i hi => by
              simp only [w', ite_eq_left (hg_in_C i (mem_range.mp hi)), hw_g i (mem_range.mp hi)]
        _ = ∑ _t ∈ range P, ∑ i ∈ range m, w (f 0 i) := by simp only [sum_const, card_range, nsmul_eq_mul]
        _ = ∑ t ∈ range P, ∑ i ∈ range m, w (f t i) :=
            sum_congr rfl fun t ht => sum_congr rfl fun i hi =>
              (hsym t (mem_range.mp ht) i (mem_range.mp hi)).symm
    have hW_sum : ∑ u ∈ W, w' u = ∑ u ∈ W, w u :=
      sum_congr rfl fun u hu => by simp only [w', ite_eq_right (hW_not_C u hu)]
    rw [hC_sum, hW_sum]
  obtain ⟨v, hvS, hvlow⟩ := small E S hS_lt (free.mono_set hS_sub) w' hw'_nn hS_live
  rw [hmass_eq] at hvlow
  -- Exterior vertices u ∈ W have row_S(u, w') = row_V(u, w) > mass V w!
  have hnot_W : v ∉ W := by
    intro hvW
    have hrow_eq : WeightedSD.row q E S w' v = WeightedSD.row q E V w v := by
      simp only [WeightedSD.row, outW, hsum_S, O.sum_V_split, w', ite_eq_right (hW_not_C v hvW)]
      congr 1; congr 1
      have hC_out : ∑ i ∈ range m, (if E v (g i) = true then if g i ∈ C_cut then (P : ℚ) * w (g i) else w (g i) else 0) =
          ∑ t ∈ range P, ∑ i ∈ range m, (if E v (f t i) = true then w (f t i) else 0) := by
        calc _ = (P : ℚ) * ∑ i ∈ range m, (if E v (f 0 i) = true then w (f 0 i) else 0) := by
              rw [mul_sum]
              exact sum_congr rfl fun i hi => by
                have hi' := mem_range.mp hi
                have hEvg : E v (g i) = E v (f 0 i) := by
                  dsimp only [g]; split_ifs
                  · rfl
                  · exact (O.ext_contacts_eq hvW hi' 1).2
                simp only [ite_eq_left (hg_in_C i hi'), hEvg, hw_g i hi']
                split_ifs <;> ring
          _ = ∑ _t ∈ range P, ∑ i ∈ range m, (if E v (f 0 i) = true then w (f 0 i) else 0) := by
              simp only [sum_const, card_range, nsmul_eq_mul]
          _ = ∑ t ∈ range P, ∑ i ∈ range m, (if E v (f t i) = true then w (f t i) else 0) :=
              sum_congr rfl fun t ht => sum_congr rfl fun i hi => by
                rw [(O.ext_contacts_eq hvW (mem_range.mp hi) t).2, hsym t (mem_range.mp ht) i (mem_range.mp hi)]
      have hW_out : ∑ u ∈ W, (if E v u = true then if u ∈ C_cut then (P : ℚ) * w u else w u else 0) =
          ∑ u ∈ W, (if E v u = true then w u else 0) :=
        sum_congr rfl fun u hu => by simp only [ite_eq_right (hW_not_C u hu)]
      rw [hC_out, hW_out]
    linarith only [hvlow, hrow_eq, hstrict v (ext_sub_V hvW)]
  have hvC : v ∈ C_cut := (mem_union.mp hvS).resolve_right hnot_W
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hvC
  have hi' : i < m := mem_range.mp hi
  -- Show i = r (every i ≠ r has row_S(g i, w') > row_V(f 0 i, w) > mass V w!)
  have hi_eq_r : i = r := by
    by_contra hne
    have hP_gt1 : (1 : ℚ) < (P : ℚ) := by exact_mod_cast (show 1 < P by omega)
    have hrow_strict : WeightedSD.row q E V w (f 0 i) < WeightedSD.row q E S w' (g i) := by
      simp only [WeightedSD.row, outW, hsum_S, O.sum_V_split, w', ite_eq_left (hg_in_C i hi'), hw_g i hi']
      have hW_eq : ∑ u ∈ W, (if E (g i) u = true then if u ∈ C_cut then (P : ℚ) * w u else w u else 0) =
          ∑ u ∈ W, (if E (f 0 i) u = true then w u else 0) :=
        sum_congr rfl fun u hu => by
          have hEg : E (g i) u = E (f 0 i) u := by
            dsimp only [g]; split_ifs
            · rfl
            · exact (O.ext_contacts_eq hu hi' 1).1
          simp only [ite_eq_right (hW_not_C u hu), hEg]
      rw [hW_eq]
      have hdiag : w (f 0 i) < (P : ℚ) * w (f 0 i) :=
        lt_mul_of_one_lt_left (hpos _ (O.f_mem_V 0 hi')) hP_gt1
      have hqnn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
      -- Show Core out-weight in S ≥ Core out-weight in V!
      have hcore_le : ∑ t ∈ range P, ∑ j ∈ range m, (if E (f 0 i) (f t j) = true then w (f t j) else 0) ≤
          ∑ j ∈ range m, (if E (g i) (g j) = true then if g j ∈ C_cut then (P : ℚ) * w (g j) else w (g j) else 0) := by
        by_cases hilast : i = m - 1
        · subst hilast
          -- g (m - 1) = f 1 (m - 1), which points to g 0 = f 0 0 with weight P * w(f 0 0) ≥ (P - 1) * w(f 0 0)!
          have hV_last : ∑ t ∈ range P, ∑ j ∈ range m, (if E (f 0 (m - 1)) (f t j) = true then w (f t j) else 0) =
              ((P : ℚ) - 1) * w (f 0 0) := by
            rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < P))]
            have hself : ∑ j ∈ range m, (if E (f 0 (m - 1)) (f 0 j) = true then w (f 0 j) else 0) = 0 :=
              sum_eq_zero fun j hj => by
                have hj' : j < m := mem_range.mp hj
                have hf : E (f 0 (m - 1)) (f 0 j) = false := Bool.eq_false_iff.mpr fun h => by
                  have := ((O.chain 0).edge (m - 1) ((O.card 0).symm ▸ (by omega)) j ((O.card 0).symm ▸ hj')).mp h; omega
                simp [hf]
            have hoth : ∑ t ∈ (range P).erase 0, ∑ j ∈ range m, (if E (f 0 (m - 1)) (f t j) = true then w (f t j) else 0) =
                ∑ _t ∈ (range P).erase 0, w (f 0 0) :=
              sum_congr rfl fun t ht => by
                have htP := mem_range.mp (mem_erase.mp ht).2; have ht0 := (mem_erase.mp ht).1
                rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < m))]
                have hbr := (O.cross_bridges_all (by omega : 0 < P) htP ht0.symm).1
                have hrest : ∑ j ∈ (range m).erase 0, (if E (f 0 (m - 1)) (f t j) = true then w (f t j) else 0) = 0 :=
                  sum_eq_zero fun j hj => by
                    simp [O.no_cross_arc_last_pos free (by omega : 0 < P) htP ht0.symm (by have := (mem_erase.mp hj).1; omega) (mem_range.mp (mem_erase.mp hj).2)]
                rw [ite_eq_left hbr, hrest, add_zero, hsym t htP 0 (by omega)]
            rw [hself, zero_add, hoth, sum_const, card_erase_of_mem (mem_range.mpr (by omega : 0 < P)),
              card_range, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
          have hS_ge : (P : ℚ) * w (f 0 0) ≤
              ∑ j ∈ range m, (if E (g (m - 1)) (g j) = true then if g j ∈ C_cut then (P : ℚ) * w (g j) else w (g j) else 0) := by
            have hmem0 : (0 : ℕ) ∈ range m := mem_range.mpr (by omega)
            have hterm0 : (if E (g (m - 1)) (g 0) = true then if g 0 ∈ C_cut then (P : ℚ) * w (g 0) else w (g 0) else 0) = (P : ℚ) * w (f 0 0) := by
              have hgm : g (m - 1) = f 1 (m - 1) := by dsimp only [g]; rw [ite_eq_right (by omega)]
              have hg0 : g 0 = f 0 0 := by dsimp only [g]; rw [ite_eq_left (Nat.zero_le _)]
              have hbr := (O.cross_bridges_all (by omega : 1 < P) (by omega : 0 < P) (by decide)).1
              rw [hgm, hg0, ite_eq_left hbr, ite_eq_left (by rw [← hg0]; exact hg_in_C 0 (by omega))]
            rw [← hterm0]
            exact single_le_sum (f := fun j => if E (g (m - 1)) (g j) = true then if g j ∈ C_cut then (P : ℚ) * w (g j) else w (g j) else 0) (fun j hj => by
              split_ifs
              · exact mul_nonneg hP0.le (hpos _ (O.core_sub_V (hg_mem_core j (mem_range.mp hj)))).le
              · exact (hpos _ (O.core_sub_V (hg_mem_core j (mem_range.mp hj)))).le
              · exact le_rfl) hmem0
          rw [hV_last]
          have h0pos : 0 < w (f 0 0) := hpos _ (O.f_mem_V 0 (by omega))
          linarith only [hS_ge, h0pos]
        · -- i < m - 1 and i ≠ r: g i → g (i + 1) is an arc in the SAME block!
          have hiM : i < prefM m 0 := by dsimp only [prefM]; omega
          have hi1 : i + 1 < m := by omega
          have hV_i : ∑ t ∈ range P, ∑ j ∈ range m, (if E (f 0 i) (f t j) = true then w (f t j) else 0) = w (f 0 (i + 1)) := by
            rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < P))]
            have hoth : ∑ t ∈ (range P).erase 0, ∑ j ∈ range m, (if E (f 0 i) (f t j) = true then w (f t j) else 0) = 0 :=
              sum_eq_zero fun t ht => sum_eq_zero fun j hj => by
                simp [O.no_cross_arc_prefix free (by omega : 0 < P) (mem_range.mp (mem_erase.mp ht).2) (mem_erase.mp ht).1.symm hiM (mem_range.mp hj)]
            rw [hoth, add_zero, ← add_sum_erase _ _ (mem_range.mpr hi1)]
            have hedge : E (f 0 i) (f 0 (i + 1)) = true :=
              ((O.chain 0).edge i ((O.card 0).symm ▸ hi') (i + 1) ((O.card 0).symm ▸ hi1)).mpr rfl
            have hrest : ∑ j ∈ (range m).erase (i + 1), (if E (f 0 i) (f 0 j) = true then w (f 0 j) else 0) = 0 :=
              sum_eq_zero fun j hj => by
                have hf : E (f 0 i) (f 0 j) = false := Bool.eq_false_iff.mpr fun h =>
                  (mem_erase.mp hj).1 (((O.chain 0).edge i ((O.card 0).symm ▸ hi') j ((O.card 0).symm ▸ (mem_range.mp (mem_erase.mp hj).2))).mp h)
                simp [hf]
            rw [ite_eq_left hedge, hrest, add_zero]
          have hEg_step : E (g i) (g (i + 1)) = true := by
            dsimp only [g]
            by_cases hir : i < r
            · rw [ite_eq_left (by omega : i ≤ r), ite_eq_left (by omega : i + 1 ≤ r)]
              exact ((O.chain 0).edge i ((O.card 0).symm ▸ hi') (i + 1) ((O.card 0).symm ▸ hi1)).mpr rfl
            · rw [ite_eq_right (by omega : ¬i ≤ r), ite_eq_right (by omega : ¬i + 1 ≤ r)]
              exact ((O.chain 1).edge i ((O.card 1).symm ▸ hi') (i + 1) ((O.card 1).symm ▸ hi1)).mpr rfl
          have hS_ge : (P : ℚ) * w (f 0 (i + 1)) ≤
              ∑ j ∈ range m, (if E (g i) (g j) = true then if g j ∈ C_cut then (P : ℚ) * w (g j) else w (g j) else 0) := by
            have hterm : (if E (g i) (g (i + 1)) = true then if g (i + 1) ∈ C_cut then (P : ℚ) * w (g (i + 1)) else w (g (i + 1)) else 0) =
                (P : ℚ) * w (f 0 (i + 1)) := by
              rw [ite_eq_left hEg_step, ite_eq_left (hg_in_C (i + 1) hi1), hw_g (i + 1) hi1]
            rw [← hterm]
            exact single_le_sum (f := fun j => if E (g i) (g j) = true then if g j ∈ C_cut then (P : ℚ) * w (g j) else w (g j) else 0) (fun j hj => by
              split_ifs
              · exact mul_nonneg hP0.le (hpos _ (O.core_sub_V (hg_mem_core j (mem_range.mp hj)))).le
              · exact (hpos _ (O.core_sub_V (hg_mem_core j (mem_range.mp hj)))).le
              · exact le_rfl) (mem_range.mpr hi1)
          rw [hV_i]
          exact (le_mul_of_one_le_left (hpos _ (O.f_mem_V 0 hi1)).le hP_gt1.le).trans hS_ge
      have hqle := mul_le_mul_of_nonneg_left hcore_le hqnn
      linarith only [hdiag, hqle]
    linarith only [hvlow, hrow_strict, hstrict (f 0 i) (O.f_mem_V 0 hi')]
  subst i
  -- Exact row_S(g r, w') = row_V(f 0 r, w) + (P - 1) * w (f 0 r) - q * w (f 0 (r + 1))!
  have hgr : g r = f 0 r := by dsimp only [g]; rw [ite_eq_left le_rfl]
  have hrM : r < prefM m 0 := by dsimp only [prefM]; omega
  have hr1 : r + 1 < m := by omega
  have hrow_S_eq : WeightedSD.row q E S w' (g r) =
      WeightedSD.row q E V w (f 0 r) + ((P : ℚ) - 1) * w (f 0 r) - (q : ℚ) * w (f 0 (r + 1)) := by
    rw [WeightedSD.row, WeightedSD.row, outW, outW, hsum_S, O.sum_V_split]
    simp only [w', ite_eq_left (hg_in_C r hi')]
    rw [hgr]
    have hS_core : ∑ j ∈ range m, (if E (f 0 r) (g j) = true then if g j ∈ C_cut then (P : ℚ) * w (g j) else w (g j) else 0) = 0 :=
      sum_eq_zero fun j hj => by
        have hj' := mem_range.mp hj
        have hno : E (f 0 r) (g j) = false := by
          dsimp only [g]
          split_ifs with hjr
          · exact Bool.eq_false_iff.mpr fun h => by
              have := ((O.chain 0).edge r ((O.card 0).symm ▸ hi') j ((O.card 0).symm ▸ hj')).mp h; omega
          · exact O.no_cross_arc_prefix free (by omega : 0 < P) (by omega : 1 < P) (by decide) hrM hj'
        simp [hno]
    have hV_core : ∑ t ∈ range P, ∑ j ∈ range m, (if E (f 0 r) (f t j) = true then w (f t j) else 0) = w (f 0 (r + 1)) := by
      rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < P))]
      have hoth : ∑ t ∈ (range P).erase 0, ∑ j ∈ range m, (if E (f 0 r) (f t j) = true then w (f t j) else 0) = 0 :=
        sum_eq_zero fun t ht => sum_eq_zero fun j hj => by
          simp [O.no_cross_arc_prefix free (by omega : 0 < P) (mem_range.mp (mem_erase.mp ht).2) (mem_erase.mp ht).1.symm hrM (mem_range.mp hj)]
      rw [hoth, add_zero, ← add_sum_erase _ _ (mem_range.mpr hr1)]
      have hedge : E (f 0 r) (f 0 (r + 1)) = true :=
        ((O.chain 0).edge r ((O.card 0).symm ▸ hi') (r + 1) ((O.card 0).symm ▸ hr1)).mpr rfl
      have hrest : ∑ j ∈ (range m).erase (r + 1), (if E (f 0 r) (f 0 j) = true then w (f 0 j) else 0) = 0 :=
        sum_eq_zero fun j hj => by
          have hf : E (f 0 r) (f 0 j) = false := Bool.eq_false_iff.mpr fun h =>
            (mem_erase.mp hj).1 (((O.chain 0).edge r ((O.card 0).symm ▸ hi') j ((O.card 0).symm ▸ (mem_range.mp (mem_erase.mp hj).2))).mp h)
          simp [hf]
      rw [ite_eq_left hedge, hrest, add_zero]
    have hW_eq : ∑ u ∈ W, (if E (f 0 r) u = true then if u ∈ C_cut then (P : ℚ) * w u else w u else 0) =
        ∑ u ∈ W, (if E (f 0 r) u = true then w u else 0) :=
      sum_congr rfl fun u hu => by simp only [ite_eq_right (hW_not_C u hu)]
    rw [hS_core, hV_core, hW_eq]
    ring
  have hcap : WeightedSD.row q E V w (f 0 r) - mass V w ≤
      (q : ℚ) * w (f 0 (r + 1)) - ((P : ℚ) - 1) * w (f 0 r) := by
    linarith only [hvlow, hrow_S_eq]
  have hstr_r := hstrict (f 0 r) (O.f_mem_V 0 hi')
  exact ⟨hcap, by linarith only [hcap, hstr_r]⟩

/-- **All-Odd-`q` Explicit Petal-Count Upper Bound (`(P - 1) ^ (m - 1) < q ^ m`):**
multiplying `petal_step_surplus_cap` across `r = 0, …, m - 2` with `petal_last_surplus_cap`
proves `(P - 1) ^ (m - 1) < q ^ m` for EVERY odd `q = 2 * m - 1` (with ZERO `Sat`, ZERO `U₁`-flat,
and completely arbitrary exterior `W`!).
In particular: at `q = 3` (`m = 2`), **`P ≤ 9`**; at `q = 5` (`m = 3`), **`P ≤ 12`**;
at `q = 7` (`m = 4`), **`P ≤ 14`**! -/
theorem petal_period_pow_bound (O : BalancedOffsetOrbit q P m m 0 E V B f)
    (free : QFree E V q) (small : SmallerSmallRow q V.card) (bad : ¬SmallRow q E V) :
    (P - 1) ^ (m - 1) < q ^ m := by
  have hP3 : 3 ≤ P := O.hP
  have hm2 : 2 ≤ m := by have := O.hq; have := O.hsum; omega
  obtain ⟨x, xnn, _, xstrict⟩ := strict_witness_of_not_smallRow bad
  have xpos := strict_positive_of_proper_smallRow (fun S ss ne => small.induced free S ss ne)
    x xnn xstrict
  let w := O.symWeight x
  have wpos : ∀ u ∈ V, 0 < w u := O.symWeight_pos xpos
  have wstrict : ∀ u ∈ V, mass V w < WeightedSD.row q E V w u := O.symWeight_row_strict xstrict
  have wsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i) := fun t ht i hi => by
    dsimp only [w]; rw [O.symWeight_f x ht hi, O.symWeight_f x (by omega) hi]
  have hstep : ∀ r < m - 1, ((P : ℚ) - 1) * w (f 0 r) < (q : ℚ) * w (f 0 (r + 1)) :=
    fun r hr => (O.petal_step_surplus_cap free small wsym wpos wstrict hr).2
  have hlast : w (f 0 (m - 1)) < (q : ℚ) * w (f 0 0) :=
    (O.petal_last_surplus_cap free small wsym wpos wstrict).2
  have hPm1_pos : (0 : ℚ) < (P : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP3
    linarith only [this]
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by have := O.hq; omega)
  -- By induction on j ≤ m - 1: ((P - 1) ^ j) * w (f 0 0) ≤ (q ^ j) * w (f 0 j), strict for j ≥ 1!
  have hind : ∀ j ≤ m - 1, 1 ≤ j → ((P : ℚ) - 1) ^ j * w (f 0 0) < (q : ℚ) ^ j * w (f 0 j) := by
    intro j
    induction j with
    | zero => intro _ h1; omega
    | succ j ih =>
      intro hjm _
      by_cases hj0 : j = 0
      · subst hj0; simpa only [pow_one, Nat.zero_add] using hstep 0 (by omega)
      · have hprev := ih (by omega) (by omega)
        have hcur := hstep j (by omega)
        have h1 : ((P : ℚ) - 1) ^ (j + 1) * w (f 0 0) < ((P : ℚ) - 1) * ((q : ℚ) ^ j * w (f 0 j)) := by
          rw [pow_succ', mul_assoc]
          exact mul_lt_mul_of_pos_left hprev hPm1_pos
        have h2 : ((P : ℚ) - 1) * ((q : ℚ) ^ j * w (f 0 j)) < (q : ℚ) ^ (j + 1) * w (f 0 (j + 1)) := by
          have hqpow_pos : (0 : ℚ) < (q : ℚ) ^ j := pow_pos hq_pos j
          have hrew1 : ((P : ℚ) - 1) * ((q : ℚ) ^ j * w (f 0 j)) = (q : ℚ) ^ j * (((P : ℚ) - 1) * w (f 0 j)) := by ring
          have hrew2 : (q : ℚ) ^ (j + 1) * w (f 0 (j + 1)) = (q : ℚ) ^ j * ((q : ℚ) * w (f 0 (j + 1))) := by
            rw [pow_succ]; ring
          rw [hrew1, hrew2]
          exact mul_lt_mul_of_pos_left hcur hqpow_pos
        exact h1.trans h2
  have hchain := hind (m - 1) le_rfl (by omega)
  have hmul_last : (q : ℚ) ^ (m - 1) * w (f 0 (m - 1)) < (q : ℚ) ^ m * w (f 0 0) := by
    have hqpow : (0 : ℚ) < (q : ℚ) ^ (m - 1) := pow_pos hq_pos (m - 1)
    have hpow_eq : (q : ℚ) ^ m = (q : ℚ) ^ (m - 1) * (q : ℚ) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [hpow_eq, mul_assoc]
    exact mul_lt_mul_of_pos_left hlast hqpow
  have htot : ((P : ℚ) - 1) ^ (m - 1) * w (f 0 0) < (q : ℚ) ^ m * w (f 0 0) := hchain.trans hmul_last
  have hw0_pos : 0 < w (f 0 0) := wpos (f 0 0) (O.f_mem_V 0 (by omega))
  have hrat : ((P : ℚ) - 1) ^ (m - 1) < (q : ℚ) ^ m := lt_of_mul_lt_mul_right htot hw0_pos.le
  have hcast : (((P - 1) ^ (m - 1) : ℕ) : ℚ) < ((q ^ m : ℕ) : ℚ) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
    exact hrat
  exact_mod_cast hcast

/-- **Sharp `q = 3` 3-Petal Surplus Cap (`3×` sharper than `strict_atom_floor`):**
for ANY flat 3-petal-symmetric strict row weighting (`row_V(f i, w) = mass V w + ε`),
`S_bridge` and `U₁` jointly cap `ε ≤ min (w (f 0)) (w (f 1))` (vs `ε < 3 * w (f i)` from
`strict_atom_floor`)! -/
theorem petal_q3_flat_surplus_cap (O : BalancedOffsetOrbit 3 3 2 2 0 E V B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ} {ε : ℚ}
    (hsym : ∀ t < 3, ∀ i < 2, w (f t i) = w (f 0 i))
    (hpos : ∀ u ∈ V, 0 < w u)
    (hstrict : ∀ u ∈ V, mass V w < WeightedSD.row 3 E V w u)
    (hflat0 : WeightedSD.row 3 E V w (f 0 0) = mass V w + ε)
    (hflat1 : WeightedSD.row 3 E V w (f 0 1) = mass V w + ε) :
    ε ≤ w (f 0 0) ∧ ε ≤ w (f 0 1) := by
  have h0 := (O.petal_step_surplus_cap free small hsym hpos hstrict (r := 0) (by decide)).1
  have h1 := (O.petal_last_surplus_cap free small hsym hpos hstrict).1
  rw [hflat0] at h0
  rw [hflat1] at h1
  norm_num at h0 h1
  constructor <;> linarith only [h0, h1]

end BalancedOffsetOrbit

#print axioms arc_outW_heavy
#print axioms arc_escape_walk_characterization
#print axioms arc_inA_critical_native_merge
#print axioms arc_smallRow_without_nonuniform_inA
#print axioms arc_q3_bridge_critical_native_merge
#print axioms arc_q3_smallRow_without_bridges
#print axioms arc_bridge_tail_weight_floor
#print axioms arc_bridge_head_weight_floor
#print axioms BalancedOffsetOrbit.reverse
#print axioms BalancedOffsetOrbit.core_SP_symmetry
#print axioms BalancedOffsetOrbit.no_cross_arc_prefix
#print axioms BalancedOffsetOrbit.exists_heavy_offset_outW
#print axioms BalancedOffsetOrbit.offset_native_merge_of_safe_outW
#print axioms BalancedOffsetOrbit.offset_no_module_native_merge
#print axioms BalancedOffsetOrbit.offset_nonuniform_critical_native_merge
#print axioms BalancedOffsetOrbit.offset_smallRow_without_nonuniform_exits
#print axioms BalancedOffsetOrbit.offset_q3_m3_r1_ratio_window
#print axioms BalancedOffsetOrbit.offset_q3_m3_r1_dual_ratio_window
#print axioms BalancedOffsetOrbit.petal_last_surplus_cap
#print axioms BalancedOffsetOrbit.petal_step_surplus_cap
#print axioms BalancedOffsetOrbit.petal_period_pow_bound
#print axioms BalancedOffsetOrbit.petal_q3_flat_surplus_cap

end LeanCH.BR.Closure.Factor2aUnifiedNativeMerge
