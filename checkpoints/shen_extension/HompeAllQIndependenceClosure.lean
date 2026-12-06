import checkpoints.shen_extension.HompeAndKernelShellBridge

/-!
# Hompe's All-`q` Independence Theorem (`α ≤ (q + 1) / 2 → CH`, arXiv:1908.02902)
# and All-`q` Shortest-`(q + 1)`-Cycle Exterior Independent Vertex Catalog Rules
# (`HompeAllQIndependenceClosure.lean`)

Complete, zero-`sorry`, zero-`native_decide`, zero-`nlinarith`, `autoImplicit = false` Lean 4.35.0
formalization of Patrick Hompe's full theorem (*Discrete Mathematics* 343(12), 2020;
arXiv:1908.02902) natively on `CH.Digraph` + `Finset ℕ` + `QFree D V q`, extending
`IndependenceAndGirthCatalog` (Module #23) and `HompeAndKernelShellBridge` (Module #25):

## Headline Results
1. **Hompe's Lemma 2.1 (`acyclic_short_path_to_sink`):**
   In any acyclic induced subgraph `H ⊆ V` with `¬HasIndepSet D H (k + 1)` (`1 ≤ k`), every
   vertex `u ∈ H` has a directed walk in `H` of length `≤ 2 * k - 1` to a sink of `H`.
2. **Hompe's Lemma 2.2 & Layer-Pair Packing (`hompe_odd_layer_structure`):**
   For every `α ≥ 3`, `QFree D V (2 * α - 1)`, `¬HasIndepSet D V (α + 1)`, and minimum out-degree
   vertex `v ∈ V` (`|outN D V v| = d > 0`):
   - Every odd remainder `S_{2k+1}` (`k < α - 1`) has a unique sink `v_k` with `outN D V v_k ⊆ N^-_{2k+1}`,
   - `|V \ S_{2α-3}| ≥ (2 * α - 2) * d + 1`,
   - `outN D V v` is acyclic, and `S_{2α-3}` is a transitive tournament.
3. **Hompe's Theorem 2.2 (Odd `q = 2α - 1`, `hompe_indep_odd_q`) & Theorem 2.1 (Even `q = 2α`, `hompe_indep_even_q`):**
   Closes BOTH parity regimes for ALL `α ≥ 3`, combining with `lichiardopol_q3` and
   `lichiardopol_q4` (Module #23) to yield **`hompe_indep_all_q`**:
   for EVERY `q ≥ 3`, EVERY nonempty `QFree D V q` carrier with `0 < r`,
   `∀ x ∈ V, r ≤ (outN D V x).card`, and `V.card ≤ q * r` satisfies
   **`HasIndepSet D V ((q + 1) / 2 + 1)`**!
4. **Pass 3 `CHGraphFamilies` Catalog Rules & Unpacked `OutForkDefect` Witnesses (ALL `q ≥ 3`):**
   - `carrier_hompe_indep` & `carrier_hompe_indep_witness` (`ch_family_split_result` feeding
     `OutForkDefect` for ALL `q ≥ 3`!),
   - `carrier_all_q_cycle_exterior_indep` (every shortest `(q + 1)`-cycle `Cycle D V q C` has an
     exterior independent vertex `x ∈ I ∩ (V \ C)` for ALL `q ≥ 3`, unconditionally paired with
     `carrier_exists_exact_cycle_q_plus_one` at `r = q + 1, q + 2`!),
   - `bad_hompe_indep` (root `Bad c`) and `terminal_hompe_indep` (`ShenRootedKernel.Terminal`,
     live on `kernelTerminal` across all 16 Capstone leaves!).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.HompeAllQIndependenceClosure

open Finset BRq2 BRq3 BR45 CHRuleCatalog BankRefinementReplay ShenCycleSuccessor ShenRootedKernel
open IndependenceAndGirthCatalog HompeAndKernelShellBridge

private theorem eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim

private theorem qfree_of_le {D : CH.Digraph} {V : Finset ℕ} {q₁ q₂ : ℕ}
    (hle : q₁ ≤ q₂) (free : QFree D V q₂) : QFree D V q₁ :=
  fun v L hL1 hLq1 w => free v L hL1 (hLq1.trans hle) w

/-! ### 1. Acyclic Sink & Hompe's Lemma 2.1 (`acyclic_short_path_to_sink`) -/

/-- Any nonempty acyclic finite subgraph `H` has a sink (`∀ y ∈ H, D s y ≠ true`). -/
theorem acyclic_has_sink {D : CH.Digraph} {H : Finset ℕ} (hne : H.Nonempty)
    (hacyc : ∀ x ∈ H, ∀ L, 1 ≤ L → ¬Walk D H x x L) :
    ∃ s ∈ H, ∀ y ∈ H, D s y ≠ true := by
  classical
  by_contra hnosink
  push Not at hnosink
  have hnext : ∀ x, x ∈ H → ∃ y ∈ H, D x y = true := fun x hx => by
    obtain ⟨y, hyH, hxy⟩ := hnosink x hx
    exact ⟨y, hyH, by cases h : D x y <;> simp_all⟩
  obtain ⟨v₀, hv₀⟩ := hne
  let step : ℕ → ℕ := fun x => if hx : x ∈ H then (hnext x hx).choose else x
  have hstep_eq : ∀ x (hx : x ∈ H), step x = (hnext x hx).choose := fun x hx => by
    dsimp only [step]; split_ifs; rfl
  let seq : ℕ → ℕ := fun n => step^[n] v₀
  have hseqH : ∀ n, seq n ∈ H := fun n => by
    induction n with
    | zero => exact hv₀
    | succ n ih =>
      dsimp only [seq]
      rw [Function.iterate_succ_apply', hstep_eq _ ih]
      exact (hnext _ ih).choose_spec.1
  have hseqE : ∀ n, D (seq n) (seq (n + 1)) = true := fun n => by
    dsimp only [seq]
    rw [Function.iterate_succ_apply', hstep_eq _ (hseqH n)]
    exact (hnext _ (hseqH n)).choose_spec.2
  have hwalk : ∀ a d, Walk D H (seq a) (seq (a + d)) d := fun a d => by
    induction d generalizing a with
    | zero => exact Walk.refl (seq a)
    | succ d ih =>
      have h1 := Walk.step (hseqH (a + 1)) (hseqE a) (ih (a + 1))
      simpa only [show a + 1 + d = a + (d + 1) by omega] using h1
  have hnotinj : ¬Set.InjOn seq (range (H.card + 1) : Set ℕ) := by
    intro hinj
    have hsub : (range (H.card + 1)).image seq ⊆ H := by
      intro y hy
      obtain ⟨t, _, rfl⟩ := mem_image.mp hy
      exact hseqH t
    have hcard := card_le_card hsub
    rw [card_image_of_injOn hinj, card_range] at hcard
    omega
  unfold Set.InjOn at hnotinj
  push Not at hnotinj
  obtain ⟨i, _, j, _, heq, hneij⟩ := hnotinj
  rcases lt_trichotomy i j with hij | rfl | hji
  · have w := hwalk i (j - i)
    rw [show i + (j - i) = j by omega, ← heq] at w
    exact hacyc (seq i) (hseqH i) (j - i) (by omega) w
  · exact hneij rfl
  · have w := hwalk j (i - j)
    rw [show j + (i - j) = i by omega, heq] at w
    exact hacyc (seq j) (hseqH j) (i - j) (by omega) w

private theorem walk_sub_of_fun {D : CH.Digraph} {H : Finset ℕ} {f : ℕ → ℕ} {L : ℕ}
    (hfH : ∀ i ≤ L, f i ∈ H) (hfe : ∀ i < L, D (f i) (f (i + 1)) = true)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) :
    Walk D H (f a) (f b) (b - a) := by
  suffices h : ∀ d, ∀ a, a + d ≤ L → Walk D H (f a) (f (a + d)) d by
    simpa only [Nat.add_sub_cancel' hab] using h (b - a) a (by omega)
  intro d
  induction d with
  | zero => intro a _; simpa only [Nat.add_zero] using Walk.refl (f a)
  | succ d ih =>
    intro a had
    have w := Walk.step (hfH (a + 1) (by omega)) (hfe a (by omega)) (ih (a + 1) (by omega))
    simpa only [show a + 1 + d = a + (d + 1) by omega] using w

/-- **Hompe's Lemma 2.1 (arXiv:1908.02902):**
In any acyclic finite subgraph `H` with `¬HasIndepSet D H (k + 1)` (`1 ≤ k`, i.e. `α(H) ≤ k`),
every vertex `u ∈ H` has a directed walk in `H` of length `≤ 2 * k - 1` to a sink of `H`. -/
theorem acyclic_short_path_to_sink {D : CH.Digraph} {H : Finset ℕ} {k : ℕ}
    (hk : 1 ≤ k) (hacyc : ∀ x ∈ H, ∀ L, 1 ≤ L → ¬Walk D H x x L)
    (hno : ¬HasIndepSet D H (k + 1)) {u : ℕ} (hu : u ∈ H) :
    ∃ s ∈ H, (∀ y ∈ H, D s y ≠ true) ∧ ∃ L ≤ 2 * k - 1, Walk D H u s L := by
  classical
  let R := H.filter (fun x => ∃ L, Walk D H u x L)
  have hRH : R ⊆ H := filter_subset _ H
  have huR : u ∈ R := mem_filter.mpr ⟨hu, 0, Walk.refl u⟩
  have hR_acyc : ∀ x ∈ R, ∀ L, 1 ≤ L → ¬Walk D R x x L :=
    fun x hx L hL w => hacyc x (hRH hx) L hL (w.mono hRH)
  obtain ⟨s₀, hs₀R, hs₀_sinkR⟩ := acyclic_has_sink ⟨u, huR⟩ hR_acyc
  obtain ⟨hs₀H, L₀, w₀⟩ := mem_filter.mp hs₀R
  have hs₀_sinkH : ∀ y ∈ H, D s₀ y ≠ true := by
    intro y hyH hs₀y
    have hyR : y ∈ R := mem_filter.mpr ⟨hyH, L₀ + 1, w₀.append (Walk.step hyH hs₀y (Walk.refl y))⟩
    exact hs₀_sinkR y hyR hs₀y
  have hex : ∃ L, ∃ s ∈ H, (∀ y ∈ H, D s y ≠ true) ∧ Walk D H u s L :=
    ⟨L₀, s₀, hs₀H, hs₀_sinkH, w₀⟩
  let L := Nat.find hex
  obtain ⟨s, hsH, hs_sink, w⟩ := Nat.find_spec hex
  have hL_min : ∀ m < L, ¬∃ t ∈ H, (∀ y ∈ H, D t y ≠ true) ∧ Walk D H u t m :=
    fun m hm => Nat.find_min hex hm
  refine ⟨s, hsH, hs_sink, L, ?_, w⟩
  by_contra hbig
  have h2kL : 2 * k ≤ L := by omega
  obtain ⟨f, hf0, hfL, hfe⟩ := w.toFun
  have hfH : ∀ i ≤ L, f i ∈ H := fun i hi => by
    by_cases hi0 : i = 0
    · rw [hi0, hf0]; exact hu
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using (hfe (i - 1) (by omega)).1
  have hfe' : ∀ i < L, D (f i) (f (i + 1)) = true := fun i hi => (hfe i hi).2
  have hinj : ∀ i ≤ L, ∀ j ≤ L, f i = f j → i = j := by
    intro i hi j hj heq
    by_contra hne
    rcases lt_trichotomy i j with hij | rfl | hji
    · have wc := walk_sub_of_fun hfH hfe' hij.le hj
      rw [← heq] at wc
      exact hacyc (f i) (hfH i hi) (j - i) (by omega) wc
    · exact hne rfl
    · have wc := walk_sub_of_fun hfH hfe' hji.le hi
      rw [heq] at wc
      exact hacyc (f j) (hfH j hj) (i - j) (by omega) wc
  have hno_arc : ∀ i ≤ L, ∀ j ≤ L, (j ≤ i ∨ i + 2 ≤ j) → D (f i) (f j) = false := by
    intro i hi j hj hcase
    cases harc : D (f i) (f j)
    · rfl
    · exfalso
      rcases hcase with hji | hfwd
      · by_cases heq : j = i
        · rw [heq] at harc
          exact hacyc (f i) (hfH i hi) 1 le_rfl (Walk.step (hfH i hi) harc (Walk.refl (f i)))
        · have wback := walk_sub_of_fun hfH hfe' hji hi
          have wc := Walk.step (hfH j hj) harc wback
          exact hacyc (f i) (hfH i hi) (i - j + 1) (by omega) wc
      · have w1 := walk_sub_of_fun hfH hfe' (Nat.zero_le i) hi
        have w2 := walk_sub_of_fun hfH hfe' hj le_rfl
        rw [hf0] at w1
        rw [hfL] at w2
        have wshort := w1.append (Walk.step (hfH j hj) harc w2)
        have hlen : i + (L - j + 1) < L := by omega
        exact hL_min (i + (L - j + 1)) hlen ⟨s, hsH, hs_sink, wshort⟩
  let T := (range (k + 1)).image (fun t => f (2 * t))
  apply hno
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact hfH (2 * t) (by have := mem_range.mp ht; omega)
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    have ha_lt : a < k + 1 := mem_range.mp ha
    have hb_lt : b < k + 1 := mem_range.mp hb
    apply hno_arc (2 * a) (by omega) (2 * b) (by omega)
    omega
  · have hTinj : Set.InjOn (fun t => f (2 * t)) (range (k + 1) : Set ℕ) := by
      intro a ha b hb heq
      have ha_lt : a < k + 1 := mem_range.mp ha
      have hb_lt : b < k + 1 := mem_range.mp hb
      have := hinj (2 * a) (by omega) (2 * b) (by omega) heq
      omega
    rw [card_image_of_injOn hTinj, card_range]

/-! ### 2. Hompe's In-Distance Layer Decomposition & Lemma 2.2 -/

section HompeLayers

open Classical

private noncomputable def inBall (D : CH.Digraph) (V : Finset ℕ) (v : ℕ) (i : ℕ) : Finset ℕ :=
  V.filter (fun u => ∃ k ≤ i, Walk D V u v k)

private noncomputable def inLayer (D : CH.Digraph) (V : Finset ℕ) (v : ℕ) (i : ℕ) : Finset ℕ :=
  match i with
  | 0 => {v}
  | j + 1 => inBall D V v (j + 1) \ inBall D V v j

private noncomputable def remSet (D : CH.Digraph) (V : Finset ℕ) (v : ℕ) (i : ℕ) : Finset ℕ :=
  V \ (outN D V v ∪ inBall D V v i)

private noncomputable def sinkSet (D : CH.Digraph) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun u => ∀ y ∈ S, D u y ≠ true)

private theorem inBall_sub (D : CH.Digraph) (V : Finset ℕ) (v i : ℕ) :
    inBall D V v i ⊆ V := filter_subset _ V

private theorem inBall_mono {D : CH.Digraph} {V : Finset ℕ} {v i j : ℕ} (hij : i ≤ j) :
    inBall D V v i ⊆ inBall D V v j := by
  intro u hu
  obtain ⟨huV, k, hki, w⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨huV, k, hki.trans hij, w⟩

private theorem inBall_zero {D : CH.Digraph} {V : Finset ℕ} {v : ℕ} (hv : v ∈ V) :
    inBall D V v 0 = {v} := by
  ext u
  simp only [inBall, mem_filter, mem_singleton]
  constructor
  · rintro ⟨_, k, hk0, w⟩
    have h0 : k = 0 := by omega
    rcases h0 with rfl
    cases w
    rfl
  · rintro h
    rw [h]
    exact ⟨hv, 0, le_rfl, Walk.refl v⟩

private theorem self_mem_inBall {D : CH.Digraph} {V : Finset ℕ} {v : ℕ} (hv : v ∈ V) (i : ℕ) :
    v ∈ inBall D V v i :=
  mem_filter.mpr ⟨hv, 0, Nat.zero_le i, Walk.refl v⟩

private theorem inN_sub_inBall_one {D : CH.Digraph} {V : Finset ℕ} {v : ℕ} (hv : v ∈ V) :
    inN D V v ⊆ inBall D V v 1 := by
  intro u hu
  obtain ⟨huV, huv⟩ := mem_inN.mp hu
  exact mem_filter.mpr ⟨huV, 1, le_rfl, Walk.step hv huv (Walk.refl v)⟩

private theorem step_mem_inBall {D : CH.Digraph} {V : Finset ℕ} {v i u w : ℕ}
    (huV : u ∈ V) (hw : w ∈ inBall D V v i) (huw : D u w = true) :
    u ∈ inBall D V v (i + 1) := by
  obtain ⟨hwV, k, hki, p⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨huV, k + 1, by omega, Walk.step hwV huw p⟩

private theorem inLayer_eq_sdiff {D : CH.Digraph} {V : Finset ℕ} {v n : ℕ} (hn : 1 ≤ n) :
    inLayer D V v n = inBall D V v n \ inBall D V v (n - 1) := by
  cases n with
  | zero => omega
  | succ m => rfl

private theorem inLayer_sub_inBall {D : CH.Digraph} {V : Finset ℕ} {v : ℕ} (hv : v ∈ V) :
    ∀ i, inLayer D V v i ⊆ inBall D V v i
  | 0 => by rw [inLayer, inBall_zero hv]
  | j + 1 => sdiff_subset

private theorem inLayer_disjoint_prev {D : CH.Digraph} {V : Finset ℕ} {v j : ℕ} :
    Disjoint (inLayer D V v (j + 1)) (inBall D V v j) :=
  disjoint_sdiff_self_left

private theorem card_inBall_succ {D : CH.Digraph} {V : Finset ℕ} {v j : ℕ} :
    (inBall D V v (j + 1)).card = (inBall D V v j).card + (inLayer D V v (j + 1)).card := by
  have h := card_sdiff_add_card_eq_card (inBall_mono (D := D) (V := V) (v := v) (Nat.le_succ j))
  change (inLayer D V v (j + 1)).card + (inBall D V v j).card = (inBall D V v (j + 1)).card at h
  omega

private theorem remSet_sub (D : CH.Digraph) (V : Finset ℕ) (v i : ℕ) :
    remSet D V v i ⊆ V := sdiff_subset

private theorem remSet_anti {D : CH.Digraph} {V : Finset ℕ} {v i j : ℕ} (hij : i ≤ j) :
    remSet D V v j ⊆ remSet D V v i := by
  intro u hu
  obtain ⟨huV, hnot⟩ := mem_sdiff.mp hu
  refine mem_sdiff.mpr ⟨huV, fun hin => hnot ?_⟩
  rcases mem_union.mp hin with h1 | h2
  · exact mem_union_left _ h1
  · exact mem_union_right _ (inBall_mono hij h2)

private theorem remSet_nonadj_v {D : CH.Digraph} {V : Finset ℕ} {v i u : ℕ}
    (hv : v ∈ V) (hi : 1 ≤ i) (hu : u ∈ remSet D V v i) :
    u ≠ v ∧ D v u = false ∧ D u v = false := by
  obtain ⟨huV, hnot⟩ := mem_sdiff.mp hu
  refine ⟨fun heq => hnot (mem_union_right _ (by rw [heq]; exact self_mem_inBall hv i)), ?_, ?_⟩
  · apply eq_false_of_ne_true
    intro hvu
    exact hnot (mem_union_left _ (mem_outN.mpr ⟨huV, hvu⟩))
  · apply eq_false_of_ne_true
    intro huv
    exact hnot (mem_union_right _ (inBall_mono hi (inN_sub_inBall_one hv (mem_inN.mpr ⟨huV, huv⟩))))

private theorem outN_v_disjoint_inBall {D : CH.Digraph} {V : Finset ℕ} {q v i : ℕ}
    (free : QFree D V q) (hiq : i + 1 ≤ q) :
    Disjoint (outN D V v) (inBall D V v i) := by
  rw [disjoint_left]
  intro w hw_out hw_in
  obtain ⟨hwV, hvw⟩ := mem_outN.mp hw_out
  obtain ⟨_, k, hki, p⟩ := mem_filter.mp hw_in
  exact free v (k + 1) (by omega) (by omega) (Walk.step hwV hvw p)

private theorem outN_v_hits_remSet {D : CH.Digraph} {V : Finset ℕ} {q d v i : ℕ}
    (hq : 1 ≤ q) (free : QFree D V q) (hiq : i + 2 ≤ q)
    (hvdeg : (outN D V v).card = d) (hmin : ∀ x ∈ V, d ≤ (outN D V x).card)
    {w : ℕ} (hw : w ∈ outN D V v) :
    ∃ y ∈ remSet D V v i, D w y = true := by
  obtain ⟨hwV, hvw⟩ := mem_outN.mp hw
  by_contra hnone
  push Not at hnone
  have hsub : outN D V w ⊆ (outN D V v).erase w := by
    intro y hy
    obtain ⟨hyV, hwy⟩ := mem_outN.mp hy
    refine mem_erase.mpr ⟨fun heq => loopfree free hq hwV (heq ▸ hwy), ?_⟩
    by_contra hy_not_out
    have hy_in : y ∈ inBall D V v i := by
      by_contra hy_not_in
      have hy_rem : y ∈ remSet D V v i :=
        mem_sdiff.mpr ⟨hyV, fun hu => (mem_union.mp hu).elim hy_not_out hy_not_in⟩
      exact hnone y hy_rem hwy
    obtain ⟨_, k, hki, p⟩ := mem_filter.mp hy_in
    exact free v (k + 2) (by omega) (by omega) (Walk.step hwV hvw (Walk.step hyV hwy p))
  have hd : 0 < d := by rw [← hvdeg]; exact card_pos.mpr ⟨w, hw⟩
  have hle := (hmin w hwV).trans (card_le_card hsub)
  rw [card_erase_of_mem hw, hvdeg] at hle
  omega

private theorem outN_sink_sub {D : CH.Digraph} {V : Finset ℕ} {v i u : ℕ}
    (hi : 1 ≤ i) (hu : u ∈ sinkSet D (remSet D V v i)) :
    outN D V u ⊆ outN D V v ∪ inLayer D V v i := by
  obtain ⟨hu_rem, hu_sink⟩ := mem_filter.mp hu
  obtain ⟨huV, hu_not⟩ := mem_sdiff.mp hu_rem
  intro w hw
  obtain ⟨hwV, huw⟩ := mem_outN.mp hw
  by_cases hw_out : w ∈ outN D V v
  · exact mem_union_left _ hw_out
  · apply mem_union_right
    have hw_in : w ∈ inBall D V v i := by
      by_contra hw_not_in
      have hw_rem : w ∈ remSet D V v i :=
        mem_sdiff.mpr ⟨hwV, fun hu' => (mem_union.mp hu').elim hw_out hw_not_in⟩
      exact hu_sink w hw_rem huw
    have hw_not_prev : w ∉ inBall D V v (i - 1) := by
      intro hprev
      have hu_in : u ∈ inBall D V v i := by
        simpa only [Nat.sub_add_cancel hi] using step_mem_inBall huV hprev huw
      exact hu_not (mem_union_right _ hu_in)
    rw [inLayer_eq_sdiff hi]
    exact mem_sdiff.mpr ⟨hw_in, hw_not_prev⟩

private theorem no_indep_of_stable_add {D : CH.Digraph} {V S A : Finset ℕ} {m : ℕ}
    (hSV : S ⊆ V) (hAV : A ⊆ V) (hdisj : Disjoint A S)
    (hAind : ∀ a ∈ A, ∀ b ∈ A, D a b = false)
    (hAS : ∀ a ∈ A, ∀ s ∈ S, D a s = false ∧ D s a = false)
    (hno : ¬HasIndepSet D V (m + A.card)) :
    ¬HasIndepSet D S m := by
  rintro ⟨I, ⟨hIS, hIind⟩, hIcard⟩
  apply hno
  refine ⟨A ∪ I, ⟨union_subset hAV (hIS.trans hSV), ?_⟩, ?_⟩
  · intro x hx y hy
    rcases mem_union.mp hx with hxA | hxI <;> rcases mem_union.mp hy with hyA | hyI
    · exact hAind x hxA y hyA
    · exact (hAS x hxA y (hIS hyI)).1
    · exact (hAS y hyA x (hIS hxI)).2
    · exact hIind x hxI y hyI
  · rw [card_union_of_disjoint (disjoint_of_subset_right hIS hdisj)]
    omega

/-- **Hompe's Lemma 2.2 + Layer-Pair Packing + Transitive-Tournament Tail (`α ≥ 3`):**
For `α ≥ 3`, `QFree D V (2 * α - 1)`, `¬HasIndepSet D V (α + 1)`, and minimum out-degree vertex
`v ∈ V` (`|outN D V v| = d > 0`), with `p = 2 * α - 3`:
1. `(V \ remSet D V v p).card ≥ (2 * α - 2) * d + 1`,
2. `outN D V v` is acyclic (hence has a sink `u ∈ outN D V v`),
3. `remSet D V v p` is a tournament (`∀ x y ∈ S_p, x ≠ y → D x y = true ∨ D y x = true`). -/
private theorem hompe_core_structure {D : CH.Digraph} {V : Finset ℕ} {α d v : ℕ}
    (hα : 3 ≤ α) (free : QFree D V (2 * α - 1)) (hno : ¬HasIndepSet D V (α + 1))
    (hd : 0 < d) (hv : v ∈ V) (hmin : ∀ x ∈ V, d ≤ (outN D V x).card)
    (hvdeg : (outN D V v).card = d) :
    let p := 2 * α - 3
    (2 * α - 2) * d + 1 ≤ (V \ remSet D V v p).card ∧
    (∀ x ∈ outN D V v, ∀ L, 1 ≤ L → ¬Walk D (outN D V v) x x L) ∧
    (∀ x ∈ remSet D V v p, ∀ y ∈ remSet D V v p, x ≠ y → D x y = true ∨ D y x = true) := by
  intro p
  have hq1 : 1 ≤ 2 * α - 1 := by omega
  have hvv : D v v = false := eq_false_of_ne_true (loopfree free hq1 hv)
  -- Every remSet i (i ≥ 1) has α(S_i) ≤ α - 1 and is acyclic
  have hno_rem : ∀ i, 1 ≤ i → ¬HasIndepSet D (remSet D V v i) α := fun i hi => by
    have h := no_indep_of_stable_add (V := V) (S := remSet D V v i) (A := {v}) (m := α)
      (remSet_sub D V v i) (singleton_subset_iff.mpr hv)
      (disjoint_singleton_left.mpr fun hv' => (remSet_nonadj_v hv hi hv').1 rfl)
      (fun a ha b hb => by rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact hvv)
      (fun a ha s hs => by rw [mem_singleton.mp ha]; exact (remSet_nonadj_v hv hi hs).2)
      (by simpa only [card_singleton] using hno)
    exact h
  have hacyc_rem : ∀ i, 1 ≤ i → ∀ x ∈ remSet D V v i, ∀ L, 1 ≤ L →
      ¬Walk D (remSet D V v i) x x L := fun i hi =>
    acyclic_of_qfree_no_indep (by omega : 2 ≤ α) free (remSet_sub D V v i) (hno_rem i hi)
  -- Z = vertices in S_1 with outN(u) = outN(v)
  let Z := (remSet D V v 1).filter (fun u => outN D V u = outN D V v)
  have hZ_sub_rem : ∀ i, i + 1 ≤ 2 * α - 1 → Z ⊆ remSet D V v i := by
    intro i hiq u hu
    obtain ⟨hu1, hu_eq⟩ := mem_filter.mp hu
    obtain ⟨huV, hu_not1⟩ := mem_sdiff.mp hu1
    refine mem_sdiff.mpr ⟨huV, fun hin => ?_⟩
    rcases mem_union.mp hin with hout | hbin
    · exact hu_not1 (mem_union_left _ hout)
    · obtain ⟨_, k, hki, w⟩ := mem_filter.mp hbin
      cases w with
      | refl => exact hu_not1 (mem_union_right _ (self_mem_inBall hv 1))
      | @step _ y _ m hyV huy tail =>
        have hy_outv : y ∈ outN D V v := hu_eq ▸ mem_outN.mpr ⟨hyV, huy⟩
        exact free v (m + 1) (by omega) (by omega) (Walk.step hyV (mem_outN.mp hy_outv).2 tail)
  -- Vp k = sinks of S_{2k+1} outside Z (for k < α - 1)
  let Vp : ℕ → Finset ℕ := fun k => sinkSet D (remSet D V v (2 * k + 1)) \ Z
  have hVp_sub_sink : ∀ k, Vp k ⊆ sinkSet D (remSet D V v (2 * k + 1)) := fun _ => sdiff_subset
  have hVp_sub_rem : ∀ k, Vp k ⊆ remSet D V v (2 * k + 1) :=
    fun k => (hVp_sub_sink k).trans (filter_subset _ _)
  have hVp_in_layer : ∀ k, Vp k ⊆ inLayer D V v (2 * k + 2) := by
    intro k u hu
    obtain ⟨hu_sink, hu_notZ⟩ := mem_sdiff.mp hu
    have hu_rem : u ∈ remSet D V v (2 * k + 1) := (mem_filter.mp hu_sink).1
    have huV : u ∈ V := remSet_sub D V v _ hu_rem
    have hout_sub := outN_sink_sub (by omega : 1 ≤ 2 * k + 1) hu_sink
    have hhit : ∃ w ∈ inLayer D V v (2 * k + 1), D u w = true := by
      by_contra hnone
      push Not at hnone
      have hsub_v : outN D V u ⊆ outN D V v := by
        intro w hw
        rcases mem_union.mp (hout_sub hw) with h1 | h2
        · exact h1
        · exact (hnone w h2 (mem_outN.mp hw).2).elim
      have heq : outN D V u = outN D V v :=
        eq_of_subset_of_card_le hsub_v (by rw [hvdeg]; exact hmin u huV)
      have hu1 : u ∈ remSet D V v 1 := remSet_anti (by omega : 1 ≤ 2 * k + 1) hu_rem
      exact hu_notZ (mem_filter.mpr ⟨hu1, heq⟩)
    obtain ⟨w, hwL, huw⟩ := hhit
    have hwB : w ∈ inBall D V v (2 * k + 1) := inLayer_sub_inBall hv _ hwL
    have huB : u ∈ inBall D V v (2 * k + 2) := step_mem_inBall huV hwB huw
    have hu_notB : u ∉ inBall D V v (2 * k + 1) :=
      fun h => (mem_sdiff.mp hu_rem).2 (mem_union_right _ h)
    exact mem_sdiff.mpr ⟨huB, hu_notB⟩
  -- Every Vp k (k < α - 1) is nonempty!
  have hVp_ne : ∀ k < α - 1, (Vp k).Nonempty := by
    intro k hk
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    obtain ⟨w, hw⟩ := card_pos.mp (by rw [hvdeg]; exact hd : 0 < (outN D V v).card)
    obtain ⟨y, hyS, hwy⟩ := outN_v_hits_remSet hq1 free (by omega : (2 * k + 1) + 2 ≤ 2 * α - 1)
      hvdeg hmin hw
    obtain ⟨s, hsS, hs_sink, L, hLle, wy⟩ :=
      acyclic_short_path_to_sink (k := α - 1) (by omega)
        (hacyc_rem (2 * k + 1) (by omega)) (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ α)] using hno_rem (2 * k + 1) (by omega)) hyS
    have hs_in_sink : s ∈ sinkSet D (remSet D V v (2 * k + 1)) := mem_filter.mpr ⟨hsS, hs_sink⟩
    have hsZ : s ∈ Z := by
      by_contra hnotZ
      have hmem : s ∈ Vp k := mem_sdiff.mpr ⟨hs_in_sink, hnotZ⟩
      rw [hne] at hmem
      exact notMem_empty s hmem
    have hsw : D s w = true := by
      have heq := (mem_filter.mp hsZ).2
      exact (mem_outN.mp (heq.symm ▸ hw)).2
    have hwalk_V : Walk D V y s L := wy.mono (remSet_sub D V v _)
    have hwV : w ∈ V := (mem_outN.mp hw).1
    have hyV : y ∈ V := remSet_sub D V v _ hyS
    have wc := Walk.step hyV hwy (hwalk_V.append (Walk.step hwV hsw (Walk.refl w)))
    exact free w (L + 2) (by omega) (by omega) wc
  -- Pairwise disjointness and independence of H = {v} ∪ Z ∪ ⋃_{k < α - 1} Vp k
  let U := (range (α - 1)).biUnion Vp
  have hVp_disj : ∀ k₁ < α - 1, ∀ k₂ < α - 1, k₁ ≠ k₂ → Disjoint (Vp k₁) (Vp k₂) := by
    intro k₁ _ k₂ _ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this k₂ ‹_› k₁ ‹_› hne.symm (by omega)).symm
    rw [disjoint_left]
    intro x hx1 hx2
    have hxB : x ∈ inBall D V v (2 * k₂ + 1) :=
      inBall_mono (by omega : 2 * k₁ + 2 ≤ 2 * k₂ + 1) (inLayer_sub_inBall hv _ (hVp_in_layer k₁ hx1))
    exact (mem_sdiff.mp (hVp_sub_rem k₂ hx2)).2 (mem_union_right _ hxB)
  have hdisj_ZU : Disjoint Z U := by
    rw [disjoint_left]
    intro x hxZ hxU
    obtain ⟨k, _, hxk⟩ := mem_biUnion.mp hxU
    exact (mem_sdiff.mp hxk).2 hxZ
  have hv_notZU : v ∉ Z ∪ U := by
    intro h
    rcases mem_union.mp h with hZ | hU
    · exact (remSet_nonadj_v hv le_rfl (filter_subset _ _ hZ)).1 rfl
    · obtain ⟨k, _, hxk⟩ := mem_biUnion.mp hU
      exact (remSet_nonadj_v hv (by omega : 1 ≤ 2 * k + 1) (hVp_sub_rem k hxk)).1 rfl
  let H := insert v (Z ∪ U)
  have hH_ind : IndepSet D V H := by
    refine ⟨?_, ?_⟩
    · refine insert_subset hv (union_subset ((filter_subset _ _).trans (remSet_sub D V v 1)) ?_)
      intro x hx
      obtain ⟨k, _, hxk⟩ := mem_biUnion.mp hx
      exact remSet_sub D V v _ (hVp_sub_rem k hxk)
    · intro x hx y hy
      have hrem1_of_ZU : ∀ z ∈ Z ∪ U, z ∈ remSet D V v 1 := fun z hz => by
        rcases mem_union.mp hz with hZ | hU
        · exact (mem_filter.mp hZ).1
        · obtain ⟨k, _, hzk⟩ := mem_biUnion.mp hU
          exact remSet_anti (by omega : 1 ≤ 2 * k + 1) (hVp_sub_rem k hzk)
      rcases mem_insert.mp hx with rfl | hxZU <;> rcases mem_insert.mp hy with rfl | hyZU
      · exact hvv
      · exact (remSet_nonadj_v hv le_rfl (hrem1_of_ZU y hyZU)).2.1
      · exact (remSet_nonadj_v hv le_rfl (hrem1_of_ZU x hxZU)).2.2
      · rcases mem_union.mp hxZU with hxZ | hxU <;> rcases mem_union.mp hyZU with hyZ | hyU
        · apply eq_false_of_ne_true; intro hxy
          have hy_outv : y ∈ outN D V v :=
            (mem_filter.mp hxZ).2 ▸ mem_outN.mpr ⟨remSet_sub D V v 1 (hrem1_of_ZU y (mem_union_left _ hyZ)), hxy⟩
          exact (mem_sdiff.mp (hrem1_of_ZU y (mem_union_left _ hyZ))).2 (mem_union_left _ hy_outv)
        · apply eq_false_of_ne_true; intro hxy
          have hy_outv : y ∈ outN D V v :=
            (mem_filter.mp hxZ).2 ▸ mem_outN.mpr ⟨remSet_sub D V v 1 (hrem1_of_ZU y (mem_union_right _ hyU)), hxy⟩
          exact (mem_sdiff.mp (hrem1_of_ZU y (mem_union_right _ hyU))).2 (mem_union_left _ hy_outv)
        · obtain ⟨k, hk, hxk⟩ := mem_biUnion.mp hxU
          have hklt : k < α - 1 := mem_range.mp hk
          have hy_rem : y ∈ remSet D V v (2 * k + 1) := hZ_sub_rem (2 * k + 1) (by omega) hyZ
          exact eq_false_of_ne_true ((mem_filter.mp (hVp_sub_sink k hxk)).2 y hy_rem)
        · obtain ⟨k₁, hk₁, hxk₁⟩ := mem_biUnion.mp hxU
          obtain ⟨k₂, hk₂, hyk₂⟩ := mem_biUnion.mp hyU
          rcases le_or_gt k₁ k₂ with hle | hgt
          · have hy_rem : y ∈ remSet D V v (2 * k₁ + 1) :=
              remSet_anti (by omega : 2 * k₁ + 1 ≤ 2 * k₂ + 1) (hVp_sub_rem k₂ hyk₂)
            exact eq_false_of_ne_true ((mem_filter.mp (hVp_sub_sink k₁ hxk₁)).2 y hy_rem)
          · apply eq_false_of_ne_true; intro hxy
            have hyB : y ∈ inBall D V v (2 * k₂ + 2) := inLayer_sub_inBall hv _ (hVp_in_layer k₂ hyk₂)
            have hyB' : y ∈ inBall D V v (2 * k₁) := inBall_mono (by omega : 2 * k₂ + 2 ≤ 2 * k₁) hyB
            have hxB : x ∈ inBall D V v (2 * k₁ + 1) :=
              step_mem_inBall (remSet_sub D V v _ (hVp_sub_rem k₁ hxk₁)) hyB' hxy
            exact (mem_sdiff.mp (hVp_sub_rem k₁ hxk₁)).2 (mem_union_right _ hxB)
  have hH_le : H.card ≤ α := by
    by_contra hbig
    exact hno ⟨H, hH_ind, by omega⟩
  have hU_card : U.card = ∑ k ∈ range (α - 1), (Vp k).card :=
    card_biUnion fun k₁ hk₁ k₂ hk₂ hne => hVp_disj k₁ (mem_range.mp hk₁) k₂ (mem_range.mp hk₂) hne
  have hH_card : H.card = 1 + Z.card + ∑ k ∈ range (α - 1), (Vp k).card := by
    rw [card_insert_of_notMem hv_notZU, card_union_of_disjoint hdisj_ZU, hU_card]
    omega
  have hsum_ge : α - 1 ≤ ∑ k ∈ range (α - 1), (Vp k).card := by
    calc α - 1 = ∑ _k ∈ range (α - 1), 1 := by simp
      _ ≤ ∑ k ∈ range (α - 1), (Vp k).card :=
        sum_le_sum fun k hk => card_pos.mpr (hVp_ne k (mem_range.mp hk))
  have hZ_empty : Z = ∅ := card_eq_zero.mp (by omega)
  have hVp_one : ∀ k < α - 1, (Vp k).card = 1 := by
    intro k hk
    have hge1 : 1 ≤ (Vp k).card := card_pos.mpr (hVp_ne k hk)
    by_contra hne1
    have hge2 : 2 ≤ (Vp k).card := by omega
    have hrest : α - 2 ≤ ∑ j ∈ (range (α - 1)).erase k, (Vp j).card := by
      calc α - 2 = ∑ _j ∈ (range (α - 1)).erase k, 1 := by
            rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_range.mpr hk), card_range]
            omega
        _ ≤ ∑ j ∈ (range (α - 1)).erase k, (Vp j).card :=
            sum_le_sum fun j hj => card_pos.mpr (hVp_ne j (mem_range.mp (mem_of_mem_erase hj)))
    have hsplit := add_sum_erase (range (α - 1)) (fun j => (Vp j).card) (mem_range.mpr hk)
    omega
  -- Extract unique sink vs k for every k < α - 1
  have hsink_eq_Vp : ∀ k, sinkSet D (remSet D V v (2 * k + 1)) = Vp k := fun k => by
    dsimp only [Vp]; rw [hZ_empty, sdiff_empty]
  have huniq_sink : ∀ k < α - 1, ∃ u ∈ remSet D V v (2 * k + 1),
      sinkSet D (remSet D V v (2 * k + 1)) = {u} ∧
      u ∈ inLayer D V v (2 * k + 2) ∧ outN D V u ⊆ inLayer D V v (2 * k + 1) := by
    intro k hk
    have hcard1 : (sinkSet D (remSet D V v (2 * k + 1))).card = 1 := by
      rw [hsink_eq_Vp k]; exact hVp_one k hk
    obtain ⟨u, hu_eq⟩ := card_eq_one.mp hcard1
    have hu_sink : u ∈ sinkSet D (remSet D V v (2 * k + 1)) := hu_eq ▸ mem_singleton_self u
    have hu_rem : u ∈ remSet D V v (2 * k + 1) := (mem_filter.mp hu_sink).1
    have hu_layer : u ∈ inLayer D V v (2 * k + 2) := hVp_in_layer k (hsink_eq_Vp k ▸ hu_sink)
    have hout_sub : outN D V u ⊆ inLayer D V v (2 * k + 1) := by
      intro w hw
      rcases mem_union.mp (outN_sink_sub (by omega : 1 ≤ 2 * k + 1) hu_sink hw) with hw_outv | hwL
      · exfalso
        obtain ⟨y, hyS, hwy⟩ := outN_v_hits_remSet hq1 free (by omega : (2 * k + 1) + 2 ≤ 2 * α - 1)
          hvdeg hmin hw_outv
        obtain ⟨s, hsS, hs_sink, L, hLle, wy⟩ :=
          acyclic_short_path_to_sink (k := α - 1) (by omega)
            (hacyc_rem (2 * k + 1) (by omega))
            (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ α)] using hno_rem (2 * k + 1) (by omega)) hyS
        have hs_eq : s = u := mem_singleton.mp (hu_eq ▸ mem_filter.mpr ⟨hsS, hs_sink⟩)
        rcases hs_eq with rfl
        have hwV : w ∈ V := (mem_outN.mp hw_outv).1
        have hyV : y ∈ V := remSet_sub D V v _ hyS
        have wc := Walk.step hwV (mem_outN.mp hw).2 (Walk.step hyV hwy (wy.mono (remSet_sub D V v _)))
        exact free s (L + 2) (by omega) (by omega) wc
      · exact hwL
    exact ⟨u, hu_rem, hu_eq, hu_layer, hout_sub⟩
  -- Pick the unique sink function vs k
  let vs : ℕ → ℕ := fun k => if hk : k < α - 1 then (huniq_sink k hk).choose else v
  have hvs_spec : ∀ k (hk : k < α - 1), vs k ∈ remSet D V v (2 * k + 1) ∧
      sinkSet D (remSet D V v (2 * k + 1)) = {vs k} ∧
      vs k ∈ inLayer D V v (2 * k + 2) ∧ outN D V (vs k) ⊆ inLayer D V v (2 * k + 1) := by
    intro k hk
    have heq : vs k = (huniq_sink k hk).choose := by dsimp only [vs]; split_ifs; rfl
    rw [heq]
    exact (huniq_sink k hk).choose_spec
  have hvs_mem_H : ∀ k (hk : k < α - 1), vs k ∈ H := fun k hk => by
    have hv_in : vs k ∈ Vp k := by
      rw [← hsink_eq_Vp k, (hvs_spec k hk).2.1]; exact mem_singleton_self _
    exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨k, mem_range.mpr hk, hv_in⟩))
  -- 1. Layer-pair lower bound for 1 ≤ k < α - 1: 2 * d ≤ |inLayer (2k)| + |inLayer (2k + 1)|
  have hpair_ge : ∀ k, 1 ≤ k → k < α - 1 →
      2 * d ≤ (inLayer D V v (2 * k)).card + (inLayer D V v (2 * k + 1)).card := by
    intro k hk1 hklt
    let i := 2 * k + 1
    let Si := remSet D V v i
    -- {v, vs 0} is non-adjacent to Si, so ¬HasIndepSet D Si (α - 1)
    have h0_spec := hvs_spec 0 (by omega)
    have hv_ne_v0 : v ≠ vs 0 := (remSet_nonadj_v hv le_rfl h0_spec.1).1.symm
    have hpair_sub_H : ∀ x ∈ ({v, vs 0} : Finset ℕ), x ∈ H := by
      intro x hx
      rcases mem_insert.mp hx with rfl | h0
      · exact mem_insert_self _ _
      · rw [mem_singleton.mp h0]
        exact hvs_mem_H 0 (by omega)
    have hpair_ind : ∀ a ∈ ({v, vs 0} : Finset ℕ), ∀ b ∈ ({v, vs 0} : Finset ℕ), D a b = false :=
      fun a ha b hb => hH_ind.2 a (hpair_sub_H a ha) b (hpair_sub_H b hb)
    have hpair_disj : Disjoint ({v, vs 0} : Finset ℕ) Si := by
      rw [disjoint_left]
      intro a ha haS
      rcases mem_insert.mp ha with rfl | h0
      · exact (remSet_nonadj_v hv (by omega : 1 ≤ i) haS).1 rfl
      · rw [mem_singleton.mp h0] at haS
        have hv0B : vs 0 ∈ inBall D V v i :=
          inBall_mono (by omega : 2 ≤ i) (inLayer_sub_inBall hv 2 h0_spec.2.2.1)
        exact (mem_sdiff.mp haS).2 (mem_union_right _ hv0B)
    have hpair_nonadj : ∀ a ∈ ({v, vs 0} : Finset ℕ), ∀ z ∈ Si, D a z = false ∧ D z a = false := by
      intro a ha z hzS
      rcases mem_insert.mp ha with rfl | h0
      · exact (remSet_nonadj_v hv (by omega : 1 ≤ i) hzS).2
      · rw [mem_singleton.mp h0]
        constructor
        · have hz1 : z ∈ remSet D V v 1 := remSet_anti (by omega : 1 ≤ i) hzS
          have hv0_sink : ∀ y ∈ remSet D V v 1, D (vs 0) y ≠ true :=
            (mem_filter.mp (h0_spec.2.1 ▸ mem_singleton_self (vs 0))).2
          exact eq_false_of_ne_true (hv0_sink z hz1)
        · apply eq_false_of_ne_true; intro hzv0
          have hv0B : vs 0 ∈ inBall D V v (i - 1) :=
            inBall_mono (by omega : 2 ≤ i - 1) (inLayer_sub_inBall hv 2 h0_spec.2.2.1)
          have hzB : z ∈ inBall D V v i := by
            simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using
              step_mem_inBall (remSet_sub D V v i hzS) hv0B hzv0
          exact (mem_sdiff.mp hzS).2 (mem_union_right _ hzB)
    have hno_Si_small : ¬HasIndepSet D Si (α - 1) := by
      have hcard2 : ({v, vs 0} : Finset ℕ).card = 2 := by
        rw [card_insert_of_notMem (by simp [hv_ne_v0]), card_singleton]
      exact no_indep_of_stable_add (remSet_sub D V v i)
        (insert_subset hv (singleton_subset_iff.mpr (remSet_sub D V v 1 h0_spec.1)))
        hpair_disj hpair_ind hpair_nonadj (by rw [hcard2]; simpa only [show α - 1 + 2 = α + 1 by omega] using hno)
    -- Let A = outN D V (vs k) ⊆ inLayer i ⊆ S_1; A is nonempty & acyclic, so pick sink x ∈ A
    have hk_spec := hvs_spec k hklt
    let A := outN D V (vs k)
    have hA_sub_Li : A ⊆ inLayer D V v i := hk_spec.2.2.2
    have hA_sub_S1 : A ⊆ remSet D V v 1 := by
      intro y hy
      have hyL := hA_sub_Li hy
      have hyB := inLayer_sub_inBall hv i hyL
      have hyV := inBall_sub D V v i hyB
      refine mem_sdiff.mpr ⟨hyV, fun hin => ?_⟩
      rcases mem_union.mp hin with hout | hB1
      · exact disjoint_left.mp (outN_v_disjoint_inBall free (by omega : i + 1 ≤ 2 * α - 1)) hout hyB
      · exact (mem_sdiff.mp hyL).2 (inBall_mono (by omega : 1 ≤ 2 * k) hB1)
    have hA_acyc : ∀ x ∈ A, ∀ L, 1 ≤ L → ¬Walk D A x x L :=
      fun x hx L hL w => hacyc_rem 1 le_rfl x (hA_sub_S1 hx) L hL (w.mono hA_sub_S1)
    have hA_ne : A.Nonempty := card_pos.mp (lt_of_lt_of_le hd (hmin (vs k) (remSet_sub D V v i hk_spec.1)))
    obtain ⟨x, hxA, hx_sinkA⟩ := acyclic_has_sink hA_ne hA_acyc
    have hxV : x ∈ V := (mem_outN.mp hxA).1
    have hvkx : D (vs k) x = true := (mem_outN.mp hxA).2
    have hxL : x ∈ inLayer D V v i := hA_sub_Li hxA
    have hout_x_sub : outN D V x ⊆ (inLayer D V v (2 * k) ∪ inLayer D V v i) \ A := by
      intro z hz
      obtain ⟨hzV, hxz⟩ := mem_outN.mp hz
      refine mem_sdiff.mpr ⟨?_, fun hzA => hx_sinkA z hzA hxz⟩
      have hz_not_Si : z ∉ Si := by
        intro hzS
        obtain ⟨s, hsS, hs_sink, L, hLle, wz⟩ :=
          acyclic_short_path_to_sink (k := α - 2) (by omega)
            (hacyc_rem i (by omega))
            (by simpa only [show α - 2 + 1 = α - 1 by omega] using hno_Si_small) hzS
        have hs_eq : s = vs k := mem_singleton.mp (hk_spec.2.1 ▸ mem_filter.mpr ⟨hsS, hs_sink⟩)
        rcases hs_eq with rfl
        have wc := Walk.step hxV hvkx (Walk.step hzV hxz (wz.mono (remSet_sub D V v i)))
        exact free (vs k) (L + 2) (by omega) (by omega) wc
      have hz_not_outv : z ∉ outN D V v := by
        intro hz_outv
        obtain ⟨y, hyS, hzy⟩ := outN_v_hits_remSet hq1 free (by omega : i + 2 ≤ 2 * α - 1)
          hvdeg hmin hz_outv
        obtain ⟨s, hsS, hs_sink, L, hLle, wy⟩ :=
          acyclic_short_path_to_sink (k := α - 2) (by omega)
            (hacyc_rem i (by omega))
            (by simpa only [show α - 2 + 1 = α - 1 by omega] using hno_Si_small) hyS
        have hs_eq : s = vs k := mem_singleton.mp (hk_spec.2.1 ▸ mem_filter.mpr ⟨hsS, hs_sink⟩)
        rcases hs_eq with rfl
        have hyV : y ∈ V := remSet_sub D V v i hyS
        have wc := Walk.step hxV hvkx (Walk.step hzV hxz (Walk.step hyV hzy (wy.mono (remSet_sub D V v i))))
        exact free (vs k) (L + 3) (by omega) (by omega) wc
      have hz_inB : z ∈ inBall D V v i := by
        by_contra hnotB
        exact hz_not_Si (mem_sdiff.mpr ⟨hzV, fun hu => (mem_union.mp hu).elim hz_not_outv hnotB⟩)
      have hz_not_prev2 : z ∉ inBall D V v (2 * k - 1) := by
        intro hprev
        have hxB : x ∈ inBall D V v (2 * k) := by
          simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)] using step_mem_inBall hxV hprev hxz
        exact (mem_sdiff.mp hxL).2 hxB
      by_cases hzB2k : z ∈ inBall D V v (2 * k)
      · apply mem_union_left
        rw [inLayer_eq_sdiff (by omega : 1 ≤ 2 * k)]
        exact mem_sdiff.mpr ⟨hzB2k, hz_not_prev2⟩
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hz_inB, hzB2k⟩)
    have hdisj_A : Disjoint (outN D V x) A := disjoint_of_subset_left hout_x_sub disjoint_sdiff_self_left
    have hunion_sub : outN D V x ∪ A ⊆ inLayer D V v (2 * k) ∪ inLayer D V v i :=
      union_subset (hout_x_sub.trans sdiff_subset) (hA_sub_Li.trans subset_union_right)
    have hdisj_L : Disjoint (inLayer D V v (2 * k)) (inLayer D V v i) :=
      disjoint_of_subset_left (inLayer_sub_inBall hv (2 * k)) (inLayer_disjoint_prev (j := 2 * k)).symm
    have hcard := card_le_card hunion_sub
    rw [card_union_of_disjoint hdisj_A, card_union_of_disjoint hdisj_L] at hcard
    change (outN D V x).card + A.card ≤ (inLayer D V v (2 * k)).card + (inLayer D V v (2 * k + 1)).card at hcard
    have hxdeg : d ≤ (outN D V x).card := hmin x hxV
    have hvkdeg : d ≤ A.card := hmin (vs k) (remSet_sub D V v i hk_spec.1)
    omega
  -- Telescoping lower bound on |inBall p|
  have hB1_ge : d + 1 ≤ (inBall D V v 1).card := by
    have h0 := hvs_spec 0 (by omega)
    have hL1 : d ≤ (inLayer D V v 1).card :=
      (hmin (vs 0) (remSet_sub D V v 1 h0.1)).trans (card_le_card h0.2.2.2)
    have hstep := card_inBall_succ (D := D) (V := V) (v := v) (j := 0)
    rw [inBall_zero hv, card_singleton] at hstep
    change (inBall D V v 1).card = 1 + (inLayer D V v 1).card at hstep
    omega
  have hB_odd : ∀ m ≤ α - 2, (2 * m + 1) * d + 1 ≤ (inBall D V v (2 * m + 1)).card := by
    intro m
    induction m with
    | zero => intro _; simpa using hB1_ge
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have h1 := card_inBall_succ (D := D) (V := V) (v := v) (j := 2 * m + 1)
      have h2 := card_inBall_succ (D := D) (V := V) (v := v) (j := 2 * m + 2)
      change (inBall D V v (2 * m + 2)).card = (inBall D V v (2 * m + 1)).card + (inLayer D V v (2 * m + 2)).card at h1
      have hp := hpair_ge (m + 1) (by omega) (by omega)
      have heq1 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq1] at hp
      have hstep : (2 * (m + 1) + 1) * d + 1 = (2 * m + 1) * d + 1 + 2 * d := by ring
      have hidx : 2 * (m + 1) + 1 = 2 * m + 2 + 1 := by omega
      rw [hstep, hidx]
      omega
  have hBp_ge : (2 * α - 3) * d + 1 ≤ (inBall D V v p).card := by
    have h := hB_odd (α - 2) le_rfl
    have heq : 2 * (α - 2) + 1 = p := by omega
    rw [heq] at h
    exact h
  have hcomp_eq : V \ remSet D V v p = outN D V v ∪ inBall D V v p := by
    ext x
    simp only [remSet, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hxV, hnot⟩
      by_contra h
      exact hnot ⟨hxV, h⟩
    · rintro (h1 | h2)
      · exact ⟨(mem_outN.mp h1).1, fun h => h.2 (Or.inl h1)⟩
      · exact ⟨inBall_sub D V v p h2, fun h => h.2 (Or.inr h2)⟩
  have hcomp_ge : (2 * α - 2) * d + 1 ≤ (V \ remSet D V v p).card := by
    rw [hcomp_eq, card_union_of_disjoint (outN_v_disjoint_inBall free (by omega : p + 1 ≤ 2 * α - 1)), hvdeg]
    have heq : (2 * α - 2) * d = d + (2 * α - 3) * d := by
      have hsub : 2 * α - 2 = 1 + (2 * α - 3) := by omega
      rw [hsub, add_mul, one_mul]
    omega
  -- 2. outN D V v is acyclic (v_0 is non-adjacent to outN D V v!)
  have houtv_acyc : ∀ x ∈ outN D V v, ∀ L, 1 ≤ L → ¬Walk D (outN D V v) x x L := by
    have h0 := hvs_spec 0 (by omega)
    have hv0V : vs 0 ∈ V := remSet_sub D V v 1 h0.1
    have hdisj_v0 : Disjoint ({vs 0} : Finset ℕ) (outN D V v) :=
      disjoint_singleton_left.mpr fun h => (mem_sdiff.mp h0.1).2 (mem_union_left _ h)
    have hnonadj_v0 : ∀ a ∈ ({vs 0} : Finset ℕ), ∀ w ∈ outN D V v, D a w = false ∧ D w a = false := by
      intro a ha w hw
      rw [mem_singleton.mp ha]
      constructor
      · apply eq_false_of_ne_true; intro hv0w
        have hwL := h0.2.2.2 (mem_outN.mpr ⟨(mem_outN.mp hw).1, hv0w⟩)
        exact disjoint_left.mp (outN_v_disjoint_inBall free (by omega : 1 + 1 ≤ 2 * α - 1)) hw (inLayer_sub_inBall hv 1 hwL)
      · apply eq_false_of_ne_true; intro hwv0
        obtain ⟨z, hz⟩ := card_pos.mp (lt_of_lt_of_le hd (hmin (vs 0) hv0V))
        have hzB1 : z ∈ inBall D V v 1 := inLayer_sub_inBall hv 1 (h0.2.2.2 hz)
        obtain ⟨hzV, k, hk1, pzv⟩ := mem_filter.mp hzB1
        have hwV : w ∈ V := (mem_outN.mp hw).1
        have wc := Walk.step hwV (mem_outN.mp hw).2 (Walk.step hv0V hwv0 (Walk.step hzV (mem_outN.mp hz).2 pzv))
        exact free v (k + 3) (by omega) (by omega) wc
    have hno_outv : ¬HasIndepSet D (outN D V v) α :=
      no_indep_of_stable_add outN_subset (singleton_subset_iff.mpr hv0V) hdisj_v0
        (fun a ha b hb => by
          rw [mem_singleton.mp ha, mem_singleton.mp hb]
          exact eq_false_of_ne_true (loopfree free hq1 hv0V))
        hnonadj_v0 (by simpa only [card_singleton] using hno)
    exact acyclic_of_qfree_no_indep (by omega : 2 ≤ α) free outN_subset hno_outv
  -- 3. remSet D V v p is a tournament!
  have hSp_tourn : ∀ x ∈ remSet D V v p, ∀ y ∈ remSet D V v p, x ≠ y →
      D x y = true ∨ D y x = true := by
    let A := insert v ((range (α - 2)).image vs)
    have hA_sub_H : A ⊆ H := by
      intro a ha
      rcases mem_insert.mp ha with rfl | hmem
      · exact mem_insert_self _ _
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hmem
        exact hvs_mem_H k (by have := mem_range.mp hk; omega)
    have hA_card : A.card = α - 1 := by
      have hinj : Set.InjOn vs (range (α - 2) : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ heq
        by_contra hne
        have h1 : k₁ < α - 1 := by have := mem_range.mp hk₁; omega
        have h2 : k₂ < α - 1 := by have := mem_range.mp hk₂; omega
        have hm1 : vs k₁ ∈ Vp k₁ := by rw [← hsink_eq_Vp k₁, (hvs_spec k₁ h1).2.1]; exact mem_singleton_self _
        have hm2 : vs k₂ ∈ Vp k₂ := by rw [← hsink_eq_Vp k₂, (hvs_spec k₂ h2).2.1]; exact mem_singleton_self _
        exact disjoint_left.mp (hVp_disj k₁ h1 k₂ h2 hne) hm1 (heq ▸ hm2)
      have hv_not_img : v ∉ (range (α - 2)).image vs := by
        intro h
        obtain ⟨k, hk, heq⟩ := mem_image.mp h
        exact (remSet_nonadj_v hv (by omega : 1 ≤ 2 * k + 1) (hvs_spec k (by have := mem_range.mp hk; omega)).1).1 heq
      rw [card_insert_of_notMem hv_not_img, card_image_of_injOn hinj, card_range]
      omega
    have hA_disj : Disjoint A (remSet D V v p) := by
      rw [disjoint_left]
      intro a ha haS
      rcases mem_insert.mp ha with rfl | hmem
      · exact (remSet_nonadj_v hv (by omega : 1 ≤ p) haS).1 rfl
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hmem
        have hklt : k < α - 2 := mem_range.mp hk
        have hvkB : vs k ∈ inBall D V v p :=
          inBall_mono (by omega : 2 * k + 2 ≤ p) (inLayer_sub_inBall hv _ (hvs_spec k (by omega)).2.2.1)
        exact (mem_sdiff.mp haS).2 (mem_union_right _ hvkB)
    have hA_nonadj : ∀ a ∈ A, ∀ z ∈ remSet D V v p, D a z = false ∧ D z a = false := by
      intro a ha z hzS
      rcases mem_insert.mp ha with rfl | hmem
      · exact (remSet_nonadj_v hv (by omega : 1 ≤ p) hzS).2
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hmem
        have hklt : k < α - 2 := mem_range.mp hk
        have hspec := hvs_spec k (by omega)
        constructor
        · have hz_rem : z ∈ remSet D V v (2 * k + 1) := remSet_anti (by omega : 2 * k + 1 ≤ p) hzS
          have hsink : ∀ y ∈ remSet D V v (2 * k + 1), D (vs k) y ≠ true :=
            (mem_filter.mp (hspec.2.1 ▸ mem_singleton_self (vs k))).2
          exact eq_false_of_ne_true (hsink z hz_rem)
        · apply eq_false_of_ne_true; intro hzvk
          have hvkB : vs k ∈ inBall D V v (p - 1) :=
            inBall_mono (by omega : 2 * k + 2 ≤ p - 1) (inLayer_sub_inBall hv _ hspec.2.2.1)
          have hzB : z ∈ inBall D V v p := by
            simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using
              step_mem_inBall (remSet_sub D V v p hzS) hvkB hzvk
          exact (mem_sdiff.mp hzS).2 (mem_union_right _ hzB)
    have hno_Sp2 : ¬HasIndepSet D (remSet D V v p) 2 :=
      no_indep_of_stable_add (remSet_sub D V v p) (hA_sub_H.trans hH_ind.1) hA_disj
        (fun a ha b hb => hH_ind.2 a (hA_sub_H ha) b (hA_sub_H hb)) hA_nonadj
        (by rw [hA_card]; simpa only [show 2 + (α - 1) = α + 1 by omega] using hno)
    intro x hx y hy hxy
    by_contra hboth
    push Not at hboth
    have hxx : D x x = false := eq_false_of_ne_true (loopfree free hq1 (remSet_sub D V v p hx))
    have hyy : D y y = false := eq_false_of_ne_true (loopfree free hq1 (remSet_sub D V v p hy))
    apply hno_Sp2
    refine ⟨{x, y}, ⟨insert_subset hx (singleton_subset_iff.mpr hy), ?_⟩, ?_⟩
    · intro a ha b hb
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact hxx
      · rw [mem_singleton.mp hb']; exact eq_false_of_ne_true hboth.1
      · rw [mem_singleton.mp ha']; exact eq_false_of_ne_true hboth.2
      · rw [mem_singleton.mp ha', mem_singleton.mp hb']; exact hyy
    · rw [card_insert_of_notMem (by simp [hxy]), card_singleton]
  exact ⟨hcomp_ge, houtv_acyc, hSp_tourn⟩

/-! ### 3. Hompe's Theorem 2.2 (Odd `q = 2α - 1`) & Theorem 2.1 (Even `q = 2α`) -/

/-- **Hompe's Theorem 2.2 (arXiv:1908.02902, Odd `q = 2 * α - 1`, `α ≥ 3`):**
every nonempty `(2 * α - 1)`-free digraph with `0 < r`, min out-degree `≥ r`, and
`V.card ≤ (2 * α - 1) * r` contains an independent set of size `α + 1`. -/
theorem hompe_indep_odd_q {D : CH.Digraph} {V : Finset ℕ} {α r : ℕ}
    (hα : 3 ≤ α) (free : QFree D V (2 * α - 1)) (live : V.Nonempty) (hr : 0 < r)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (cap : V.card ≤ (2 * α - 1) * r) :
    HasIndepSet D V (α + 1) := by
  classical
  by_contra hno
  obtain ⟨v, hvV, hvmin⟩ := V.exists_min_image (fun x => (outN D V x).card) live
  let d := (outN D V v).card
  have hrd : r ≤ d := degree v hvV
  have hd : 0 < d := lt_of_lt_of_le hr hrd
  have hmin : ∀ x ∈ V, d ≤ (outN D V x).card := fun x hx => hvmin x hx
  let p := 2 * α - 3
  obtain ⟨hcomp_ge, houtv_acyc, _⟩ := hompe_core_structure hα free hno hd hvV hmin rfl
  obtain ⟨u, hu_out, hu_sink⟩ := acyclic_has_sink (card_pos.mp hd) houtv_acyc
  obtain ⟨huV, hvu⟩ := mem_outN.mp hu_out
  have hu_sub : outN D V u ⊆ remSet D V v p := by
    intro w hw
    obtain ⟨hwV, huw⟩ := mem_outN.mp hw
    refine mem_sdiff.mpr ⟨hwV, fun hin => ?_⟩
    rcases mem_union.mp hin with hw_out | hwB
    · exact hu_sink w hw_out huw
    · obtain ⟨_, k, hkp, path⟩ := mem_filter.mp hwB
      exact free v (k + 2) (by omega) (by omega) (Walk.step huV hvu (Walk.step hwV huw path))
  have hSp_ge : d ≤ (remSet D V v p).card := (hmin u huV).trans (card_le_card hu_sub)
  have hsplit := card_sdiff_add_card_eq_card (remSet_sub D V v p)
  change (2 * α - 2) * d + 1 ≤ (V \ remSet D V v p).card at hcomp_ge
  have hcap_d : V.card ≤ (2 * α - 1) * d := cap.trans (Nat.mul_le_mul_left _ hrd)
  have hsum_eq : (2 * α - 2) * d + d = (2 * α - 1) * d := by
    have hsub : 2 * α - 1 = (2 * α - 2) + 1 := by omega
    rw [hsub, add_mul, one_mul]
  omega

/-- **Hompe's Theorem 2.1 (arXiv:1908.02902, Even `q = 2 * α`, `α ≥ 3`):**
every nonempty `(2 * α)`-free digraph with `0 < r`, min out-degree `≥ r`, and
`V.card ≤ (2 * α) * r` contains an independent set of size `α + 1`. -/
theorem hompe_indep_even_q {D : CH.Digraph} {V : Finset ℕ} {α r : ℕ}
    (hα : 3 ≤ α) (free : QFree D V (2 * α)) (live : V.Nonempty) (hr : 0 < r)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (cap : V.card ≤ (2 * α) * r) :
    HasIndepSet D V (α + 1) := by
  classical
  by_contra hno
  obtain ⟨v, hvV, hvmin⟩ := V.exists_min_image (fun x => (outN D V x).card) live
  let d := (outN D V v).card
  have hrd : r ≤ d := degree v hvV
  have hd : 0 < d := lt_of_lt_of_le hr hrd
  have hmin : ∀ x ∈ V, d ≤ (outN D V x).card := fun x hx => hvmin x hx
  let p := 2 * α - 3
  have free_odd : QFree D V (2 * α - 1) := qfree_of_le (by omega) free
  obtain ⟨hcomp_ge, houtv_acyc, hSp_tourn⟩ := hompe_core_structure hα free_odd hno hd hvV hmin rfl
  -- Step 1: sink u of outN D V v sends all its out-neighbors into S_{p + 1}!
  obtain ⟨u, hu_out, hu_sink⟩ := acyclic_has_sink (card_pos.mp hd) houtv_acyc
  obtain ⟨huV, hvu⟩ := mem_outN.mp hu_out
  have hu_sub : outN D V u ⊆ remSet D V v (p + 1) := by
    intro w hw
    obtain ⟨hwV, huw⟩ := mem_outN.mp hw
    refine mem_sdiff.mpr ⟨hwV, fun hin => ?_⟩
    rcases mem_union.mp hin with hw_out | hwB
    · exact hu_sink w hw_out huw
    · obtain ⟨_, k, hkp, path⟩ := mem_filter.mp hwB
      exact free v (k + 2) (by omega) (by omega) (Walk.step huV hvu (Walk.step hwV huw path))
  have hSp1_ge : d ≤ (remSet D V v (p + 1)).card := (hmin u huV).trans (card_le_card hu_sub)
  -- Step 2: S_{p + 1} ⊆ S_p is a nonempty 3-free tournament, so it has a unique sink y*!
  have hSp1_sub : remSet D V v (p + 1) ⊆ remSet D V v p := remSet_anti (Nat.le_succ p)
  have hSp1_tourn : ∀ x ∈ remSet D V v (p + 1), ∀ y ∈ remSet D V v (p + 1), x ≠ y →
      D x y = true ∨ D y x = true :=
    fun x hx y hy hne => hSp_tourn x (hSp1_sub hx) y (hSp1_sub hy) hne
  have free3 : QFree D V 3 := qfree_of_le (by omega) free
  obtain ⟨y, hySp1, hy_sink, hy_in⟩ :=
    tournament_sink free3 (remSet_sub D V v (p + 1)) (card_pos.mp (lt_of_lt_of_le hd hSp1_ge)) hSp1_tourn
  -- Step 3: outN D V y ⊆ inLayer D V v (p + 1)
  have hy_out_sub : outN D V y ⊆ inLayer D V v (p + 1) := by
    intro w hw
    obtain ⟨hwV, hyw⟩ := mem_outN.mp hw
    have hw_not_Sp1 : w ∉ remSet D V v (p + 1) := fun h => hy_sink w h hyw
    have hw_not_outv : w ∉ outN D V v := by
      intro hw_outv
      obtain ⟨z, hzSp1, hwz⟩ :=
        outN_v_hits_remSet (by omega : 1 ≤ 2 * α) free (by omega : (p + 1) + 2 ≤ 2 * α) rfl hmin hw_outv
      have hyV : y ∈ V := remSet_sub D V v (p + 1) hySp1
      by_cases hzy : z = y
      · rcases hzy with rfl
        exact digonfree free (by omega) hyV hwV hyw hwz
      · have hzy_arc : D z y = true := hy_in z hzSp1 hzy
        have hzV : z ∈ V := remSet_sub D V v (p + 1) hzSp1
        exact free y 3 (by decide) (by omega) (Walk.step hwV hyw (Walk.step hzV hwz (Walk.step hyV hzy_arc (Walk.refl y))))
    have hw_inB : w ∈ inBall D V v (p + 1) := by
      by_contra hnotB
      exact hw_not_Sp1 (mem_sdiff.mpr ⟨hwV, fun hu' => (mem_union.mp hu').elim hw_not_outv hnotB⟩)
    have hw_not_Bp : w ∉ inBall D V v p := by
      intro hwBp
      have hyBp1 := step_mem_inBall (remSet_sub D V v (p + 1) hySp1) hwBp hyw
      exact (mem_sdiff.mp hySp1).2 (mem_union_right _ hyBp1)
    exact mem_sdiff.mpr ⟨hw_inB, hw_not_Bp⟩
  have hLp1_ge : d ≤ (inLayer D V v (p + 1)).card :=
    (hmin y (remSet_sub D V v (p + 1) hySp1)).trans (card_le_card hy_out_sub)
  -- Step 4: inLayer (p + 1) and remSet (p + 1) are disjoint subsets of remSet p!
  have hLp1_sub_Sp : inLayer D V v (p + 1) ⊆ remSet D V v p := by
    intro x hx
    obtain ⟨hxBp1, hxNotBp⟩ := mem_sdiff.mp hx
    have hxV := inBall_sub D V v (p + 1) hxBp1
    refine mem_sdiff.mpr ⟨hxV, fun hin => ?_⟩
    rcases mem_union.mp hin with hx_outv | hxBp
    · exact disjoint_left.mp (outN_v_disjoint_inBall free (by omega : (p + 1) + 1 ≤ 2 * α)) hx_outv hxBp1
    · exact hxNotBp hxBp
  have hdisj_tail : Disjoint (inLayer D V v (p + 1)) (remSet D V v (p + 1)) := by
    rw [disjoint_left]
    intro x hxL hxR
    exact (mem_sdiff.mp hxR).2 (mem_union_right _ (inLayer_sub_inBall hvV (p + 1) hxL))
  have hSp_ge : 2 * d ≤ (remSet D V v p).card := by
    have hcard := card_le_card (union_subset hLp1_sub_Sp hSp1_sub)
    rw [card_union_of_disjoint hdisj_tail] at hcard
    omega
  have hsplit := card_sdiff_add_card_eq_card (remSet_sub D V v p)
  change (2 * α - 2) * d + 1 ≤ (V \ remSet D V v p).card at hcomp_ge
  have hcap_d : V.card ≤ (2 * α) * d := cap.trans (Nat.mul_le_mul_left _ hrd)
  have hsum_eq : (2 * α - 2) * d + 2 * d = (2 * α) * d := by
    rw [← add_mul, show 2 * α - 2 + 2 = 2 * α by omega]
  omega

end HompeLayers

/-! ### 4. Unified All-`q` Hompe Theorem (`q ≥ 3`) & Pass 3 Catalog Forward Rules -/

/-- **Hompe's Unified All-`q` Independence Theorem (`∀ q ≥ 3`, arXiv:1908.02902):**
every nonempty `QFree D V q` carrier (`3 ≤ q`) with `0 < r`, min out-degree `≥ r`, and
`V.card ≤ q * r` contains an independent set of size at least `(q + 1) / 2 + 1`! -/
theorem hompe_indep_all_q {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (live : V.Nonempty) (hr : 0 < r)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (cap : V.card ≤ q * r) :
    HasIndepSet D V ((q + 1) / 2 + 1) := by
  by_cases hq3 : q = 3
  · rcases hq3 with rfl; exact lichiardopol_q3 free live hr degree cap
  · by_cases hq4 : q = 4
    · rcases hq4 with rfl; exact lichiardopol_q4 free live hr degree cap
    · let α := (q + 1) / 2
      have hα3 : 3 ≤ α := by omega
      by_cases heven : q % 2 = 0
      · have hq_eq : q = 2 * α := by omega
        have free' : QFree D V (2 * α) := hq_eq ▸ free
        have cap' : V.card ≤ (2 * α) * r := hq_eq ▸ cap
        exact hompe_indep_even_q hα3 free' live hr degree cap'
      · have hq_eq : q = 2 * α - 1 := by omega
        have free' : QFree D V (2 * α - 1) := hq_eq ▸ free
        have cap' : V.card ≤ (2 * α - 1) * r := hq_eq ▸ cap
        exact hompe_indep_odd_q hα3 free' live hr degree cap'

/-- Carrier all-`q` Hompe independence rule (`0 < r` matches `bad_degree_pos` / `source_positive`). -/
theorem carrier_hompe_indep {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (hr : 0 < r) (live : V.Nonempty)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (cap : V.card ≤ q * r) :
    HasIndepSet D V ((q + 1) / 2 + 1) :=
  hompe_indep_all_q hq free live hr degree cap

/-- **Unpacked All-`q` Hompe Independent-Set Witness (`ch_family_split_result`):**
for EVERY `q ≥ 3`, unpacks the Hompe independent set `I ⊆ V` directly into exact `OutForkDefect`
vocabulary (`I ⊆ V`, `(q + 1) / 2 + 1 ≤ I.card`, `3 ≤ I.card`, `2 ≤ I.card`, `I ≠ V`,
`∀ x ∈ I, ∀ y ∈ I, D x y = false`, and an explicit non-adjacent pair `a ≠ b ∈ I`). -/
theorem carrier_hompe_indep_witness {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (hr : 0 < r) (live : V.Nonempty)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (cap : V.card ≤ q * r) :
    ∃ I : Finset ℕ, I ⊆ V ∧ (q + 1) / 2 + 1 ≤ I.card ∧ 3 ≤ I.card ∧ 2 ≤ I.card ∧ I ≠ V ∧
      (∀ x ∈ I, ∀ y ∈ I, D x y = false) ∧
      ∃ a ∈ I, ∃ b ∈ I, a ∈ V ∧ b ∈ V ∧ a ≠ b ∧ D a b = false ∧ D b a = false := by
  obtain ⟨I, ⟨hIV, hind⟩, hcard⟩ := hompe_indep_all_q hq free live hr degree cap
  have hI3 : 3 ≤ I.card := by omega
  have hI2 : 2 ≤ I.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < I.card)
  have hproper : I ≠ V := by
    intro heq
    obtain ⟨z, hz⟩ := card_pos.mp (lt_of_lt_of_le hr (degree a (hIV ha)))
    obtain ⟨hzV, haz⟩ := mem_outN.mp hz
    exact Bool.noConfusion (haz.symm.trans (hind a ha z (heq ▸ hzV)))
  exact ⟨I, hIV, hcard, hI3, hI2, hproper, hind,
    a, ha, b, hb, hIV ha, hIV hb, hab, hind a ha b hb, hind b hb a ha⟩

/-- **All-`q` Shortest-`(q + 1)`-Cycle Exterior Independent Vertex (`∀ q ≥ 3`):**
upgrades `carrier_q3_cycle_exterior_indep` & `carrier_q4_cycle_exterior_indep` to EVERY `q ≥ 3`:
for EVERY `Cycle D V q C`, there exists a Hompe independent set `I ⊆ V` of size `≥ (q + 1) / 2 + 1`
containing an explicit exterior vertex `x ∈ I ∩ (V \ C)`! -/
theorem carrier_all_q_cycle_exterior_indep {D : CH.Digraph} {V C : Finset ℕ} {q r : ℕ}
    (hq : 3 ≤ q) (hC : Cycle D V q C) (free : QFree D V q) (hr : 0 < r) (live : V.Nonempty)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (cap : V.card ≤ q * r) :
    ∃ I : Finset ℕ, I ⊆ V ∧ (q + 1) / 2 + 1 ≤ I.card ∧ (∀ x ∈ I, ∀ y ∈ I, D x y = false) ∧
      ∃ x ∈ I, x ∈ V \ C := by
  obtain ⟨I, ⟨hIV, hind⟩, hcard⟩ := hompe_indep_all_q hq free live hr degree cap
  obtain ⟨x, hxI, hxOut, _⟩ := cycle_exists_exterior_indep_vertex hC hIV hind hcard
  exact ⟨I, hIV, hcard, hind, x, hxI, hxOut⟩

/-- **Combined Exact-Girth + Hompe Exterior Witness at `r = q + 1, q + 2` (`∀ q ≥ 3`):**
whenever `q < r ≤ q + 2` and `V.card ≤ q * r`, BOTH a shortest `(q + 1)`-cycle `C` exists AND
every such `C` misses a vertex `x ∈ I ∩ (V \ C)` of an independent set `I` of size `≥ (q + 1) / 2 + 1`! -/
theorem carrier_exact_girth_hompe_exterior {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (live : V.Nonempty)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (hq_lt : q < r) (hr_le : r ≤ q + 2) (cap : V.card ≤ q * r) :
    ∃ C : Finset ℕ, Cycle D V q C ∧
      ∃ I : Finset ℕ, I ⊆ V ∧ (q + 1) / 2 + 1 ≤ I.card ∧ (∀ x ∈ I, ∀ y ∈ I, D x y = false) ∧
        ∃ x ∈ I, x ∈ V \ C := by
  obtain ⟨C, hC⟩ := carrier_exists_exact_cycle_q_plus_one (by omega) free live degree hq_lt hr_le cap
  exact ⟨C, hC, carrier_all_q_cycle_exterior_indep hq hC free (by omega) live degree cap⟩

/-- Root `Bad c` all-`q` Hompe independence upgrade (`HasIndepSet c.D (range c.n) ((cutoff c + 1) / 2 + 1)`). -/
theorem bad_hompe_indep {c : Input} (bad : Bad c) :
    HasIndepSet c.D (range c.n) ((cutoff c + 1) / 2 + 1) := by
  have live : (range c.n).Nonempty := ⟨0, mem_range.mpr bad.order⟩
  have deg : ∀ v ∈ range c.n, c.s ≤ (outN c.D (range c.n) v).card :=
    fun _ hv => Compose.FloorSix.out_card bad.degree (mem_range.mp hv)
  have cap : (range c.n).card ≤ cutoff c * c.s := by
    rw [card_range]; exact (input_bounds c bad).2.2
  exact hompe_indep_all_q (remaining_from_run c bad).1
    (qfree_of_noShort bad.loopless bad.missing) live bad.degree_pos deg cap

/-- `ShenRootedKernel.Terminal` all-`q` Hompe independence upgrade (live on `kernelTerminal`
across all 16 Capstone leaves!). -/
theorem terminal_hompe_indep {q d : ℕ} {D : CH.Digraph} {U : Finset ℕ}
    (endpt : Terminal q D U d) (hq : 3 ≤ q) (hd : 0 < d) (free : QFree D U q) :
    HasIndepSet D U ((q + 1) / 2 + 1) :=
  hompe_indep_all_q hq free endpt.nonempty hd endpt.degree endpt.order

-- Restored after Pass 5 leaf-strength audit so `HasIndepSet ... ((q + 1) / 2 + 1)` & cycle-exterior
-- witnesses fire on `original`, `Finset.range n`, `source`, and `kernelHost` as well as `Model`.
ch_catalog_forward carrier_hompe_indep [hq, free, hr, live, degree, cap]
ch_catalog_forward carrier_hompe_indep_witness [hq, free, hr, live, degree, cap]
ch_catalog_forward carrier_all_q_cycle_exterior_indep [hq, hC, free, hr, live, degree, cap]
ch_catalog_forward carrier_exact_girth_hompe_exterior [hq, free, live, degree, hq_lt, hr_le, cap]
ch_catalog_forward bad_hompe_indep [bad]
ch_catalog_forward terminal_hompe_indep [endpt, hq, hd, free]

ch_catalog_axioms acyclic_has_sink
ch_catalog_axioms acyclic_short_path_to_sink
ch_catalog_axioms hompe_indep_odd_q
ch_catalog_axioms hompe_indep_even_q
ch_catalog_axioms hompe_indep_all_q
ch_catalog_axioms carrier_hompe_indep
ch_catalog_axioms carrier_hompe_indep_witness
ch_catalog_axioms carrier_all_q_cycle_exterior_indep
ch_catalog_axioms carrier_exact_girth_hompe_exterior
ch_catalog_axioms bad_hompe_indep
ch_catalog_axioms terminal_hompe_indep

end LeanCH.BR.HompeAllQIndependenceClosure
