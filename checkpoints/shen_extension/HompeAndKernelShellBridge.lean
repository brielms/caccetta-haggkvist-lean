import checkpoints.shen_extension.KempermanShellBound
import checkpoints.shen_extension.IndependenceAndGirthCatalog
import checkpoints.shen_extension.RootedKernelTransition
import checkpoints.shen_extension.CatalogRuleRegistration
import checkpoints.shen_extension.CHFamilyDeclarations

/-!
# Native `CH.Digraph` Kemperman/Cayley Shell Telescoping, Hompe Acyclicity (Lemma 1.2),
# Shortest-`(q+1)`-Cycle Exterior Independent Vertex, and `ShenRootedKernel.Terminal` Catalog Bridges

Catalog-ready Module #25 uniting `KempermanShellBound` (Module #22), `IndependenceAndGirthCatalog`
(Module #23), `ShenCycleSuccessor.Cycle`, and `ShenRootedKernel.Terminal` (live across all 16
Capstone leaves via `kernelTerminal`!):

1. **Native `CH.Digraph` Cayley & Group-Labelled Ball Telescoping:**
   - `cayley_ch_qfree_order_lower`: lifts `KempermanShellBound.cayley_qfree_order_lower` directly to
     any `QFree D V q` carrier with a finite-group labelling `e : G ↪ ℕ` containing right-Cayley arcs
     `e g → e (g * s)` (`s ∈ S`, `1 ∉ S`) → `q * S.card + 1 ≤ V.card` (all `q`, non-abelian, below
     the diagonal!).
   - `carrier_group_labelled_ball_telescoping`: connects `BRq2.ball D V v j` directly to
     `KempermanShellBound.group_labelled_ball_telescoping_sum` → `q * S.card + 1 ≤ (ball D V v q).card`
     and `q * S.card + 1 ≤ V.card`.
2. **Hompe's Lemma 1.2 (Acyclicity & Sink of Subgraphs with `α(H) < k` under `g ≥ 2k`):**
   - `acyclic_of_qfree_no_indep`: if `2 ≤ k`, `QFree D V (2 * k - 1)`, `H ⊆ V`, and
     `¬HasIndepSet D H k`, then `H` is completely acyclic (no closed walk of length `≥ 1` in `H`).
   - `sink_of_qfree_no_indep`: every nonempty such `H ⊆ V` contains a sink `s ∈ H`
     (`∀ y ∈ H, D s y ≠ true`), generalizing `tournament_sink` to arbitrary `q ≥ 3`.
3. **Shortest-`(q+1)`-Cycle Independence Cap & Exterior Independent Vertex (`ShenCycleSuccessor.Cycle`):**
   - `cycle_inter_indep_card_le`: via `OutEq 1` + `InEq 1` injectivity on `C`, EVERY `Cycle D V q C`
     and independent set `I` satisfy **`2 * (I ∩ C).card ≤ q + 1`** (hence `(I ∩ C).card ≤ (q + 1) / 2`).
   - `cycle_exists_exterior_indep_vertex`: whenever `(q + 1) / 2 + 1 ≤ I.card` (supplied by Hompe
     for all `q ≥ 3`, and ALREADY unconditionally by Lichiardopol at `q = 3, 4`!), EVERY shortest
     `(q + 1)`-cycle `C` has an explicit exterior independent vertex `x ∈ I ∩ (V \ C)`!
   - `carrier_q3_cycle_exterior_indep` (`AtTriangle`) & `carrier_q4_cycle_exterior_indep`:
     unconditional `ch_catalog_forward` rules on every `Cycle D V q C` at `q = 3, 4`.
4. **`ShenRootedKernel.Terminal` Catalog Bridges (Live on `kernelTerminal` Across All 16 Leaves!):**
   - `terminal_girth_ceiling`, `terminal_exact_girth_q_plus_one`, `terminal_indep_half_girth`,
     `terminal_indep_three_q3` (`AtTriangle`), `terminal_indep_three_q4` registered as
     `ch_catalog_forward` directly on `ShenRootedKernel.Terminal`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.HompeAndKernelShellBridge

open Finset BRq2 BRq3 BR45 BankRefinementReplay ShenCycleSuccessor ShenRootedKernel
open KempermanShellBound IndependenceAndGirthCatalog

/-! ### 1. Native `CH.Digraph` Cayley & Group-Labelled Ball Telescoping -/

section NativeCayleyAndBallTelescoping

variable {G : Type*} [Group G] [DecidableEq G]

private theorem walk_of_mem_sublistProd_replicate [Fintype G]
    {D : CH.Digraph} {V : Finset ℕ} (e : G ↪ ℕ)
    (heV : ∀ g : G, e g ∈ V) {S : Finset G}
    (harcs : ∀ g : G, ∀ s ∈ S, D (e g) (e (g * s)) = true) :
    ∀ k : ℕ, ∀ x ∈ sublistProd (List.replicate k S),
      ∃ L, 1 ≤ L ∧ L ≤ k ∧ ∀ g : G, Walk D V (e g) (e (g * x)) L := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [List.replicate_zero, sublistProd_nil] at hx
    exact (notMem_empty x hx).elim
  | succ k ih =>
    intro x hx
    rw [List.replicate_succ, sublistProd_cons] at hx
    rcases mem_union.mp hx with hx1 | hxprod
    · rcases mem_union.mp hx1 with hxS | hxrec
      · refine ⟨1, le_rfl, Nat.succ_pos k, fun g => ?_⟩
        exact Walk.step (heV (g * x)) (harcs g x hxS) (Walk.refl (e (g * x)))
      · obtain ⟨L, hL1, hLk, hwalk⟩ := ih x hxrec
        exact ⟨L, hL1, hLk.trans (Nat.le_succ k), hwalk⟩
    · obtain ⟨s, hsS, y, hyrec, rfl⟩ := Finset.mem_mul.mp hxprod
      obtain ⟨L, hL1, hLk, hwalk⟩ := ih y hyrec
      refine ⟨L + 1, by omega, by omega, fun g => ?_⟩
      have hstep := Walk.step (heV (g * s)) (harcs g s hsS) (hwalk (g * s))
      simpa only [mul_assoc] using hstep

/-- **Native `CH.Digraph` Below-Diagonal Cayley Order Bound (All `q`, All Finite Groups `G`):**
if a `QFree D V q` carrier `(D, V)` is labelled by a finite group `G` (`e : G ↪ ℕ`,
`V = Finset.univ.image e`) containing all right-Cayley arcs `e g → e (g * s)` (`s ∈ S`, `1 ∉ S`),
then **`q * S.card + 1 ≤ V.card`** (valid below the diagonal `S.card > q` and for non-abelian `G`). -/
theorem cayley_ch_qfree_order_lower [Fintype G]
    {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (free : QFree D V q)
    (e : G ↪ ℕ) (hV : V = Finset.univ.image e) {S : Finset G}
    (harcs : ∀ g : G, ∀ s ∈ S, D (e g) (e (g * s)) = true) :
    q * S.card + 1 ≤ V.card := by
  have heV : ∀ g : G, e g ∈ V := fun g => hV ▸ mem_image.mpr ⟨g, mem_univ g, rfl⟩
  have hnoCycle : (1 : G) ∉ sublistProd (List.replicate q S) := by
    intro h1
    obtain ⟨L, hL1, hLq, hwalk⟩ := walk_of_mem_sublistProd_replicate e heV harcs q 1 h1
    have hw := hwalk 1
    rw [mul_one] at hw
    exact free (e 1) L hL1 hLq hw
  have hbound := cayley_qfree_order_lower hnoCycle
  have hcardV : V.card = Fintype.card G := by
    rw [hV, card_image_of_injective _ e.injective, card_univ]
  omega

open scoped Pointwise

open Classical in
/-- **Native `CH.Digraph` Group-Labelled Ball Telescoping Criterion:**
for any finite-group labelling `e : G ↪ ℕ` of `(D, V)` with root `e 1 = v ∈ V` and candidate step
set `S` (`1 ∉ S`), let `B j := univ.filter (fun g => e g ∈ ball D V v j)`. Whenever the `q`-step
extra endpoints cover the discarded steps plus missing endpoints,
`q * S.card + 1 ≤ (ball D V v q).card` and `q * S.card + 1 ≤ V.card`. -/
theorem carrier_group_labelled_ball_telescoping [Fintype G]
    {D : CH.Digraph} {V : Finset ℕ} {v q : ℕ} (hv : v ∈ V)
    (e : G ↪ ℕ) (he1 : e 1 = v) {S : Finset G} (loopless : (1 : G) ∉ S)
    (hcover :
      let B : ℕ → Finset G := fun j => Finset.univ.filter (fun g => e g ∈ ball D V v j)
      ∑ j ∈ range q,
        ((S \ S.filter (fun s => s⁻¹ ∉ B j)).card +
         ((B j * insert (1 : G) (S.filter (fun s => s⁻¹ ∉ B j))) \ B (j + 1)).card) ≤
      ∑ j ∈ range q,
        (B (j + 1) \ (B j * insert (1 : G) (S.filter (fun s => s⁻¹ ∉ B j)))).card) :
    q * S.card + 1 ≤ (ball D V v q).card ∧ q * S.card + 1 ≤ V.card := by
  let B : ℕ → Finset G := fun j => Finset.univ.filter (fun g => e g ∈ ball D V v j)
  have hball0 : ∀ u, u ∈ ball D V v 0 ↔ u = v := fun u => by
    rw [mem_ball]
    constructor
    · rintro ⟨_, d, hd, w⟩
      have hd0 : d = 0 := by omega
      subst hd0
      cases w
      rfl
    · rintro h
      rw [h]
      exact ⟨hv, 0, le_rfl, Walk.refl v⟩
  have hB0_eq : B 0 = {1} := by
    ext g
    simp only [B, mem_filter, mem_univ, true_and, hball0, mem_singleton]
    exact ⟨fun h => e.injective (h.trans he1.symm), fun h => h ▸ he1⟩
  have hB0 : (B 0).card = 1 := by rw [hB0_eq, card_singleton]
  have hroot : ∀ j < q, (1 : G) ∈ B j := fun j _ => by
    refine mem_filter.mpr ⟨mem_univ 1, mem_ball.mpr ⟨?_, 0, Nat.zero_le j, ?_⟩⟩
    · rw [he1]; exact hv
    · rw [he1]; exact Walk.refl v
  have htel : q * S.card + 1 ≤ (B q).card :=
    group_labelled_ball_telescoping_sum hB0 hroot loopless hcover
  have hBq_sub : (B q).image e ⊆ ball D V v q := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hg).2
  have hBq_le : (B q).card ≤ (ball D V v q).card := by
    rw [← card_image_of_injective (B q) e.injective]
    exact card_le_card hBq_sub
  have hball_sub : ball D V v q ⊆ V := fun u hu => (mem_ball.mp hu).1
  exact ⟨htel.trans hBq_le, (htel.trans hBq_le).trans (card_le_card hball_sub)⟩

end NativeCayleyAndBallTelescoping

/-! ### 2. Hompe's Lemma 1.2 (Acyclicity & Sink of Subgraphs with `α(H) < k`) -/

private theorem walk_between_mod {D : CH.Digraph} {V : Finset ℕ} {f : ℕ → ℕ} {g : ℕ}
    (hg : 0 < g) (hfV : ∀ i < g, f i ∈ V) (hfe : ∀ i < g, D (f i) (f ((i + 1) % g)) = true)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ g) :
    Walk D V (f (i % g)) (f (j % g)) (j - i) := by
  suffices h : ∀ d, ∀ i, i + d ≤ g → Walk D V (f (i % g)) (f ((i + d) % g)) d by
    simpa only [Nat.add_sub_cancel' hij] using h (j - i) i (by omega)
  intro d
  induction d with
  | zero => intro i _; simpa only [Nat.add_zero] using Walk.refl (f (i % g))
  | succ d ih =>
    intro i hid
    have hmod : (i % g + 1) % g = (i + 1) % g := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hstep := hfe (i % g) (Nat.mod_lt i hg)
    rw [hmod] at hstep
    have w := Walk.step (hfV ((i + 1) % g) (Nat.mod_lt (i + 1) hg)) hstep (ih (i + 1) (by omega))
    simpa only [show i + 1 + d = i + (d + 1) by omega] using w

/-- **Hompe's Lemma 1.2 (arXiv:1908.02902):**
if `2 ≤ k`, `(D, V)` has girth `≥ 2 * k` (i.e. `QFree D V (2 * k - 1)`), and `H ⊆ V` satisfies
`¬HasIndepSet D H k` (i.e. `α(H) ≤ k - 1`), then **`H` is completely acyclic** (contains no
directed closed walk of length `≥ 1`). -/
theorem acyclic_of_qfree_no_indep {D : CH.Digraph} {V H : Finset ℕ} {k : ℕ}
    (hk : 2 ≤ k) (free : QFree D V (2 * k - 1)) (hHV : H ⊆ V)
    (hno : ¬HasIndepSet D H k) :
    ∀ v ∈ H, ∀ L, 1 ≤ L → ¬Walk D H v v L := by
  classical
  intro v₀ hv₀ L₀ hL₀ w₀
  have freeH : QFree D H (2 * k - 1) := free.mono_set hHV
  have hex : ∃ L, 1 ≤ L ∧ ∃ v ∈ H, Walk D H v v L := ⟨L₀, hL₀, v₀, hv₀, w₀⟩
  let g := Nat.find hex
  have hg_spec : 1 ≤ g ∧ ∃ v ∈ H, Walk D H v v g := Nat.find_spec hex
  have hg_min : ∀ m < g, ¬(1 ≤ m ∧ ∃ v ∈ H, Walk D H v v m) := fun m hm => Nat.find_min hex hm
  obtain ⟨v, _, w⟩ := hg_spec.2
  have hg2k : 2 * k ≤ g := by
    by_contra! hlt
    exact freeH v g hg_spec.1 (by omega) w
  obtain ⟨f, hf0, hfg, hfe⟩ := w.toFun
  have hfH : ∀ i < g, f i ∈ H := fun i hi => by
    by_cases hi0 : i = 0
    · subst hi0; rw [hf0, ← hfg]
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ g)] using (hfe (g - 1) (by omega)).1
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using (hfe (i - 1) (by omega)).1
  have hfe_mod : ∀ i < g, D (f i) (f ((i + 1) % g)) = true := fun i hi => by
    by_cases hlast : i + 1 = g
    · rw [hlast, Nat.mod_self, hf0, ← hfg, ← hlast]; exact (hfe i hi).2
    · rw [Nat.mod_eq_of_lt (by omega)]; exact (hfe i hi).2
  have hinj : ∀ i < g, ∀ j < g, f i = f j → i = j := by
    intro i hi j hj heq
    by_contra hne
    rcases lt_trichotomy i j with hij | rfl | hji
    · have wc := walk_between_mod (by omega : 0 < g) hfH hfe_mod hij.le hj.le
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, ← heq] at wc
      exact hg_min (j - i) (by omega) ⟨by omega, f i, hfH i hi, wc⟩
    · exact hne rfl
    · have wc := walk_between_mod (by omega : 0 < g) hfH hfe_mod hji.le hi.le
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, heq] at wc
      exact hg_min (i - j) (by omega) ⟨by omega, f j, hfH j hj, wc⟩
  have hchordless : ∀ i < g, ∀ j < g, D (f i) (f j) = true → j = (i + 1) % g := by
    intro i hi j hj harc
    by_contra hne
    by_cases hij : i = j
    · subst hij; exact loopfree freeH (by omega) (hfH i hi) harc
    · by_cases hlt : i < j
      · have hdist : 2 ≤ j - i := by
          have : i + 1 < g := by omega
          rw [Nat.mod_eq_of_lt this] at hne
          omega
        have w1 := walk_between_mod (by omega : 0 < g) hfH hfe_mod (by omega : j ≤ g) le_rfl
        have w2 := walk_between_mod (by omega : 0 < g) hfH hfe_mod (Nat.zero_le i) hi.le
        rw [Nat.mod_eq_of_lt hj, Nat.mod_self] at w1
        rw [Nat.zero_mod, Nat.mod_eq_of_lt hi, Nat.sub_zero] at w2
        have wc := Walk.step (hfH j hj) harc (w1.append w2)
        exact hg_min ((g - j) + i + 1) (by omega) ⟨by omega, f i, hfH i hi, wc⟩
      · have hgt : j < i := by omega
        have hnot_wrap : ¬(i = g - 1 ∧ j = 0) := by
          rintro ⟨rfl, rfl⟩
          apply hne
          rw [show g - 1 + 1 = g by omega, Nat.mod_self]
        have w0 := walk_between_mod (by omega : 0 < g) hfH hfe_mod hgt.le hi.le
        rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at w0
        have wc := Walk.step (hfH j hj) harc w0
        exact hg_min ((i - j) + 1) (by omega) ⟨by omega, f i, hfH i hi, wc⟩
  let m := g / 2
  let T := (range m).image (fun t => f (2 * t))
  apply hno
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact hfH (2 * t) (by have := mem_range.mp ht; omega)
  · intro x hx y hy
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    have hs_lt : s < m := mem_range.mp hs
    have ht_lt : t < m := mem_range.mp ht
    cases h : D (f (2 * s)) (f (2 * t))
    · rfl
    · exfalso
      have hch := hchordless (2 * s) (by omega) (2 * t) (by omega) h
      have hsmall : 2 * s + 1 < g := by omega
      rw [Nat.mod_eq_of_lt hsmall] at hch
      omega
  · have hTinj : Set.InjOn (fun t => f (2 * t)) (range m : Set ℕ) := by
      intro s hs t ht heq
      have hs_lt : s < m := mem_range.mp hs
      have ht_lt : t < m := mem_range.mp ht
      have := hinj (2 * s) (by omega) (2 * t) (by omega) heq
      omega
    rw [card_image_of_injOn hTinj, card_range]
    omega

/-- **Acyclic Sink Corollary of Hompe's Lemma 1.2:**
every nonempty `H ⊆ V` with `¬HasIndepSet D H k` inside a `QFree D V (2 * k - 1)` digraph (`2 ≤ k`)
has a sink `s ∈ H` (`∀ y ∈ H, D s y ≠ true`). -/
theorem sink_of_qfree_no_indep {D : CH.Digraph} {V H : Finset ℕ} {k : ℕ}
    (hk : 2 ≤ k) (free : QFree D V (2 * k - 1)) (hHV : H ⊆ V)
    (hne : H.Nonempty) (hno : ¬HasIndepSet D H k) :
    ∃ s ∈ H, ∀ y ∈ H, D s y ≠ true := by
  classical
  have hacyc := acyclic_of_qfree_no_indep hk free hHV hno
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

/-! ### 3. Shortest-`(q+1)`-Cycle Independence Cap & Exterior Independent Vertex -/

/-- **Exact-Girth `(q + 1)`-Cycle Extraction (`QFree D V q ∧ ¬QFree D V (q + 1) → ∃ C, Cycle D V q C`):**
connects `AboveDiagonalAll`'s girth ceiling (`carrier_exact_girth_q_plus_one`) directly to
`ShenCycleSuccessor.Cycle` (`CycleSpliceDescent`, `cycle_inter_indep_card_le`, and
`cycle_exists_exterior_indep_vertex`)! -/
theorem exists_cycle_of_qfree_and_not_qfree_succ {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (free : QFree D V q) (hnot : ¬ QFree D V (q + 1)) :
    ∃ C : Finset ℕ, Cycle D V q C := by
  classical
  unfold QFree at hnot
  push Not at hnot
  obtain ⟨v₀, L, hL1, hLq1, w₀⟩ := hnot
  have hLeq : L = q + 1 := by
    by_contra hne
    exact free v₀ L hL1 (by omega) w₀
  subst hLeq
  obtain ⟨f, hf0, hfq1, hfe⟩ := w₀.toFun
  have hfV : ∀ i < q + 1, f i ∈ V := fun i hi => by
    by_cases hi0 : i = 0
    · subst hi0; rw [hf0, ← hfq1]
      exact (hfe q (by omega)).1
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using (hfe (i - 1) (by omega)).1
  have hfe_mod : ∀ i < q + 1, D (f i) (f ((i + 1) % (q + 1))) = true := fun i hi => by
    by_cases hlast : i + 1 = q + 1
    · rw [hlast, Nat.mod_self, hf0, ← hfq1, ← hlast]; exact (hfe i hi).2
    · rw [Nat.mod_eq_of_lt (by omega)]; exact (hfe i hi).2
  have hinj : ∀ i < q + 1, ∀ j < q + 1, f i = f j → i = j := by
    intro i hi j hj heq
    by_contra hne
    rcases lt_trichotomy i j with hij | rfl | hji
    · have wc := walk_between_mod (by omega : 0 < q + 1) hfV hfe_mod hij.le hj.le
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, ← heq] at wc
      exact free (f i) (j - i) (by omega) (by omega) wc
    · exact hne rfl
    · have wc := walk_between_mod (by omega : 0 < q + 1) hfV hfe_mod hji.le hi.le
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, heq] at wc
      exact free (f j) (i - j) (by omega) (by omega) wc
  have hchordless : ∀ i < q + 1, ∀ j < q + 1, D (f i) (f j) = true → j = (i + 1) % (q + 1) := by
    intro i hi j hj harc
    by_contra hne
    by_cases hij : i = j
    · subst hij; exact loopfree free hq (hfV i hi) harc
    · by_cases hlt : i < j
      · have hdist : 2 ≤ j - i := by
          have : i + 1 < q + 1 := by omega
          rw [Nat.mod_eq_of_lt this] at hne
          omega
        have w1 := walk_between_mod (by omega : 0 < q + 1) hfV hfe_mod (by omega : j ≤ q + 1) le_rfl
        have w2 := walk_between_mod (by omega : 0 < q + 1) hfV hfe_mod (Nat.zero_le i) hi.le
        rw [Nat.mod_eq_of_lt hj, Nat.mod_self] at w1
        rw [Nat.zero_mod, Nat.mod_eq_of_lt hi, Nat.sub_zero] at w2
        have wc := Walk.step (hfV j hj) harc (w1.append w2)
        exact free (f i) ((q + 1 - j) + i + 1) (by omega) (by omega) wc
      · have hgt : j < i := by omega
        have hnot_wrap : ¬(i = q ∧ j = 0) := by
          rintro ⟨rfl, rfl⟩
          apply hne
          rw [Nat.mod_self]
        have w0' := walk_between_mod (by omega : 0 < q + 1) hfV hfe_mod hgt.le hi.le
        rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at w0'
        have wc := Walk.step (hfV j hj) harc w0'
        exact free (f i) ((i - j) + 1) (by omega) (by omega) wc
  let C : Finset ℕ := (range (q + 1)).image f
  have hCsub : C ⊆ V := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hfV i (mem_range.mp hi)
  have hCinj : Set.InjOn f (range (q + 1) : Set ℕ) :=
    fun i hi j hj heq => hinj i (mem_range.mp hi) j (mem_range.mp hj) heq
  have hCsize : C.card = q + 1 := by
    rw [card_image_of_injOn hCinj, card_range]
  have hCheads : OutEq 1 D C := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hilt : i < q + 1 := mem_range.mp hi
    have hout_eq : outN D C (f i) = {f ((i + 1) % (q + 1))} := by
      ext y
      simp only [mem_outN, mem_singleton]
      constructor
      · rintro ⟨hyC, harc⟩
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hyC
        rw [hchordless i hilt j (mem_range.mp hj) harc]
      · rintro rfl
        exact ⟨mem_image.mpr ⟨(i + 1) % (q + 1), mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩,
          hfe_mod i hilt⟩
    rw [hout_eq, card_singleton]
  have hCin : ∀ z ∈ C, (C.filter (fun x => D x z = true)).card = 1 := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    have hjlt : j < q + 1 := mem_range.mp hj
    let p := (j + q) % (q + 1)
    have hplt : p < q + 1 := Nat.mod_lt _ (by omega)
    have hp_next : (p + 1) % (q + 1) = j := by
      have h1 : (p + 1) % (q + 1) = (j + (q + 1)) % (q + 1) := by
        dsimp only [p]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
    have hpar_eq : C.filter (fun x => D x (f j) = true) = {f p} := by
      ext x
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hxC, harc⟩
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hxC
        have hilt : i < q + 1 := mem_range.mp hi
        have hj_eq := hchordless i hilt j hjlt harc
        have hi_eq : i = p := by
          dsimp only [p]
          have h1 : (i + 1 + q) % (q + 1) = i := by
            rw [show i + 1 + q = i + (q + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
          have h2 : (j + q) % (q + 1) = (i + 1 + q) % (q + 1) := by
            rw [hj_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h2, h1]
        rw [hi_eq]
      · rintro rfl
        refine ⟨mem_image.mpr ⟨p, mem_range.mpr hplt, rfl⟩, ?_⟩
        simpa only [hp_next] using hfe_mod p hplt
    rw [hpar_eq, card_singleton]
  exact ⟨C, hCsub, hCsize, hCheads, hCin⟩

/-- **Exact-Girth `(q + 1)`-Cycle at `r = q + 1, q + 2`:**
every `QFree D V q` carrier (`1 ≤ q`) with `q < r ≤ q + 2` and `V.card ≤ q * r` contains an
explicit shortest `(q + 1)`-cycle `C` (`ShenCycleSuccessor.Cycle D V q C`)! -/
theorem carrier_exists_exact_cycle_q_plus_one {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (hq : 1 ≤ q) (free : QFree D V q) (live : V.Nonempty)
    (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (hq_lt : q < r) (hr_le : r ≤ q + 2) (cap : V.card ≤ q * r) :
    ∃ C : Finset ℕ, Cycle D V q C :=
  exists_cycle_of_qfree_and_not_qfree_succ hq free
    (carrier_exact_girth_q_plus_one live degree hq_lt hr_le cap)

/-- **Sharp Independent-Set Cap on EVERY Shortest `(q + 1)`-Cycle (`ShenCycleSuccessor.Cycle`):**
via `OutEq 1 D C` + `InEq 1 D C` injectivity, ANY independent set `I` (`∀ x ∈ I, ∀ y ∈ I, D x y = false`)
intersects ANY `Cycle D V q C` in at most `(q + 1) / 2` vertices (`2 * (I ∩ C).card ≤ q + 1`)! -/
theorem cycle_inter_indep_card_le {D : CH.Digraph} {V C I : Finset ℕ} {q : ℕ}
    (hC : Cycle D V q C) (hind : ∀ x ∈ I, ∀ y ∈ I, D x y = false) :
    2 * (I ∩ C).card ≤ q + 1 ∧ (I ∩ C).card ≤ (q + 1) / 2 := by
  classical
  have hsucc : ∀ x, x ∈ C → ∃ y ∈ C, D x y = true := fun x hx => by
    obtain ⟨y, hy⟩ := card_pos.mp (by rw [hC.heads x hx]; omega : 0 < (outN D C x).card)
    exact ⟨y, (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
  let σ : ℕ → ℕ := fun x => if hx : x ∈ C then (hsucc x hx).choose else x
  have hσ_spec : ∀ x (hx : x ∈ C), σ x ∈ C ∧ D x (σ x) = true := fun x hx => by
    have heq : σ x = (hsucc x hx).choose := by dsimp only [σ]; split_ifs; rfl
    rw [heq]
    exact (hsucc x hx).choose_spec
  have hσ_inj : Set.InjOn σ ((I ∩ C : Finset ℕ) : Set ℕ) := by
    intro x hx y hy heq
    have hxC : x ∈ C := (mem_inter.mp hx).2
    have hyC : y ∈ C := (mem_inter.mp hy).2
    have hcard1 := hC.incoming (σ x) (hσ_spec x hxC).1
    exact card_le_one.mp hcard1.le x (mem_filter.mpr ⟨hxC, (hσ_spec x hxC).2⟩)
      y (mem_filter.mpr ⟨hyC, heq ▸ (hσ_spec y hyC).2⟩)
  have hdisj : Disjoint (I ∩ C) ((I ∩ C).image σ) := by
    rw [disjoint_left]
    intro z hzIC hzImg
    obtain ⟨x, hxIC, rfl⟩ := mem_image.mp hzImg
    have hxI : x ∈ I := (mem_inter.mp hxIC).1
    have hxC : x ∈ C := (mem_inter.mp hxIC).2
    have hσI : σ x ∈ I := (mem_inter.mp hzIC).1
    exact Bool.noConfusion ((hσ_spec x hxC).2.symm.trans (hind x hxI (σ x) hσI))
  have hsub : (I ∩ C) ∪ ((I ∩ C).image σ) ⊆ C := by
    refine union_subset inter_subset_right ?_
    intro z hz
    obtain ⟨x, hxIC, rfl⟩ := mem_image.mp hz
    exact (hσ_spec x (mem_inter.mp hxIC).2).1
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hσ_inj, hC.size] at hcard
  exact ⟨by omega, by omega⟩

/-- **Exterior Independent Vertex Outside EVERY Shortest `(q + 1)`-Cycle:**
for ANY `Cycle D V q C` and ANY independent set `I ⊆ V` with `(q + 1) / 2 + 1 ≤ I.card`,
there exists an explicit exterior vertex `x ∈ I` with `x ∈ V \ C` (non-adjacent in both directions
to every vertex of `I`, and in particular to `I ∩ C`). -/
theorem cycle_exists_exterior_indep_vertex {D : CH.Digraph} {V C I : Finset ℕ} {q : ℕ}
    (hC : Cycle D V q C) (hIV : I ⊆ V) (hind : ∀ x ∈ I, ∀ y ∈ I, D x y = false)
    (hbig : (q + 1) / 2 + 1 ≤ I.card) :
    ∃ x ∈ I, x ∈ V \ C ∧ ∀ y ∈ I, D x y = false ∧ D y x = false := by
  have hcap := (cycle_inter_indep_card_le hC hind).2
  have hsplit := card_sdiff_add_card_inter I C
  have hpos : 0 < (I \ C).card := by omega
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  obtain ⟨hxI, hxC⟩ := mem_sdiff.mp hx
  exact ⟨x, hxI, mem_sdiff.mpr ⟨hIV hxI, hxC⟩, fun y hy => ⟨hind x hxI y hy, hind y hy x hxI⟩⟩

/-- **Unconditional `q = 3` Shortest-`4`-Cycle Exterior Independent Vertex (`AtTriangle`,
via Lichiardopol `q = 3`!):** on EVERY `3`-free carrier with `V.card ≤ 3 * r`, EVERY shortest
`4`-cycle `Cycle D V 3 C` misses at least one vertex of an independent `3`-set `I ⊆ V`! -/
theorem carrier_q3_cycle_exterior_indep {D : CH.Digraph} {V C : Finset ℕ} {q r : ℕ}
    (hC : Cycle D V q C) (free : QFree D V q) (hr : 0 < r) (live : V.Nonempty)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (cap : V.card ≤ q * r) :
    AtTriangle q (∃ I : Finset ℕ, I ⊆ V ∧ 3 ≤ I.card ∧ (∀ x ∈ I, ∀ y ∈ I, D x y = false) ∧
      ∃ x ∈ I, x ∈ V \ C) :=
  ⟨fun hq3 => by
    subst hq3
    obtain ⟨I, ⟨hIV, hind⟩, hcard⟩ := lichiardopol_q3 free live hr degree cap
    obtain ⟨x, hxI, hxOut, _⟩ := cycle_exists_exterior_indep_vertex hC hIV hind hcard
    exact ⟨I, hIV, hcard, hind, x, hxI, hxOut⟩⟩

/-- **Unconditional `q = 4` Shortest-`5`-Cycle Exterior Independent Vertex (via Lichiardopol `q = 4`!):**
on EVERY `4`-free carrier with `V.card ≤ 4 * r`, EVERY shortest `5`-cycle `Cycle D V 4 C` misses
at least one vertex of an independent `3`-set `I ⊆ V`! -/
theorem carrier_q4_cycle_exterior_indep {D : CH.Digraph} {V C : Finset ℕ} {q r : ℕ}
    (hC : Cycle D V q C) (free : QFree D V q) (hr : 0 < r) (live : V.Nonempty)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (cap : V.card ≤ q * r) :
    q = 4 → ∃ I : Finset ℕ, I ⊆ V ∧ 3 ≤ I.card ∧ (∀ x ∈ I, ∀ y ∈ I, D x y = false) ∧
      ∃ x ∈ I, x ∈ V \ C := by
  intro hq4
  subst hq4
  obtain ⟨I, ⟨hIV, hind⟩, hcard⟩ := lichiardopol_q4 free live hr degree cap
  obtain ⟨x, hxI, hxOut, _⟩ := cycle_exists_exterior_indep_vertex hC hIV hind hcard
  exact ⟨I, hIV, hcard, hind, x, hxI, hxOut⟩

/-! ### 4. `ShenRootedKernel.Terminal` Catalog Bridges (Live on `kernelTerminal` Across All 16 Leaves!) -/

/-- `ShenRootedKernel.Terminal` exports `U.Nonempty`, `0 < d`, `∀ x ∈ U, d ≤ (outN D U x).card`,
`U.card ≤ q * d`, and `QFree D U q` from `U ⊆ V` — automatically unlocking EVERY carrier rule in
`CHGraphFamilies` on `kernelHost` across all 16 leaves! -/
theorem terminal_live {q d : ℕ} {D : CH.Digraph} {U : Finset ℕ}
    (endpt : Terminal q D U d) : U.Nonempty := endpt.nonempty

theorem terminal_degree {q d : ℕ} {D : CH.Digraph} {U : Finset ℕ}
    (endpt : Terminal q D U d) : ∀ x ∈ U, d ≤ (outN D U x).card := endpt.degree

theorem terminal_order {q d : ℕ} {D : CH.Digraph} {U : Finset ℕ}
    (endpt : Terminal q D U d) : U.card ≤ q * d := endpt.order

theorem terminal_degree_pos {q d : ℕ} {D : CH.Digraph} {U : Finset ℕ}
    (endpt : Terminal q D U d) : 0 < d := by
  have hpos : 0 < U.card := card_pos.mpr endpt.nonempty
  have hord := endpt.order
  by_contra h0
  have hd0 : d = 0 := by omega
  rw [hd0, mul_zero] at hord
  omega

theorem terminal_free_of_sub {q d : ℕ} {D : CH.Digraph} {V U : Finset ℕ}
    (_endpt : Terminal q D U d) (hsub : U ⊆ V) (free : QFree D V q) : QFree D U q :=
  free.mono_set hsub

/-- `ShenRootedKernel.Terminal` girth ceiling (`g ≤ ⌈√|U|⌉`). -/
theorem terminal_girth_ceiling {q d : ℕ} {D : CH.Digraph} {U : Finset ℕ}
    (endpt : Terminal q D U d) :
    ∀ k ≤ d, U.card ≤ k * k → ¬ QFree D U k :=
  carrier_girth_ceiling endpt.nonempty endpt.degree

/-- `ShenRootedKernel.Terminal` exact girth `q + 1` whenever `q < d ≤ q + 2`. -/
theorem terminal_exact_girth_q_plus_one {q d : ℕ} {D : CH.Digraph} {U : Finset ℕ}
    (endpt : Terminal q D U d) (free : QFree D U q) (hd_le : d ≤ q + 2) :
    ¬ QFree D U (q + 1) := by
  have hq_lt : q < d := by
    by_contra hge
    push Not at hge
    exact (not_lt_of_ge endpt.order)
      (LeanCH.Results.above_diagonal_all hge D U endpt.nonempty endpt.degree free)
  exact carrier_exact_girth_q_plus_one endpt.nonempty endpt.degree hq_lt hd_le endpt.order

/-- `ShenRootedKernel.Terminal` all-`q` independence floor (`HasIndepSet D U ((q + 1) / 2)`). -/
theorem terminal_indep_half_girth {q d : ℕ} {D : CH.Digraph} {U : Finset ℕ}
    (endpt : Terminal q D U d) (hq : 3 ≤ q) (hd : 0 < d) (free : QFree D U q) :
    HasIndepSet D U ((q + 1) / 2) :=
  indep_half_girth hq hd endpt.nonempty endpt.degree free

/-- `ShenRootedKernel.Terminal` Lichiardopol `q = 3` (`AtTriangle`). -/
theorem terminal_indep_three_q3 {q d : ℕ} {D : CH.Digraph} {U : Finset ℕ}
    (endpt : Terminal q D U d) (hd : 0 < d) (free : QFree D U q) :
    AtTriangle q (HasIndepSet D U 3) :=
  carrier_indep_three_at_q3 free hd endpt.nonempty endpt.degree endpt.order

/-- `ShenRootedKernel.Terminal` Lichiardopol `q = 4`. -/
theorem terminal_indep_three_q4 {q d : ℕ} {D : CH.Digraph} {U : Finset ℕ}
    (endpt : Terminal q D U d) (hd : 0 < d) (free : QFree D U q) :
    q = 4 → HasIndepSet D U 3 :=
  carrier_indep_three_at_q4 free hd endpt.nonempty endpt.degree endpt.order

ch_catalog_forward exists_cycle_of_qfree_and_not_qfree_succ [hq, free, hnot]
ch_family_split_result exists_cycle_of_qfree_and_not_qfree_succ
ch_catalog_forward carrier_exists_exact_cycle_q_plus_one [hq, free, live, degree, hq_lt, hr_le, cap]
ch_family_split_result carrier_exists_exact_cycle_q_plus_one
ch_catalog_forward cycle_inter_indep_card_le [hC, hind]
-- Pass 5: retired 0-consumer `q3`/`q4` cycle_exterior & `terminal_indep_*` duplicates.
ch_catalog_forward terminal_live [endpt]
ch_catalog_forward terminal_degree [endpt]
ch_catalog_forward terminal_order [endpt]
ch_catalog_forward terminal_degree_pos [endpt]
ch_catalog_forward terminal_free_of_sub [_endpt, hsub, free]
ch_catalog_forward terminal_girth_ceiling [endpt]
ch_catalog_forward terminal_exact_girth_q_plus_one [endpt, free, hd_le]

ch_catalog_axioms cayley_ch_qfree_order_lower
ch_catalog_axioms carrier_group_labelled_ball_telescoping
ch_catalog_axioms acyclic_of_qfree_no_indep
ch_catalog_axioms sink_of_qfree_no_indep
ch_catalog_axioms cycle_exists_exterior_indep_vertex

end LeanCH.BR.HompeAndKernelShellBridge
