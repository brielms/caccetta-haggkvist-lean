import checkpoints.above_diagonal.AboveDiagonalAll
import checkpoints.shen_extension.BankRefinementReplay
import checkpoints.shen_extension.CatalogRuleRegistration
import checkpoints.shen_extension.CHFamilyDeclarations

/-!
# Independence Number (Lichiardopol `q = 3, 4` & All-`q` Shortest-Cycle Floor)
# and Above-Diagonal Girth Ceiling (`g ≤ ⌈√n⌉`, Exact Girth `q + 1` at `r ≤ q + 2`)

Catalog-ready native Lean 4.35.0 formalization aligned 1-to-1 with `CHGraphFamilies` and
`OutForkDefect` vocabulary:
- Uses `0 < r` (matching `Bad.degree_pos` and `CatalogSync.source_positive`), NOT `1 ≤ r`.
- States independence directly in `OutForkDefect.independent_set_asymmetry` /
  `independent_pair_asymmetry` / `model_no_nonadj_outDominated` vocabulary:
  `I ⊆ V`, `2 ≤ I.card`, `∀ x ∈ I, ∀ y ∈ I, D x y = false`, and explicit `a ∈ V`, `b ∈ V`,
  `a ≠ b`, `D a b = false`, `D b a = false`!
- Registers `ch_family_split_result` on the finite-carrier existential witnesses so
  `CHFamilyWorklist` unpacks them straight into `OutForkDefect` rules across all 16 leaves!

Adapted natively from PaperLib's `Lichiardopol.lean` (Apache 2.0, pinned commit `642cfe616ff9`)
plus `AboveDiagonalAll.above_diagonal_all`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.IndependenceAndGirthCatalog

open Finset BRq2 BRq3 BR45 CHRuleCatalog BankRefinementReplay Closure.ShortestCycleWeights

/-! ### 1. Native `OutForkDefect`-Aligned Independence & Stable-Between Predicates -/

/-- A subset `T ⊆ V` is independent in `D` (exact `OutForkDefect` convention: `= false` for all
pairs in `T`, including diagonal on loopless/`QFree` carriers). -/
def IndepSet (D : CH.Digraph) (V T : Finset ℕ) : Prop :=
  T ⊆ V ∧ ∀ x ∈ T, ∀ y ∈ T, D x y = false

/-- `(D, V)` contains an independent set of cardinality at least `k`. -/
def HasIndepSet (D : CH.Digraph) (V : Finset ℕ) (k : ℕ) : Prop :=
  ∃ T : Finset ℕ, IndepSet D V T ∧ k ≤ T.card

/-- Two disjoint subsets `S₁, S₂` have no arcs crossing in either direction. -/
def StableBetween (D : CH.Digraph) (S₁ S₂ : Finset ℕ) : Prop :=
  Disjoint S₁ S₂ ∧ ∀ x ∈ S₁, ∀ y ∈ S₂, D x y = false ∧ D y x = false

private lemma eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim

private lemma qfree_no_cycle3 {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V 3)
    {a b c : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : D a b = true) (hbc : D b c = true) (hca : D c a = true) : False :=
  free a 3 (by decide) le_rfl (.step hb hab (.step hc hbc (.step ha hca (.refl a))))

private lemma qfree_no_cycle4 {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V 4)
    {a b c d : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V)
    (hab : D a b = true) (hbc : D b c = true) (hcd : D c d = true) (hda : D d a = true) : False :=
  free a 4 (by decide) le_rfl (.step hb hab (.step hc hbc (.step hd hcd (.step ha hda (.refl a)))))

private lemma indep_triple {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V 3) {a b c : ℕ}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : D a b = false) (h2 : D b a = false)
    (h3 : D a c = false) (h4 : D c a = false)
    (h5 : D b c = false) (h6 : D c b = false) :
    HasIndepSet D V 3 := by
  classical
  have haa : D a a = false := eq_false_of_ne_true (loopfree free (by decide) ha)
  have hbb : D b b = false := eq_false_of_ne_true (loopfree free (by decide) hb)
  have hcc : D c c = false := eq_false_of_ne_true (loopfree free (by decide) hc)
  refine ⟨{a, b, c}, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · intro x hx y hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> assumption
  · rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
      card_singleton]

/-! ### 2. Transitive Tournament Sink & Linear Ordering on `QFree D V 3` -/

/-- Every nonempty `3`-free tournament `S ⊆ V` has a unique sink `s ∈ S` beaten by all other
vertices of `S`. -/
theorem tournament_sink {D : CH.Digraph} {V S : Finset ℕ}
    (free : QFree D V 3) (hSV : S ⊆ V) (hne : S.Nonempty)
    (hT : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y = true ∨ D y x = true) :
    ∃ s ∈ S, (∀ x ∈ S, D s x ≠ true) ∧ (∀ x ∈ S, x ≠ s → D x s = true) := by
  classical
  obtain ⟨s, hsS, hs_min⟩ := S.exists_min_image (fun x => (outN D S x).card) hne
  have hs_sink : ∀ x ∈ S, D s x ≠ true := by
    intro y hyS hsy
    have hsub : outN D S y ⊂ outN D S s := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro z hz
        obtain ⟨hzS, hyz⟩ := mem_outN.mp hz
        have hzs : z ≠ s := fun heq => by
          subst heq
          exact digonfree free (by omega) (hSV hsS) (hSV hyS) hsy hyz
        have hnot_zs : D z s ≠ true := fun hzs_arc =>
          qfree_no_cycle3 free (hSV hsS) (hSV hyS) (hSV hzS) hsy hyz hzs_arc
        have hsz : D s z = true := (hT s hsS z hzS hzs.symm).resolve_right hnot_zs
        exact mem_outN.mpr ⟨hzS, hsz⟩
      · intro heq
        have hy_in : y ∈ outN D S s := mem_outN.mpr ⟨hyS, hsy⟩
        rw [← heq] at hy_in
        exact loopfree free (by omega) (hSV hyS) (mem_outN.mp hy_in).2
    exact (hs_min y hyS).not_gt (card_lt_card hsub)
  refine ⟨s, hsS, hs_sink, fun x hxS hxs => ?_⟩
  exact (hT x hxS s hsS hxs).resolve_right (hs_sink x hxS)

/-- Every `3`-free tournament `S ⊆ V` admits a full linear ordering `l : List ℕ` of length
`S.card` whose earlier elements beat all later elements. -/
theorem tournament_linear_chain {D : CH.Digraph} {V S : Finset ℕ}
    (free : QFree D V 3) (hSV : S ⊆ V)
    (hT : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y = true ∨ D y x = true) :
    ∃ l : List ℕ, l.Nodup ∧ l.length = S.card ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧
      ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j → D l[i] l[j] = true := by
  classical
  suffices h : ∀ n, ∀ S : Finset ℕ, S.card = n → S ⊆ V →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y = true ∨ D y x = true) →
      ∃ l : List ℕ, l.Nodup ∧ l.length = S.card ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧
        ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j → D l[i] l[j] = true from
    h S.card S rfl hSV hT
  intro n
  induction n with
  | zero =>
    intro S hcard _ _
    have hSe : S = ∅ := card_eq_zero.mp hcard
    subst hSe
    exact ⟨[], List.nodup_nil, rfl, by simp, fun i _ hi _ _ => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    intro S hcard hSV' hT'
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨s, hsS, _, hs_in⟩ := tournament_sink free hSV' hne hT'
    let S' := S.erase s
    have hS'card : S'.card = n := by rw [card_erase_of_mem hsS]; omega
    have hS'sub : S' ⊆ S := erase_subset s S
    obtain ⟨l, hnodup, hlen, hmem, hadj⟩ := ih S' hS'card (hS'sub.trans hSV')
      (fun x hx y hy hne => hT' x (hS'sub hx) y (hS'sub hy) hne)
    have hs_nmem : s ∉ l := fun h => (mem_erase.mp ((hmem s).mp h)).1 rfl
    refine ⟨l ++ [s], ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnodup, List.nodup_singleton s, fun x hx y hy heq => ?_⟩
      rw [List.mem_singleton.mp hy] at heq
      exact hs_nmem (heq ▸ hx)
    · simp only [List.length_append, List.length_singleton, hlen, hS'card, hcard]
    · intro x
      simp only [List.mem_append, List.mem_singleton, hmem, S', mem_erase]
      constructor
      · rintro (⟨_, hxS⟩ | rfl)
        · exact hxS
        · exact hsS
      · intro hxS
        by_cases hxs : x = s
        · exact Or.inr hxs
        · exact Or.inl ⟨hxs, hxS⟩
    · intro i j hi hj hij
      simp only [List.length_append, List.length_singleton] at hi hj
      by_cases hjlt : j < l.length
      · have hilt : i < l.length := by omega
        rw [List.getElem_append_left hilt, List.getElem_append_left hjlt]
        exact hadj i j hilt hjlt hij
      · have hjeq : j = l.length := by omega
        have hilt : i < l.length := by omega
        rw [List.getElem_append_left hilt]
        have hright : (l ++ [s])[j] = s := by
          simp only [hjeq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        rw [hright]
        have hi_mem : l[i] ∈ S' := (hmem l[i]).mp (List.getElem_mem hilt)
        exact hs_in l[i] (hS'sub hi_mem) (mem_erase.mp hi_mem).1

private lemma sink_of_stable_singleton {D : CH.Digraph} {V S : Finset ℕ} {u₀ : ℕ}
    (free : QFree D V 3) (hα : ¬HasIndepSet D V 3) (hu₀ : u₀ ∈ V)
    (hSV : S ⊆ V) (hSne : S.Nonempty) (hstab : StableBetween D {u₀} S) :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y = true ∨ D y x = true) ∧
      ∃ s ∈ S, (∀ x ∈ S, D s x ≠ true) ∧ (∀ x ∈ S, x ≠ s → D x s = true) := by
  have hT : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y = true ∨ D y x = true := by
    intro x hx y hy hxy
    by_contra hnone
    push Not at hnone
    have hxu : x ≠ u₀ := fun heq =>
      disjoint_left.mp hstab.1 (mem_singleton_self u₀) (heq ▸ hx)
    have hyu : y ≠ u₀ := fun heq =>
      disjoint_left.mp hstab.1 (mem_singleton_self u₀) (heq ▸ hy)
    have hux := hstab.2 u₀ (mem_singleton_self u₀) x hx
    have huy := hstab.2 u₀ (mem_singleton_self u₀) y hy
    exact hα (indep_triple free hu₀ (hSV hx) (hSV hy) hxu.symm hyu.symm hxy
      hux.1 hux.2 huy.1 huy.2 (eq_false_of_ne_true hnone.1) (eq_false_of_ne_true hnone.2))
  exact ⟨hT, tournament_sink free hSV hSne hT⟩

/-! ### 3. Lichiardopol's `q = 3` and `q = 4` Independence Theorems (Native `CH.Digraph`) -/

private lemma base_layer_decomp {D : CH.Digraph} {V : Finset ℕ} {d₀ v : ℕ}
    (free : QFree D V 3) (hα : ¬HasIndepSet D V 3) (hd₀ : 0 < d₀)
    (hvV : v ∈ V) (hmin : ∀ x ∈ V, d₀ ≤ (outN D V x).card) (hvdeg : (outN D V v).card = d₀) :
    let A := outN D V v
    let B := inN D V v
    let C := V \ insert v (A ∪ B)
    C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → D x y = true ∨ D y x = true) ∧
      (∀ a ∈ A, outN D V a ⊆ A ∪ C) ∧
      1 + A.card + B.card + C.card = V.card ∧
      ∃ v₁ ∈ C, (∀ c ∈ C, D v₁ c ≠ true) ∧ (∀ c ∈ C, c ≠ v₁ → D c v₁ = true) ∧
        outN D V v₁ ⊆ B := by
  classical
  intro A B C
  have hAV : A ⊆ V := outN_subset
  have hBV : B ⊆ V := fun _ h => (mem_inN.mp h).1
  have hCV : C ⊆ V := sdiff_subset
  have hdisj_AB : Disjoint A B := disjoint_left.mpr fun x hxA hxB =>
    digonfree free (by omega) hvV (hAV hxA) (mem_outN.mp hxA).2 (mem_inN.mp hxB).2
  have hv_notAB : v ∉ A ∪ B := by
    intro h
    rcases mem_union.mp h with hA | hB
    · exact loopfree free (by omega) hvV (mem_outN.mp hA).2
    · exact loopfree free (by omega) hvV (mem_inN.mp hB).2
  have hpart : 1 + A.card + B.card + C.card = V.card := by
    have hsub : insert v (A ∪ B) ⊆ V := insert_subset hvV (union_subset hAV hBV)
    have h1 : C.card + (insert v (A ∪ B)).card = V.card := card_sdiff_add_card_eq_card hsub
    rw [card_insert_of_notMem hv_notAB, card_union_of_disjoint hdisj_AB] at h1
    omega
  have hno_AB : ∀ a ∈ A, outN D V a ⊆ A ∪ C := by
    intro a ha x hx
    obtain ⟨hxV, hax⟩ := mem_outN.mp hx
    by_cases hxA : x ∈ A
    · exact mem_union_left C hxA
    · refine mem_union_right A (mem_sdiff.mpr ⟨hxV, fun hins => ?_⟩)
      rcases mem_insert.mp hins with rfl | hxAB
      · exact digonfree free (by omega) hvV (hAV ha) (mem_outN.mp ha).2 hax
      · rcases mem_union.mp hxAB with hxA' | hxB
        · exact hxA hxA'
        · exact qfree_no_cycle3 free hvV (hAV ha) hxV (mem_outN.mp ha).2 hax (mem_inN.mp hxB).2
  have hC_ne : C.Nonempty := by
    by_contra hCe
    rw [not_nonempty_iff_eq_empty] at hCe
    have hA_card : A.card = d₀ := hvdeg
    obtain ⟨a, haA⟩ : A.Nonempty := card_pos.mp (by omega)
    have hsub : outN D V a ⊆ A.erase a := by
      intro x hx
      have hxAC := hno_AB a haA hx
      rw [hCe, union_empty] at hxAC
      refine mem_erase.mpr ⟨fun heq => ?_, hxAC⟩
      exact loopfree free (by omega) (hAV haA) (heq ▸ (mem_outN.mp hx).2)
    have hle := (hmin a (hAV haA)).trans (card_le_card hsub)
    rw [card_erase_of_mem haA, hvdeg] at hle
    omega
  have hstab_vC : StableBetween D {v} C := by
    refine ⟨disjoint_left.mpr fun x hxv hxC =>
      (mem_sdiff.mp hxC).2 ((mem_singleton.mp hxv).symm ▸ mem_insert_self v _), ?_⟩
    intro x hxv y hyC
    rw [mem_singleton.mp hxv]
    have hnot := (mem_sdiff.mp hyC).2
    exact ⟨eq_false_of_ne_true fun hvy => hnot (mem_insert_of_mem (mem_union_left B (mem_outN.mpr ⟨hCV hyC, hvy⟩))),
      eq_false_of_ne_true fun hyv => hnot (mem_insert_of_mem (mem_union_right A (mem_inN.mpr ⟨hCV hyC, hyv⟩)))⟩
  obtain ⟨hTC, v₁, hv₁C, hv₁_sink, hv₁_in⟩ :=
    sink_of_stable_singleton free hα hvV hCV hC_ne hstab_vC
  have hv₁_out : outN D V v₁ ⊆ B := by
    intro w hw
    obtain ⟨hwV, hv₁w⟩ := mem_outN.mp hw
    by_cases hwC : w ∈ C
    · exact (hv₁_sink w hwC hv₁w).elim
    · have hwin : w ∈ insert v (A ∪ B) := by
        by_contra hnot
        exact hwC (mem_sdiff.mpr ⟨hwV, hnot⟩)
      rcases mem_insert.mp hwin with hwv | hwAB
      · rw [hwv] at hv₁w
        exact Bool.noConfusion (hv₁w.symm.trans (hstab_vC.2 v (mem_singleton_self v) v₁ hv₁C).2)
      · rcases mem_union.mp hwAB with hwA | hwB
        · have hsub := hno_AB w hwA
          have hexC : ∃ w₂ ∈ outN D V w, w₂ ∉ A := by
            by_contra hnone
            push Not at hnone
            have hsubA : outN D V w ⊆ A.erase w := fun z hz =>
              mem_erase.mpr ⟨fun heq => loopfree free (by omega) hwV (heq ▸ (mem_outN.mp hz).2),
                hnone z hz⟩
            have hle := (hmin w hwV).trans (card_le_card hsubA)
            rw [card_erase_of_mem hwA, hvdeg] at hle
            omega
          obtain ⟨w₂, hw₂_out, hw₂_nA⟩ := hexC
          have hw₂C : w₂ ∈ C := (mem_union.mp (hsub hw₂_out)).resolve_left hw₂_nA
          by_cases hw₂_eq : w₂ = v₁
          · subst hw₂_eq
            exact (digonfree free (by omega) (hCV hv₁C) hwV hv₁w (mem_outN.mp hw₂_out).2).elim
          · exact (qfree_no_cycle3 free (hCV hv₁C) hwV (hCV hw₂C) hv₁w
              (mem_outN.mp hw₂_out).2 (hv₁_in w₂ hw₂C hw₂_eq)).elim
        · exact hwB
  exact ⟨hC_ne, hTC, hno_AB, hpart, v₁, hv₁C, hv₁_sink, hv₁_in, hv₁_out⟩

/-- **Lichiardopol's Theorem (`q = 3`):** every nonempty `3`-free digraph on `V` with min
out-degree `≥ r > 0` and `V.card ≤ 3 * r` contains an independent `3`-set. -/
theorem lichiardopol_q3 {D : CH.Digraph} {V : Finset ℕ} {r : ℕ}
    (free : QFree D V 3) (live : V.Nonempty) (hr : 0 < r)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (cap : V.card ≤ 3 * r) :
    HasIndepSet D V 3 := by
  classical
  by_contra hα
  obtain ⟨v, hvV, hv_min⟩ := V.exists_min_image (fun x => (outN D V x).card) live
  set d₀ := (outN D V v).card
  change ∀ x ∈ V, d₀ ≤ (outN D V x).card at hv_min
  have hrd₀ : r ≤ d₀ := degree v hvV
  have hd₀ : 0 < d₀ := lt_of_lt_of_le hr hrd₀
  have hcard₀ : V.card ≤ 3 * d₀ := cap.trans (Nat.mul_le_mul_left 3 hrd₀)
  let A := outN D V v
  have hA_card : A.card = d₀ := rfl
  let B := inN D V v
  let C := V \ insert v (A ∪ B)
  obtain ⟨hC_ne, _, hno_AB, hpart, v₁, hv₁C, _, hv₁_in, hv₁_out⟩ :=
    base_layer_decomp free hα hd₀ hvV hv_min rfl
  change 1 + A.card + B.card + C.card = V.card at hpart
  have hAV : A ⊆ V := outN_subset
  have hBV : B ⊆ V := fun _ h => (mem_inN.mp h).1
  have hCV : C ⊆ V := sdiff_subset
  have hdisj_AB : Disjoint A B := disjoint_left.mpr fun x hxA hxB =>
    digonfree free (by omega) hvV (hAV hxA) (mem_outN.mp hxA).2 (mem_inN.mp hxB).2
  let B₁ := outN D V v₁
  have hB₁_card : d₀ ≤ B₁.card := hv_min v₁ (hCV hv₁C)
  have hB₁_ne : B₁.Nonempty := card_pos.mp (by omega)
  have hB_ge : d₀ ≤ B.card := hB₁_card.trans (card_le_card hv₁_out)
  have hC_pos : 1 ≤ C.card := card_pos.mpr hC_ne
  have hC_lt : C.card < d₀ := by omega
  have hB₁_no_C : ∀ b ∈ B₁, ∀ c ∈ C, D b c ≠ true := by
    intro b hb c hc hbc
    by_cases hcv : c = v₁
    · subst hcv; exact digonfree free (by omega) (hCV hv₁C) (hBV (hv₁_out hb)) (mem_outN.mp hb).2 hbc
    · exact qfree_no_cycle3 free (hCV hc) (hCV hv₁C) (hBV (hv₁_out hb))
        (hv₁_in c hc hcv) (mem_outN.mp hb).2 hbc
  let A₁ := A ∩ inN D V v₁
  let A₀ := A \ inN D V v₁
  have hA₁_sub : A₁ ⊆ A := inter_subset_left
  have hA₀_sub : A₀ ⊆ A := sdiff_subset
  have hA_split : A₁.card + A₀.card = d₀ := by
    rw [add_comm]; exact card_sdiff_add_card_inter A (inN D V v₁)
  have hA₀_stab : StableBetween D {v₁} A₀ := by
    refine ⟨disjoint_left.mpr fun x hxv hxA₀ => ?_, fun x hxv a haA₀ => ?_⟩
    · rw [mem_singleton.mp hxv] at hxA₀
      exact (mem_sdiff.mp hv₁C).2 (mem_insert_of_mem (mem_union_left B (hA₀_sub hxA₀)))
    · rw [mem_singleton.mp hxv]
      refine ⟨eq_false_of_ne_true fun hv₁a => disjoint_left.mp hdisj_AB (hA₀_sub haA₀)
        (hv₁_out (mem_outN.mpr ⟨hAV (hA₀_sub haA₀), hv₁a⟩)),
        eq_false_of_ne_true fun hav₁ => (mem_sdiff.mp haA₀).2 (mem_inN.mpr ⟨hAV (hA₀_sub haA₀), hav₁⟩)⟩
  have hA₁_ne : A₁.Nonempty := by
    by_contra hA₁e
    rw [not_nonempty_iff_eq_empty] at hA₁e
    have hA₀_eq : A₀ = A := by
      ext x
      simp only [A₀, mem_sdiff]
      exact ⟨fun h => h.1, fun hx => ⟨hx, fun hxin => by
        have : x ∈ A₁ := mem_inter.mpr ⟨hx, hxin⟩
        rw [hA₁e] at this; exact notMem_empty x this⟩⟩
    have hA_ne : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨_, a_sink, ha_mem, ha_sink, _⟩ :=
      sink_of_stable_singleton free hα (hCV hv₁C) hAV hA_ne (hA₀_eq ▸ hA₀_stab)
    have ha_out : outN D V a_sink ⊆ C.erase v₁ := by
      intro w hw
      have hwC : w ∈ C := (mem_union.mp (hno_AB a_sink ha_mem hw)).resolve_left fun hwA =>
        ha_sink w hwA (mem_outN.mp hw).2
      refine mem_erase.mpr ⟨fun heq => ?_, hwC⟩
      have ha_in : a_sink ∈ A₁ := mem_inter.mpr ⟨ha_mem, mem_inN.mpr ⟨hAV ha_mem, heq ▸ (mem_outN.mp hw).2⟩⟩
      rw [hA₁e] at ha_in; exact notMem_empty a_sink ha_in
    have hle : d₀ ≤ (C.erase v₁).card := (hv_min a_sink (hAV ha_mem)).trans (card_le_card ha_out)
    have hce : (C.erase v₁).card = C.card - 1 := card_erase_of_mem hv₁C
    omega
  obtain ⟨a₁, ha₁⟩ := hA₁_ne
  have hstab_A₁B₁ : StableBetween D A₁ B₁ := by
    refine ⟨hdisj_AB.mono hA₁_sub hv₁_out, fun a ha b hb =>
      ⟨eq_false_of_ne_true fun hab => ?_, eq_false_of_ne_true fun hba => ?_⟩⟩
    · exact qfree_no_cycle3 free hvV (hAV (hA₁_sub ha)) (hBV (hv₁_out hb))
        (mem_outN.mp (hA₁_sub ha)).2 hab (mem_inN.mp (hv₁_out hb)).2
    · exact qfree_no_cycle3 free (hAV (hA₁_sub ha)) (hCV hv₁C) (hBV (hv₁_out hb))
        (mem_inN.mp (mem_inter.mp ha).2).2 (mem_outN.mp hb).2 hba
  have hstab_a₁B₁ : StableBetween D {a₁} B₁ :=
    ⟨disjoint_singleton_left.mpr (disjoint_left.mp hstab_A₁B₁.1 ha₁),
     fun x hx b hb => by rw [mem_singleton.mp hx]; exact hstab_A₁B₁.2 a₁ ha₁ b hb⟩
  obtain ⟨_, b_sink, hb_mem, hb_sink, _⟩ :=
    sink_of_stable_singleton free hα (hAV (hA₁_sub ha₁)) (hv₁_out.trans hBV) hB₁_ne hstab_a₁B₁
  have hb_out : outN D V b_sink ⊆ insert v (A₀ ∪ (B \ B₁)) := by
    intro w hw
    obtain ⟨hwV, hbw⟩ := mem_outN.mp hw
    by_cases hwv : w = v
    · rw [hwv]; exact mem_insert_self v _
    · refine mem_insert_of_mem ?_
      by_cases hwA : w ∈ A
      · refine mem_union_left _ (mem_sdiff.mpr ⟨hwA, fun hwv₁ => ?_⟩)
        exact Bool.noConfusion (hbw.symm.trans (hstab_A₁B₁.2 w (mem_inter.mpr ⟨hwA, hwv₁⟩) b_sink hb_mem).2)
      · have hw_nC : w ∉ C := fun hwC => hB₁_no_C b_sink hb_mem w hwC hbw
        have hwin : w ∈ insert v (A ∪ B) := by
          by_contra hnot; exact hw_nC (mem_sdiff.mpr ⟨hwV, hnot⟩)
        have hwB : w ∈ B := ((mem_insert.mp hwin).resolve_left hwv |> mem_union.mp).resolve_left hwA
        exact mem_union_right _ (mem_sdiff.mpr ⟨hwB, fun hwB₁ => hb_sink w hwB₁ hbw⟩)
  have hb_card : d₀ ≤ 1 + A₀.card + (B \ B₁).card := by
    have h1 := (hv_min b_sink (hBV (hv₁_out hb_mem))).trans (card_le_card hb_out)
    have h2 := card_insert_le v (A₀ ∪ (B \ B₁))
    have h3 := card_union_le A₀ (B \ B₁)
    omega
  have hB_split : (B \ B₁).card + B₁.card = B.card := card_sdiff_add_card_eq_card hv₁_out
  have hA₁C_le : A₁.card + C.card ≤ d₀ := by omega
  by_cases hA₀_ne : A₀.Nonempty
  · obtain ⟨_, a₀_sink, ha₀_mem, ha₀_sink, _⟩ :=
      sink_of_stable_singleton free hα (hCV hv₁C) (hA₀_sub.trans hAV) hA₀_ne hA₀_stab
    have ha₀_out : outN D V a₀_sink ⊆ A₁ ∪ C.erase v₁ := by
      intro w hw
      rcases mem_union.mp (hno_AB a₀_sink (hA₀_sub ha₀_mem) hw) with hwA | hwC
      · by_cases hwA₁ : w ∈ A₁
        · exact mem_union_left _ hwA₁
        · have hwA₀ : w ∈ A₀ := mem_sdiff.mpr ⟨hwA, fun h => hwA₁ (mem_inter.mpr ⟨hwA, h⟩)⟩
          exact (ha₀_sink w hwA₀ (mem_outN.mp hw).2).elim
      · refine mem_union_right _ (mem_erase.mpr ⟨fun heq => ?_, hwC⟩)
        exact (mem_sdiff.mp ha₀_mem).2 (mem_inN.mpr ⟨hAV (hA₀_sub ha₀_mem), heq ▸ (mem_outN.mp hw).2⟩)
    have h1 : d₀ ≤ (A₁ ∪ C.erase v₁).card := (hv_min a₀_sink (hAV (hA₀_sub ha₀_mem))).trans (card_le_card ha₀_out)
    have h2 : (A₁ ∪ C.erase v₁).card ≤ A₁.card + (C.erase v₁).card := card_union_le A₁ (C.erase v₁)
    have hce : (C.erase v₁).card = C.card - 1 := card_erase_of_mem hv₁C
    omega
  · rw [not_nonempty_iff_eq_empty] at hA₀_ne
    rw [hA₀_ne, card_empty, add_zero] at hA_split
    omega

/-- **Lichiardopol's Theorem (`q = 4`):** every nonempty `4`-free digraph on `V` with min
out-degree `≥ r > 0` and `V.card ≤ 4 * r` contains an independent `3`-set. -/
theorem lichiardopol_q4 {D : CH.Digraph} {V : Finset ℕ} {r : ℕ}
    (free : QFree D V 4) (live : V.Nonempty) (hr : 0 < r)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (cap : V.card ≤ 4 * r) :
    HasIndepSet D V 3 := by
  classical
  have free3 : QFree D V 3 := free.mono_bound (by decide : 3 ≤ 4)
  by_contra hα
  obtain ⟨v, hvV, hv_min⟩ := V.exists_min_image (fun x => (outN D V x).card) live
  set d₀ := (outN D V v).card
  change ∀ x ∈ V, d₀ ≤ (outN D V x).card at hv_min
  have hrd₀ : r ≤ d₀ := degree v hvV
  have hd₀ : 0 < d₀ := lt_of_lt_of_le hr hrd₀
  have hcard₀ : V.card ≤ 4 * d₀ := cap.trans (Nat.mul_le_mul_left 4 hrd₀)
  let A := outN D V v
  have hA_card : A.card = d₀ := rfl
  let B := inN D V v
  let C := V \ insert v (A ∪ B)
  obtain ⟨_, hTC, hno_AB, hpart, v₁, hv₁C, _, _, hv₁_out⟩ :=
    base_layer_decomp free3 hα hd₀ hvV hv_min rfl
  change 1 + A.card + B.card + C.card = V.card at hpart
  have hAV : A ⊆ V := outN_subset
  have hBV : B ⊆ V := fun _ h => (mem_inN.mp h).1
  have hCV : C ⊆ V := sdiff_subset
  have hdisj_AB : Disjoint A B := disjoint_left.mpr fun x hxA hxB =>
    digonfree free3 (by omega) hvV (hAV hxA) (mem_outN.mp hxA).2 (mem_inN.mp hxB).2
  have hB_ge : d₀ ≤ B.card := (hv_min v₁ (hCV hv₁C)).trans (card_le_card hv₁_out)
  have hC_le : C.card + 1 ≤ 2 * d₀ := by omega
  obtain ⟨b₀, hb₀⟩ : (outN D V v₁).Nonempty := card_pos.mp (lt_of_lt_of_le hd₀ (hv_min v₁ (hCV hv₁C)))
  have hstab_v₁A : StableBetween D {v₁} A := by
    refine ⟨disjoint_left.mpr fun x hxv hxA => ?_, fun x hxv a ha => ?_⟩
    · rw [mem_singleton.mp hxv] at hxA
      exact (mem_sdiff.mp hv₁C).2 (mem_insert_of_mem (mem_union_left B hxA))
    · rw [mem_singleton.mp hxv]
      refine ⟨eq_false_of_ne_true fun hv₁a => disjoint_left.mp hdisj_AB ha
        (hv₁_out (mem_outN.mpr ⟨hAV ha, hv₁a⟩)), eq_false_of_ne_true fun hav₁ => ?_⟩
      exact qfree_no_cycle4 free hvV (hAV ha) (hCV hv₁C) (hBV (hv₁_out hb₀))
        (mem_outN.mp ha).2 hav₁ (mem_outN.mp hb₀).2 (mem_inN.mp (hv₁_out hb₀)).2
  have hA_ne : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨_, u_d, hu_dA, hu_d_sink, hu_d_in⟩ :=
    sink_of_stable_singleton free3 hα (hCV hv₁C) hAV hA_ne hstab_v₁A
  have hu_d_out : outN D V u_d ⊆ C := fun w hw =>
    (mem_union.mp (hno_AB u_d hu_dA hw)).resolve_left fun hwA => hu_d_sink w hwA (mem_outN.mp hw).2
  obtain ⟨l, _, hl_len, hl_mem, hl_adj⟩ := tournament_linear_chain free3 hCV hTC
  have hex_k : ∃ k : Fin l.length, d₀ ≤ k.val + 1 ∧ D u_d l[k.val] = true := by
    by_contra hno
    push Not at hno
    let I : Finset (Fin l.length) := univ.filter fun i => i.val + 1 < d₀
    have hI_card : I.card ≤ d₀ - 1 := by
      let f : I ↪ Fin (d₀ - 1) :=
        ⟨fun i => ⟨i.1.val, by have := (mem_filter.mp i.2).2; omega⟩,
         fun a b hab => by
           have hval := congrArg Fin.val hab
           dsimp only at hval
           exact Subtype.ext (Fin.ext hval)⟩
      simpa using Fintype.card_le_of_injective f f.injective
    have hsub : outN D V u_d ⊆ I.image fun i => l[i.val] := by
      intro w hw
      obtain ⟨k_nat, hk_lt, hk_eq⟩ := List.getElem_of_mem ((hl_mem w).mpr (hu_d_out hw))
      have hk_lt_d₀ : k_nat + 1 < d₀ :=
        Nat.lt_of_not_ge fun hge => hno ⟨k_nat, hk_lt⟩ hge (hk_eq.symm ▸ (mem_outN.mp hw).2)
      exact mem_image.mpr ⟨⟨k_nat, hk_lt⟩, mem_filter.mpr ⟨mem_univ _, hk_lt_d₀⟩, hk_eq⟩
    have hle := (hv_min u_d (hAV hu_dA)).trans ((card_le_card hsub).trans (card_image_le.trans hI_card))
    omega
  obtain ⟨k, hk_ge, h_ud_wk⟩ := hex_k
  let w_k := l[k.val]
  have hwkC : w_k ∈ C := (hl_mem w_k).mp (List.getElem_mem k.isLt)
  have hex_z : ∃ z ∈ outN D V w_k, z ∉ C := by
    by_contra hno
    push Not at hno
    let J : Finset (Fin l.length) := univ.filter fun j => k.val < j.val
    have hJ_card : J.card ≤ d₀ - 1 := by
      let f : J ↪ Fin (d₀ - 1) :=
        ⟨fun j => ⟨j.1.val - (k.val + 1), by
            have hj := (mem_filter.mp j.2).2
            have hlt := j.1.isLt
            omega⟩,
         fun a b hab => by
            have ha := (mem_filter.mp a.2).2
            have hb := (mem_filter.mp b.2).2
            have hval := congrArg Fin.val hab
            dsimp only at hval
            exact Subtype.ext (Fin.ext (by omega))⟩
      simpa using Fintype.card_le_of_injective f f.injective
    have hsub : outN D V w_k ⊆ J.image fun j => l[j.val] := by
      intro z hz
      have hzC : z ∈ C := hno z hz
      obtain ⟨j_nat, hj_lt, hj_eq⟩ := List.getElem_of_mem ((hl_mem z).mpr hzC)
      have hz_adj : D l[k.val] l[j_nat] = true := hj_eq.symm ▸ (mem_outN.mp hz).2
      have hkj : k.val < j_nat := by
        rcases lt_trichotomy k.val j_nat with hlt | heq | hgt
        · exact hlt
        · have hz_eq : l[j_nat] = l[k.val] := by congr 1; exact heq.symm
          rw [hz_eq] at hz_adj
          exact (loopfree free3 (by omega) (hCV hwkC) hz_adj).elim
        · exact (digonfree free3 (by omega) (hCV ((hl_mem _).mp (List.getElem_mem hj_lt)))
            (hCV hwkC) (hl_adj j_nat k.val hj_lt k.isLt hgt) hz_adj).elim
      exact mem_image.mpr ⟨⟨j_nat, hj_lt⟩, mem_filter.mpr ⟨mem_univ _, hkj⟩, hj_eq⟩
    have hle := (hv_min w_k (hCV hwkC)).trans ((card_le_card hsub).trans (card_image_le.trans hJ_card))
    omega
  obtain ⟨z, hz_out, hz_nC⟩ := hex_z
  obtain ⟨hzV, hwz⟩ := mem_outN.mp hz_out
  have hzin : z ∈ insert v (A ∪ B) := by
    by_contra hnot; exact hz_nC (mem_sdiff.mpr ⟨hzV, hnot⟩)
  rcases mem_insert.mp hzin with rfl | hzAB
  · exact qfree_no_cycle3 free3 hvV (hAV hu_dA) (hCV hwkC) (mem_outN.mp hu_dA).2 h_ud_wk hwz
  · rcases mem_union.mp hzAB with hzA | hzB
    · by_cases hzu : z = u_d
      · subst hzu; exact digonfree free3 (by omega) (hAV hu_dA) (hCV hwkC) h_ud_wk hwz
      · exact qfree_no_cycle3 free3 (hAV hu_dA) (hCV hwkC) hzV h_ud_wk hwz (hu_d_in z hzA hzu)
    · exact qfree_no_cycle4 free hvV (hAV hu_dA) (hCV hwkC) hzV
        (mem_outN.mp hu_dA).2 h_ud_wk hwz (mem_inN.mp hzB).2

/-! ### 4. All-`q` Shortest-Cycle Chordless Independence Floor (`α ≥ (q + 1) / 2`) -/

private lemma exists_closed_walk_of_min_outdeg_one {D : CH.Digraph} {V : Finset ℕ}
    (live : V.Nonempty) (hmin : ∀ x ∈ V, 1 ≤ (outN D V x).card) :
    ∃ L, 1 ≤ L ∧ ∃ v ∈ V, Walk D V v v L := by
  classical
  have hnext : ∀ x, x ∈ V → ∃ y ∈ V, D x y = true := fun x hx => by
    obtain ⟨y, hy⟩ := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hmin x hx))
    exact ⟨y, (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
  obtain ⟨v₀, hv₀⟩ := live
  let step : ℕ → ℕ := fun x => if hx : x ∈ V then (hnext x hx).choose else x
  let seq : ℕ → ℕ := fun n => step^[n] v₀
  have hstep_eq : ∀ x (hx : x ∈ V), step x = (hnext x hx).choose := fun x hx => by
    dsimp only [step]
    split_ifs
    rfl
  have hseqV : ∀ n, seq n ∈ V := by
    intro n
    induction n with
    | zero => exact hv₀
    | succ n ih =>
      dsimp only [seq]
      rw [Function.iterate_succ_apply', hstep_eq _ ih]
      exact (hnext _ ih).choose_spec.1
  have hseqE : ∀ n, D (seq n) (seq (n + 1)) = true := fun n => by
    dsimp only [seq]
    rw [Function.iterate_succ_apply', hstep_eq _ (hseqV n)]
    exact (hnext _ (hseqV n)).choose_spec.2
  have hwalk : ∀ a k, Walk D V (seq a) (seq (a + k)) k := by
    intro a k
    induction k generalizing a with
    | zero => exact Walk.refl (seq a)
    | succ k ih =>
      have h1 := Walk.step (hseqV (a + 1)) (hseqE a) (ih (a + 1))
      simpa only [show a + 1 + k = a + (k + 1) by omega] using h1
  have hnotinj : ¬Set.InjOn seq (range (V.card + 1) : Set ℕ) := by
    intro hinj
    have hsub : (range (V.card + 1)).image seq ⊆ V := by
      intro y hy
      obtain ⟨k, _, rfl⟩ := mem_image.mp hy
      exact hseqV k
    have hcard := card_le_card hsub
    rw [card_image_of_injOn hinj, card_range] at hcard
    omega
  unfold Set.InjOn at hnotinj
  push Not at hnotinj
  obtain ⟨i, hi, j, hj, heq, hne⟩ := hnotinj
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨j - i, by omega, seq i, hseqV i, ?_⟩
    have w := hwalk i (j - i)
    rw [show i + (j - i) = j by omega, ← heq] at w
    exact w
  · exact (hne rfl).elim
  · refine ⟨i - j, by omega, seq j, hseqV j, ?_⟩
    have w := hwalk j (i - j)
    rw [show j + (i - j) = i by omega, heq] at w
    exact w

private lemma walk_between_cycle {D : CH.Digraph} {V : Finset ℕ} {f : ℕ → ℕ} {g : ℕ}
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

/-- **All-`q` Shortest-Cycle Chordless Independence Floor (core):**
every nonempty `q`-free digraph (`3 ≤ q`) with minimum out-degree `≥ r > 0` contains an
independent set `I ⊆ V` of size `≥ (q + 1) / 2 ≥ 2` (exact `OutForkDefect` `= false` vocabulary). -/
theorem indep_half_girth {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (hq : 3 ≤ q) (hr : 0 < r) (live : V.Nonempty)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (free : QFree D V q) :
    HasIndepSet D V ((q + 1) / 2) := by
  classical
  have hex := exists_closed_walk_of_min_outdeg_one live (fun x hx => (by omega : 1 ≤ r).trans (degree x hx))
  let g := Nat.find hex
  have hg_spec : 1 ≤ g ∧ ∃ v ∈ V, Walk D V v v g := Nat.find_spec hex
  have hg_min : ∀ m < g, ¬(1 ≤ m ∧ ∃ v ∈ V, Walk D V v v m) := fun m hm => Nat.find_min hex hm
  obtain ⟨v, _, w⟩ := hg_spec.2
  have hgq : q + 1 ≤ g := by
    by_contra! hle
    exact free v g hg_spec.1 (by omega) w
  obtain ⟨f, hf0, hfg, hfe⟩ := w.toFun
  have hfV : ∀ i < g, f i ∈ V := fun i hi => by
    by_cases hi0 : i = 0
    · subst hi0; rw [hf0, ← hfg]; exact (hfe (g - 1) (by omega)).1 |> fun h => by
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ g)] using h
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using (hfe (i - 1) (by omega)).1
  have hfe_mod : ∀ i < g, D (f i) (f ((i + 1) % g)) = true := fun i hi => by
    by_cases hlast : i + 1 = g
    · rw [hlast, Nat.mod_self, hf0, ← hfg, ← hlast]; exact (hfe i hi).2
    · rw [Nat.mod_eq_of_lt (by omega)]; exact (hfe i hi).2
  have hinj : ∀ i < g, ∀ j < g, f i = f j → i = j := by
    intro i hi j hj heq
    by_contra hne
    rcases lt_trichotomy i j with hij | rfl | hji
    · have wc := walk_between_cycle (by omega : 0 < g) hfV hfe_mod hij.le hj.le
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, ← heq] at wc
      exact hg_min (j - i) (by omega) ⟨by omega, f i, hfV i hi, wc⟩
    · exact hne rfl
    · have wc := walk_between_cycle (by omega : 0 < g) hfV hfe_mod hji.le hi.le
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, heq] at wc
      exact hg_min (i - j) (by omega) ⟨by omega, f j, hfV j hj, wc⟩
  have hchordless : ∀ i < g, ∀ j < g, D (f i) (f j) = true → j = (i + 1) % g := by
    intro i hi j hj harc
    by_contra hne
    by_cases hij : i = j
    · subst hij; exact loopfree free (by omega) (hfV i hi) harc
    · by_cases hlt : i < j
      · have hdist : 2 ≤ j - i := by
          have : i + 1 < g := by omega
          rw [Nat.mod_eq_of_lt this] at hne
          omega
        have w1 := walk_between_cycle (by omega : 0 < g) hfV hfe_mod (by omega : j ≤ g) le_rfl
        have w2 := walk_between_cycle (by omega : 0 < g) hfV hfe_mod (Nat.zero_le i) hi.le
        rw [Nat.mod_eq_of_lt hj, Nat.mod_self] at w1
        rw [Nat.zero_mod, Nat.mod_eq_of_lt hi, Nat.sub_zero] at w2
        have wc := Walk.step (hfV j hj) harc (w1.append w2)
        exact hg_min ((g - j) + i + 1) (by omega) ⟨by omega, f i, hfV i hi, wc⟩
      · have hgt : j < i := by omega
        have hnot_wrap : ¬(i = g - 1 ∧ j = 0) := by
          rintro ⟨rfl, rfl⟩
          apply hne
          rw [show g - 1 + 1 = g by omega, Nat.mod_self]
        have w0 := walk_between_cycle (by omega : 0 < g) hfV hfe_mod hgt.le hi.le
        rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at w0
        have wc := Walk.step (hfV j hj) harc w0
        exact hg_min ((i - j) + 1) (by omega) ⟨by omega, f i, hfV i hi, wc⟩
  let m := g / 2
  let T := (range m).image (fun t => f (2 * t))
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact hfV (2 * t) (by have := mem_range.mp ht; omega)
  · intro x hx y hy
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    have hs' := mem_range.mp hs
    have ht' := mem_range.mp ht
    refine eq_false_of_ne_true fun harc => ?_
    have hch := hchordless (2 * s) (by omega) (2 * t) (by omega) harc
    have hlt2 : 2 * s + 1 < g := by omega
    rw [Nat.mod_eq_of_lt hlt2] at hch
    omega
  · have hcard : T.card = m := by
      rw [card_image_of_injOn]
      · exact card_range m
      · intro s hs t ht heq
        have hs' := mem_range.mp hs
        have ht' := mem_range.mp ht
        have := hinj (2 * s) (by omega) (2 * t) (by omega) heq
        omega
    omega

/-- Every `ShortestCycleWeights.Model` has positive out-degree at every vertex (`1 ≤ |outN x|`). -/
theorem model_min_outdeg_one {q budget : ℕ} (X : Model q budget) :
    ∀ x ∈ X.V, 1 ≤ (outN X.D X.V x).card := by
  intro x hxV
  by_contra hlt
  have hemp : outN X.D X.V x = ∅ := card_eq_zero.mp (by omega)
  have hst := X.strict x hxV
  have hout0 : WeightedSD.outW X.D X.V (fun v => (X.weights v : ℚ)) x = 0 := by
    rw [WeightedSD.outW_eq_mass, hemp, WeightedSD.mass, sum_empty]
  have hrow_eq : WeightedSD.row q X.D X.V (fun v => (X.weights v : ℚ)) x = (X.weights x : ℚ) := by
    rw [WeightedSD.row, hout0, mul_zero, add_zero]
  have hle : (X.weights x : ℚ) ≤ WeightedSD.mass X.V (fun v => (X.weights v : ℚ)) :=
    single_le_sum (fun v _ => (Nat.cast_nonneg (α := ℚ) (X.weights v))) hxV
  rw [hrow_eq] at hst
  exact hst.not_ge hle

/-- **Direct `OutForkDefect` Bridge on EVERY `Model` (`dualSource`, `weightedSource`,
`feederReverseSource` across ALL 16 leaves!):**
Produces an unpacked independent set `I ⊆ X.V` (`2 ≤ I.card`, `(q + 1) / 2 ≤ I.card`,
`∀ x ∈ I, ∀ y ∈ I, X.D x y = false`) PLUS an explicit non-adjacent pair `a, b ∈ I` (`a ∈ X.V`,
`b ∈ X.V`, `a ≠ b`, `X.D a b = false`, `X.D b a = false`) matching EVERY premise of
`OutForkDefect.independent_set_asymmetry`, `independent_pair_asymmetry`,
`independent_pair_symmDiff_floor`, and `model_no_nonadj_outDominated`! -/
theorem model_indep_witness {q budget : ℕ} (X : Model q budget) (hq : 3 ≤ q) :
    ∃ I : Finset ℕ, I ⊆ X.V ∧ 2 ≤ I.card ∧ I ≠ X.V ∧ (q + 1) / 2 ≤ I.card ∧
      (∀ x ∈ I, ∀ y ∈ I, X.D x y = false) ∧
      (∀ x ∈ X.V \ I, WeightedSD.mass X.V (fun v => (X.weights v : ℚ)) <
        WeightedSD.row q X.D X.V (fun v => (X.weights v : ℚ)) x) ∧
      ∃ a ∈ I, ∃ b ∈ I, a ∈ X.V ∧ b ∈ X.V ∧ a ≠ b ∧ X.D a b = false ∧ X.D b a = false := by
  obtain ⟨I, ⟨hIV, hind⟩, hcard⟩ :=
    indep_half_girth hq (by decide : 0 < 1) X.live (model_min_outdeg_one X) X.free
  have hI2 : 2 ≤ I.card := (by omega : 2 ≤ (q + 1) / 2).trans hcard
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < I.card)
  have hproper : I ≠ X.V := by
    intro heq
    obtain ⟨z, hz⟩ := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (model_min_outdeg_one X a (hIV ha)))
    obtain ⟨hzV, haz⟩ := mem_outN.mp hz
    exact Bool.noConfusion (haz.symm.trans (hind a ha z (heq ▸ hzV)))
  have hstrict_out : ∀ x ∈ X.V \ I, WeightedSD.mass X.V (fun v => (X.weights v : ℚ)) <
      WeightedSD.row q X.D X.V (fun v => (X.weights v : ℚ)) x :=
    fun x hx => X.strict x (mem_sdiff.mp hx).1
  exact ⟨I, hIV, hI2, hproper, hcard, hind, hstrict_out,
    a, ha, b, hb, hIV ha, hIV hb, hab, hind a ha b hb, hind b hb a ha⟩

/-! ### 5. Disjoint Stable-Blocks Cap under `α ≤ 3` (`q = 3`) -/

/-- On any `3`-free carrier with `¬HasIndepSet D V 4` and min out-degree `≥ r`, any two nonempty
disjoint sets `X, Y ⊆ V` with no arcs crossing between them satisfy `X.card + Y.card + r ≤ V.card`. -/
theorem carrier_q3_stable_blocks_cap {D : CH.Digraph} {V : Finset ℕ} {r : ℕ}
    (free : QFree D V 3) (degree : ∀ x ∈ V, r ≤ (outN D V x).card) :
    ¬HasIndepSet D V 4 → ∀ X Y : Finset ℕ, X ⊆ V → Y ⊆ V →
      X.Nonempty → Y.Nonempty → StableBetween D X Y → X.card + Y.card + r ≤ V.card := by
  classical
  intro hno4 X Y hXV hYV hXne hYne hstab
  have hTor : (∀ x ∈ X, ∀ y ∈ X, x ≠ y → D x y = true ∨ D y x = true) ∨
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → D x y = true ∨ D y x = true) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨x₁, hx₁, x₂, hx₂, hxne, hx12, hx21⟩, ⟨y₁, hy₁, y₂, hy₂, hyne, hy12, hy21⟩⟩ := hboth
    have hdisj := disjoint_left.mp hstab.1
    have hx₁y₁ : x₁ ≠ y₁ := fun e => hdisj hx₁ (e ▸ hy₁)
    have hx₁y₂ : x₁ ≠ y₂ := fun e => hdisj hx₁ (e ▸ hy₂)
    have hx₂y₁ : x₂ ≠ y₁ := fun e => hdisj hx₂ (e ▸ hy₁)
    have hx₂y₂ : x₂ ≠ y₂ := fun e => hdisj hx₂ (e ▸ hy₂)
    have hloop : ∀ u ∈ V, D u u = false := fun u hu => eq_false_of_ne_true (loopfree free (by decide) hu)
    apply hno4
    refine ⟨{x₁, x₂, y₁, y₂}, ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hXV hx₁
      · exact hXV hx₂
      · exact hYV hy₁
      · exact hYV hy₂
    · intro a ha b hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> rw [ha, hb]
      · exact hloop x₁ (hXV hx₁)
      · exact eq_false_of_ne_true hx12
      · exact (hstab.2 x₁ hx₁ y₁ hy₁).1
      · exact (hstab.2 x₁ hx₁ y₂ hy₂).1
      · exact eq_false_of_ne_true hx21
      · exact hloop x₂ (hXV hx₂)
      · exact (hstab.2 x₂ hx₂ y₁ hy₁).1
      · exact (hstab.2 x₂ hx₂ y₂ hy₂).1
      · exact (hstab.2 x₁ hx₁ y₁ hy₁).2
      · exact (hstab.2 x₂ hx₂ y₁ hy₁).2
      · exact hloop y₁ (hYV hy₁)
      · exact eq_false_of_ne_true hy12
      · exact (hstab.2 x₁ hx₁ y₂ hy₂).2
      · exact (hstab.2 x₂ hx₂ y₂ hy₂).2
      · exact eq_false_of_ne_true hy21
      · exact hloop y₂ (hYV hy₂)
    · rw [card_insert_of_notMem (by simp [hxne, hx₁y₁, hx₁y₂]),
          card_insert_of_notMem (by simp [hx₂y₁, hx₂y₂]),
          card_insert_of_notMem (by simp [hyne]), card_singleton]
  have hbound_of_sink : ∀ S T : Finset ℕ, S ⊆ V → T ⊆ V → StableBetween D S T →
      (∃ s ∈ S, ∀ x ∈ S, D s x ≠ true) → S.card + T.card + r ≤ V.card := by
    intro S T hSV hTV hst ⟨s, hsS, hs_sink⟩
    have hout : outN D V s ⊆ V \ (S ∪ T) := by
      intro z hz
      obtain ⟨hzV, hsz⟩ := mem_outN.mp hz
      refine mem_sdiff.mpr ⟨hzV, fun hu => ?_⟩
      rcases mem_union.mp hu with hzS | hzT
      · exact hs_sink z hzS hsz
      · exact Bool.noConfusion (hsz.symm.trans (hst.2 s hsS z hzT).1)
    have hsub : S ∪ T ⊆ V := union_subset hSV hTV
    have h1 := (degree s (hSV hsS)).trans (card_le_card hout)
    have h2 := card_sdiff_add_card_eq_card hsub
    rw [card_union_of_disjoint hst.1] at h2
    omega
  rcases hTor with hTX | hTY
  · obtain ⟨s, hsX, hs_sink, _⟩ := tournament_sink free hXV hXne hTX
    exact hbound_of_sink X Y hXV hYV hstab ⟨s, hsX, hs_sink⟩
  · obtain ⟨s, hsY, hs_sink, _⟩ := tournament_sink free hYV hYne hTY
    have hstab_sym : StableBetween D Y X :=
      ⟨hstab.1.symm, fun y hy x hx => ⟨(hstab.2 x hx y hy).2, (hstab.2 x hx y hy).1⟩⟩
    have h := hbound_of_sink Y X hYV hXV hstab_sym ⟨s, hsY, hs_sink⟩
    omega

/-! ### 6. All-`q` Girth Ceiling (`g ≤ ⌈√n⌉`) & Exact Girth `q + 1` at `r = q + 1, q + 2` -/

/-- **All-`q` Girth Ceiling (from `AboveDiagonalAll.above_diagonal_all`):**
every nonempty host with min out-degree `≥ r` satisfies `¬ QFree D V k` whenever `k ≤ r` and
`V.card ≤ k * k` (forcing girth `≤ ⌈√|V|⌉`). -/
theorem carrier_girth_ceiling {D : CH.Digraph} {V : Finset ℕ} {r : ℕ}
    (live : V.Nonempty) (degree : ∀ v ∈ V, r ≤ (outN D V v).card) :
    ∀ k ≤ r, V.card ≤ k * k → ¬ QFree D V k := by
  intro k hkr hsize free
  have rows : ∀ v ∈ V, k ≤ (outN D V v).card := fun v hv => hkr.trans (degree v hv)
  exact (not_lt_of_ge hsize) (LeanCH.Results.above_diagonal_all (q := k) (r := k) le_rfl D V live rows free)

/-- **Exact Girth `q + 1` at `r = q + 1` or `r = q + 2`:**
whenever `q < r ≤ q + 2` and `V.card ≤ q * r`, `V.card ≤ (q + 1) * (q + 1)` forces
`¬ QFree D V (q + 1)`, so any `QFree D V q` host has girth **strictly equal to `q + 1`**. -/
theorem carrier_exact_girth_q_plus_one {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (live : V.Nonempty) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (hq_lt : q < r) (hr_le : r ≤ q + 2) (cap : V.card ≤ q * r) :
    ¬ QFree D V (q + 1) := by
  have hsq : V.card ≤ (q + 1) * (q + 1) := by
    have h1 : q * r ≤ q * (q + 2) := Nat.mul_le_mul_left q hr_le
    have h2 : q * (q + 2) + 1 = (q + 1) * (q + 1) := by ring
    omega
  exact carrier_girth_ceiling live degree (q + 1) (by omega) hsq

/-! ### 7. Catalog-Ready `CHGraphFamilies` Forward Rules (`0 < r` & Exact `OutForkDefect` Shapes!) -/

/-- Carrier all-`q` shortest-cycle independence floor (`0 < r` matches `bad_degree_pos` / `source_positive`). -/
theorem carrier_indep_half_girth {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (hq : 3 ≤ q) (hr : 0 < r) (live : V.Nonempty)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (free : QFree D V q) :
    HasIndepSet D V ((q + 1) / 2) :=
  indep_half_girth hq hr live degree free

/-- Carrier Lichiardopol `q = 3` (`AtTriangle q`, exact `OutForkDefect` `= false` vocabulary). -/
theorem carrier_indep_three_at_q3 {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (hr : 0 < r) (live : V.Nonempty)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (cap : V.card ≤ q * r) :
    AtTriangle q (HasIndepSet D V 3) :=
  ⟨fun hq3 => by subst hq3; exact lichiardopol_q3 free live hr degree cap⟩

/-- Carrier Lichiardopol `q = 4` (`q = 4 → HasIndepSet D V 3`). -/
theorem carrier_indep_three_at_q4 {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (hr : 0 < r) (live : V.Nonempty)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (cap : V.card ≤ q * r) :
    q = 4 → HasIndepSet D V 3 := by
  intro hq4; subst hq4
  exact lichiardopol_q4 free live hr degree cap

/-- Root `Bad c` girth ceiling: `∀ k ≤ c.s, c.n ≤ k * k → ¬ QFree c.D (range c.n) k`. -/
theorem bad_girth_ceiling {c : Input} (bad : Bad c) :
    ∀ k ≤ c.s, c.n ≤ k * k → ¬ QFree c.D (range c.n) k := by
  have live : (range c.n).Nonempty := ⟨0, mem_range.mpr bad.order⟩
  have deg : ∀ v ∈ range c.n, c.s ≤ (outN c.D (range c.n) v).card :=
    fun _ hv => Compose.FloorSix.out_card bad.degree (mem_range.mp hv)
  intro k hks hsq
  exact carrier_girth_ceiling live deg k hks (by simpa only [card_range] using hsq)

/-- Root `Bad c` all-`q` independence floor: `HasIndepSet c.D (range c.n) ((cutoff c + 1) / 2)`. -/
theorem bad_indep_half_girth {c : Input} (bad : Bad c) :
    HasIndepSet c.D (range c.n) ((cutoff c + 1) / 2) := by
  have live : (range c.n).Nonempty := ⟨0, mem_range.mpr bad.order⟩
  have deg : ∀ v ∈ range c.n, c.s ≤ (outN c.D (range c.n) v).card :=
    fun _ hv => Compose.FloorSix.out_card bad.degree (mem_range.mp hv)
  exact carrier_indep_half_girth (remaining_from_run c bad).1 bad.degree_pos live deg
    (qfree_of_noShort bad.loopless bad.missing)

/-- Root `Bad c` Lichiardopol `q = 3` (`AtTriangle`). -/
theorem bad_indep_three_q3 {c : Input} (bad : Bad c) :
    AtTriangle (cutoff c) (HasIndepSet c.D (range c.n) 3) := by
  have live : (range c.n).Nonempty := ⟨0, mem_range.mpr bad.order⟩
  have deg : ∀ v ∈ range c.n, c.s ≤ (outN c.D (range c.n) v).card :=
    fun _ hv => Compose.FloorSix.out_card bad.degree (mem_range.mp hv)
  have cap : (range c.n).card ≤ cutoff c * c.s := by
    rw [card_range]; exact (input_bounds c bad).2.2
  exact carrier_indep_three_at_q3 (qfree_of_noShort bad.loopless bad.missing)
    bad.degree_pos live deg cap

/-- Root `Bad c` Lichiardopol `q = 4`. -/
theorem bad_indep_three_q4 {c : Input} (bad : Bad c) :
    cutoff c = 4 → HasIndepSet c.D (range c.n) 3 := by
  have live : (range c.n).Nonempty := ⟨0, mem_range.mpr bad.order⟩
  have deg : ∀ v ∈ range c.n, c.s ≤ (outN c.D (range c.n) v).card :=
    fun _ hv => Compose.FloorSix.out_card bad.degree (mem_range.mp hv)
  have cap : (range c.n).card ≤ cutoff c * c.s := by
    rw [card_range]; exact (input_bounds c bad).2.2
  exact carrier_indep_three_at_q4 (qfree_of_noShort bad.loopless bad.missing)
    bad.degree_pos live deg cap

/-- Unpacked Lichiardopol `q = 3` independent-3-set witness (`ch_family_split_result` feeds
`OutForkDefect.independent_set_asymmetry`, `independent_pair_asymmetry`, and
`independent_pair_symmDiff_floor` directly whenever `q = 3` enters context). -/
theorem carrier_indep_three_witness_of_q3 {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (hq3 : q = 3) (free : QFree D V q) (hr : 0 < r) (live : V.Nonempty)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (cap : V.card ≤ q * r) :
    ∃ I : Finset ℕ, I ⊆ V ∧ 3 ≤ I.card ∧ 2 ≤ I.card ∧ I ≠ V ∧
      (∀ x ∈ I, ∀ y ∈ I, D x y = false) ∧
      ∃ a ∈ I, ∃ b ∈ I, a ∈ V ∧ b ∈ V ∧ a ≠ b ∧ D a b = false ∧ D b a = false := by
  subst hq3
  obtain ⟨I, ⟨hIV, hind⟩, hcard⟩ := lichiardopol_q3 free live hr degree cap
  have hI2 : 2 ≤ I.card := (by decide : 2 ≤ 3).trans hcard
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < I.card)
  have hproper : I ≠ V := by
    intro heq
    obtain ⟨z, hz⟩ := card_pos.mp (lt_of_lt_of_le hr (degree a (hIV ha)))
    obtain ⟨hzV, haz⟩ := mem_outN.mp hz
    exact Bool.noConfusion (haz.symm.trans (hind a ha z (heq ▸ hzV)))
  exact ⟨I, hIV, hcard, hI2, hproper, hind, a, ha, b, hb, hIV ha, hIV hb, hab, hind a ha b hb, hind b hb a ha⟩

/-- Unpacked Lichiardopol `q = 4` independent-3-set witness (`ch_family_split_result`). -/
theorem carrier_indep_three_witness_of_q4 {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (hq4 : q = 4) (free : QFree D V q) (hr : 0 < r) (live : V.Nonempty)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) (cap : V.card ≤ q * r) :
    ∃ I : Finset ℕ, I ⊆ V ∧ 3 ≤ I.card ∧ 2 ≤ I.card ∧ I ≠ V ∧
      (∀ x ∈ I, ∀ y ∈ I, D x y = false) ∧
      ∃ a ∈ I, ∃ b ∈ I, a ∈ V ∧ b ∈ V ∧ a ≠ b ∧ D a b = false ∧ D b a = false := by
  subst hq4
  obtain ⟨I, ⟨hIV, hind⟩, hcard⟩ := lichiardopol_q4 free live hr degree cap
  have hI2 : 2 ≤ I.card := (by decide : 2 ≤ 3).trans hcard
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < I.card)
  have hproper : I ≠ V := by
    intro heq
    obtain ⟨z, hz⟩ := card_pos.mp (lt_of_lt_of_le hr (degree a (hIV ha)))
    obtain ⟨hzV, haz⟩ := mem_outN.mp hz
    exact Bool.noConfusion (haz.symm.trans (hind a ha z (heq ▸ hzV)))
  exact ⟨I, hIV, hcard, hI2, hproper, hind, a, ha, b, hb, hIV ha, hIV hb, hab, hind a ha b hb, hind b hb a ha⟩

/-- Root `Bad c` exact girth `cutoff c + 1` whenever `c.s ≤ cutoff c + 2`. -/
theorem bad_exact_girth_q_plus_one {c : Input} (bad : Bad c) (hr_le : c.s ≤ cutoff c + 2) :
    ¬ QFree c.D (range c.n) (cutoff c + 1) := by
  have live : (range c.n).Nonempty := ⟨0, mem_range.mpr bad.order⟩
  have deg : ∀ v ∈ range c.n, c.s ≤ (outN c.D (range c.n) v).card :=
    fun _ hv => Compose.FloorSix.out_card bad.degree (mem_range.mp hv)
  have cap : (range c.n).card ≤ cutoff c * c.s := by
    rw [card_range]; exact (input_bounds c bad).2.2
  have hq_lt : cutoff c < c.s := by
    by_contra hge
    push Not at hge
    exact (not_lt_of_ge cap) (LeanCH.Results.above_diagonal_all hge c.D (range c.n) live deg
      (qfree_of_noShort bad.loopless bad.missing))
  exact carrier_exact_girth_q_plus_one live deg hq_lt hr_le cap

-- Pass 5: retired ghost `model_min_outdeg_one`, subsumed `model_indep_witness` (+ split) & `carrier_q3_stable_blocks_cap`,
-- and 0-consumer `HasIndepSet` / `original`/`input`/`source` witness-split duplicates (superseded by Modules #32 & #33).
ch_catalog_forward carrier_girth_ceiling [live, degree]
ch_catalog_forward carrier_exact_girth_q_plus_one [live, degree, hq_lt, hr_le, cap]
ch_catalog_forward bad_girth_ceiling [bad]
ch_catalog_forward bad_exact_girth_q_plus_one [bad, hr_le]

ch_catalog_axioms tournament_sink
ch_catalog_axioms tournament_linear_chain
ch_catalog_axioms lichiardopol_q3
ch_catalog_axioms lichiardopol_q4

end LeanCH.BR.IndependenceAndGirthCatalog
