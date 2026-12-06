import checkpoints.shen_extension.HompeAllQIndependenceClosure
import checkpoints.shen_extension.UniversalNoModule
import checkpoints.shen_extension.CatalogRuleRegistration

/-!
# Unconditional Weighted Hompe (`∀ q ≥ 5`) & Weighted Lichiardopol (`q = 4`)
# Directly on EVERY `¬WeightedSD.SmallRow q D V` Carrier (`WeightedHompeAndLichiardopolClosure.lean`)

Zero-`sorry`, zero-`native_decide`, zero-`nlinarith`, `autoImplicit = false` Lean 4.35.0
formalization of Strike 12's weighted independence theorem natively on `CH.Digraph` + `Finset ℕ` +
`QFree D V q` + `¬WeightedSD.SmallRow q D V`:

## Headline Results
1. **Positive-Support Reduction (`positive_support_of_not_smallRow`):**
   Every `¬WeightedSD.SmallRow q D V` restricts directly to the positive support `U := V.filter (0 < w ·)`
   with `U ⊆ V`, `U.Nonempty`, `∀ x ∈ U, 0 < w x`, and `∀ x ∈ U, mass U w < w x + q * mass (outN D U x) w`
   — ZERO flatness, ZERO `SmallerSmallRow`, ZERO degree floor, and ZERO arc reversal!
2. **Weighted Lichiardopol (`q = 4`, `weighted_lichiardopol_q4`):**
   Every `QFree D V 4` with `¬WeightedSD.SmallRow 4 D V` contains an independent `3`-set (`HasIndepSet D V 3`).
3. **Weighted Hompe (ALL odd `q = 2α - 1` and ALL even `q = 2α`, `α ≥ 3`):**
   Every `QFree D V q` (`4 ≤ q`) with `¬WeightedSD.SmallRow q D V` satisfies
   **`HasIndepSet D V ((q + 1) / 2 + 1)`** (`weighted_hompe_all_q_ge_four`)!
4. **Pass 4 `CHGraphFamilies` Catalog Rules & Unpacked `OutForkDefect`/`ClusterNonModularity` Witnesses:**
   - `carrier_bad_hompe_indep` & `carrier_bad_hompe_indep_witness` (`ch_family_split_result`),
   - `model_hompe_indep_witness` (`ch_family_split_result` with `I ≠ X.V` + exterior strictness),
   - `carrier_bad_cycle_exterior_indep` (fires directly on `dualSource`, `selectedFamily`, `dualFamily`!).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.WeightedHompeAndLichiardopolClosure

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor Closure.ShortestCycleWeights
open IndependenceAndGirthCatalog HompeAndKernelShellBridge HompeAllQIndependenceClosure

private theorem eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim

private theorem qfree_of_le {D : CH.Digraph} {V : Finset ℕ} {q₁ q₂ : ℕ}
    (hle : q₁ ≤ q₂) (free : QFree D V q₂) : QFree D V q₁ :=
  fun v L hL1 hLq1 w => free v L hL1 (hLq1.trans hle) w

private theorem qfree_no_cycle3 {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V 3)
    {a b c : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : D a b = true) (hbc : D b c = true) (hca : D c a = true) : False :=
  free a 3 (by decide) le_rfl (Walk.step hb hab (Walk.step hc hbc (Walk.step ha hca (Walk.refl a))))

private theorem qfree_no_cycle4 {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V 4)
    {a b c d : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V)
    (hab : D a b = true) (hbc : D b c = true) (hcd : D c d = true) (hda : D d a = true) : False :=
  free a 4 (by decide) le_rfl
    (Walk.step hb hab (Walk.step hc hbc (Walk.step hd hcd (Walk.step ha hda (Walk.refl a)))))

private theorem indep_triple {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 1 ≤ q)
    (free : QFree D V q) {a b c : ℕ}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : D a b = false) (h2 : D b a = false)
    (h3 : D a c = false) (h4 : D c a = false)
    (h5 : D b c = false) (h6 : D c b = false) :
    HasIndepSet D V 3 := by
  classical
  refine ⟨{a, b, c}, ⟨insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)), ?_⟩, ?_⟩
  · intro x hx y hy
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact eq_false_of_ne_true (loopfree free hq ha)
    · rcases mem_insert.mp hy' with rfl | hy''
      · exact h1
      · rw [mem_singleton.mp hy'']; exact h3
    · rcases mem_insert.mp hx' with rfl | hx''
      · exact h2
      · rw [mem_singleton.mp hx'']; exact h4
    · rcases mem_insert.mp hx' with rfl | hx'' <;> rcases mem_insert.mp hy' with rfl | hy''
      · exact eq_false_of_ne_true (loopfree free hq hb)
      · rw [mem_singleton.mp hy'']; exact h5
      · rw [mem_singleton.mp hx'']; exact h6
      · rw [mem_singleton.mp hx'', mem_singleton.mp hy'']
        exact eq_false_of_ne_true (loopfree free hq hc)
  · rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]), card_singleton]

private theorem hasIndepSet_mono {D : CH.Digraph} {U V : Finset ℕ} {k : ℕ}
    (hUV : U ⊆ V) (h : HasIndepSet D U k) : HasIndepSet D V k := by
  obtain ⟨I, ⟨hIU, hind⟩, hk⟩ := h
  exact ⟨I, ⟨hIU.trans hUV, hind⟩, hk⟩

private theorem mass_mono_pos {S T : Finset ℕ} {w : ℕ → ℚ}
    (hST : S ⊆ T) (hw : ∀ x ∈ T, 0 < w x) : mass S w ≤ mass T w :=
  sum_le_sum_of_subset_of_nonneg hST fun x hx _ => (hw x hx).le

private theorem nonempty_of_mass_pos {S : Finset ℕ} {w : ℕ → ℚ}
    (hpos : 0 < mass S w) : S.Nonempty := by
  by_contra he
  rw [not_nonempty_iff_eq_empty] at he
  rw [he, mass, sum_empty] at hpos
  linarith

private theorem eq_of_subset_of_mass_le {S T : Finset ℕ} {w : ℕ → ℚ}
    (hST : S ⊆ T) (hw : ∀ x ∈ T, 0 < w x) (hle : mass T w ≤ mass S w) : S = T := by
  classical
  by_contra hne
  have hdiff : (T \ S).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
    exact hne (Subset.antisymm hST hemp)
  obtain ⟨x, hx⟩ := hdiff
  have hxT : x ∈ T := (mem_sdiff.mp hx).1
  have hsum : mass (T \ S) w + mass S w = mass T w := sum_sdiff hST
  have hx_le : w x ≤ mass (T \ S) w :=
    single_le_sum (fun y hy => (hw y (mem_sdiff.mp hy).1).le) hx
  have hwx : 0 < w x := hw x hxT
  linarith

private theorem mass_erase_lt {S : Finset ℕ} {w : ℕ → ℚ} {x : ℕ}
    (hx : x ∈ S) (hwx : 0 < w x) : mass (S.erase x) w < mass S w := by
  have h := add_sum_erase S w hx
  change w x + mass (S.erase x) w = mass S w at h
  linarith

/-! ### 1. Positive-Support Reduction from `¬WeightedSD.SmallRow q D V` -/

/-- Any `¬WeightedSD.SmallRow q D V` restricts directly to the strictly positive support
`U := V.filter (0 < w ·)` with `U ⊆ V`, `U.Nonempty`, `∀ x ∈ U, 0 < w x`, and
`∀ x ∈ U, mass U w < w x + q * mass (outN D U x) w`! -/
theorem positive_support_of_not_smallRow {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (bad : ¬WeightedSD.SmallRow q D V) :
    ∃ U ⊆ V, U.Nonempty ∧ ∃ w : ℕ → ℚ,
      (∀ x ∈ U, 0 < w x) ∧
      ∀ x ∈ U, mass U w < w x + (q : ℚ) * mass (outN D U x) w := by
  classical
  obtain ⟨w, hwnn, hVne, hstrict⟩ := strict_witness_of_not_smallRow bad
  let U := V.filter (fun x => 0 < w x)
  have hU_sub : U ⊆ V := filter_subset _ V
  have hzero_out : ∀ x ∈ V, x ∉ U → w x = 0 := by
    intro x hxV hxNot
    have hnn := hwnn x hxV
    have hle : ¬(0 < w x) := fun hpos => hxNot (mem_filter.mpr ⟨hxV, hpos⟩)
    linarith
  have hmass_eq : mass U w = mass V w :=
    sum_subset hU_sub fun x hxV hxNot => hzero_out x hxV hxNot
  have hU_ne : U.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    obtain ⟨v, hvV⟩ := hVne
    have hm0 : mass V w = 0 := by rw [← hmass_eq, hemp]; rfl
    have hrow0 : WeightedSD.row q D V w v = 0 := by
      unfold WeightedSD.row outW
      have hv0 : w v = 0 := hzero_out v hvV (by rw [hemp]; exact notMem_empty v)
      have hout0 : ∑ y ∈ V, (if D v y = true then w y else 0) = 0 :=
        sum_eq_zero fun y hyV => by
          rw [hzero_out y hyV (by rw [hemp]; exact notMem_empty y), ite_self]
      rw [hv0, hout0, mul_zero, add_zero]
    have hs := hstrict v hvV
    rw [hm0, hrow0] at hs
    linarith
  refine ⟨U, hU_sub, hU_ne, w, fun x hxU => (mem_filter.mp hxU).2, fun x hxU => ?_⟩
  have hs := hstrict x (hU_sub hxU)
  unfold WeightedSD.row at hs
  have hout_eq : outW D V w x = mass (outN D U x) w := by
    rw [← outW_eq_mass]
    unfold outW
    symm
    refine sum_subset hU_sub fun y hyV hyNot => ?_
    rw [hzero_out y hyV hyNot, ite_self]
  rw [← hmass_eq, hout_eq] at hs
  exact hs

/-! ### 2. Weighted Lichiardopol (`q = 4`) on `¬WeightedSD.SmallRow 4 D V` -/

section WeightedLichiardopolQ4

private lemma weighted_sink_of_stable_singleton {D : CH.Digraph} {V S : Finset ℕ} {u₀ : ℕ}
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
    exact hα (indep_triple (by decide) free hu₀ (hSV hx) (hSV hy) hxu.symm hyu.symm hxy
      hux.1 hux.2 huy.1 huy.2 (eq_false_of_ne_true hnone.1) (eq_false_of_ne_true hnone.2))
  exact ⟨hT, tournament_sink free hSV hSne hT⟩

private lemma weighted_base_layer_decomp {D : CH.Digraph} {V : Finset ℕ} {w : ℕ → ℚ} {d₀ : ℚ} {v : ℕ}
    (free : QFree D V 3) (hα : ¬HasIndepSet D V 3) (hw : ∀ x ∈ V, 0 < w x)
    (hd₀ : 0 < d₀) (hvV : v ∈ V)
    (hmin : ∀ x ∈ V, d₀ ≤ mass (outN D V x) w) (hvdeg : mass (outN D V v) w = d₀) :
    let A := outN D V v
    let B := inN D V v
    let C := V \ insert v (A ∪ B)
    C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → D x y = true ∨ D y x = true) ∧
      (∀ a ∈ A, outN D V a ⊆ A ∪ C) ∧
      w v + mass A w + mass B w + mass C w = mass V w ∧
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
  have hpart : w v + mass A w + mass B w + mass C w = mass V w := by
    have hsub : insert v (A ∪ B) ⊆ V := insert_subset hvV (union_subset hAV hBV)
    have h1 : mass C w + mass (insert v (A ∪ B)) w = mass V w := sum_sdiff hsub
    have h2 : mass (insert v (A ∪ B)) w = w v + (mass A w + mass B w) := by
      unfold mass
      rw [sum_insert hv_notAB, sum_union hdisj_AB]
    linarith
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
    obtain ⟨a, haA⟩ : A.Nonempty := nonempty_of_mass_pos (hvdeg.symm ▸ hd₀)
    have hsub : outN D V a ⊆ A.erase a := by
      intro x hx
      have hxAC := hno_AB a haA hx
      rw [hCe, union_empty] at hxAC
      refine mem_erase.mpr ⟨fun heq => ?_, hxAC⟩
      exact loopfree free (by omega) (hAV haA) (heq ▸ (mem_outN.mp hx).2)
    have hle := (hmin a (hAV haA)).trans (mass_mono_pos hsub fun x hx => hw x (hAV (mem_of_mem_erase hx)))
    have hlt := mass_erase_lt haA (hw a (hAV haA))
    linarith
  have hstab_vC : StableBetween D {v} C := by
    refine ⟨disjoint_left.mpr fun x hxv hxC =>
      (mem_sdiff.mp hxC).2 ((mem_singleton.mp hxv).symm ▸ mem_insert_self v _), ?_⟩
    intro x hxv y hyC
    rw [mem_singleton.mp hxv]
    have hnot := (mem_sdiff.mp hyC).2
    exact ⟨eq_false_of_ne_true fun hvy => hnot (mem_insert_of_mem (mem_union_left B (mem_outN.mpr ⟨hCV hyC, hvy⟩))),
      eq_false_of_ne_true fun hyv => hnot (mem_insert_of_mem (mem_union_right A (mem_inN.mpr ⟨hCV hyC, hyv⟩)))⟩
  obtain ⟨hTC, v₁, hv₁C, hv₁_sink, hv₁_in⟩ :=
    weighted_sink_of_stable_singleton free hα hvV hCV hC_ne hstab_vC
  have hv₁_out : outN D V v₁ ⊆ B := by
    intro x hx
    obtain ⟨hxV, hv₁x⟩ := mem_outN.mp hx
    by_cases hxC : x ∈ C
    · exact (hv₁_sink x hxC hv₁x).elim
    · have hxin : x ∈ insert v (A ∪ B) := by
        by_contra hnot
        exact hxC (mem_sdiff.mpr ⟨hxV, hnot⟩)
      rcases mem_insert.mp hxin with hxv | hxAB
      · rw [hxv] at hv₁x
        exact Bool.noConfusion (hv₁x.symm.trans (hstab_vC.2 v (mem_singleton_self v) v₁ hv₁C).2)
      · rcases mem_union.mp hxAB with hxA | hxB
        · have hsub := hno_AB x hxA
          have hexC : ∃ w₂ ∈ outN D V x, w₂ ∉ A := by
            by_contra hnone
            push Not at hnone
            have hsubA : outN D V x ⊆ A.erase x := fun z hz =>
              mem_erase.mpr ⟨fun heq => loopfree free (by omega) hxV (heq ▸ (mem_outN.mp hz).2),
                hnone z hz⟩
            have hle := (hmin x hxV).trans (mass_mono_pos hsubA fun z hz => hw z (hAV (mem_of_mem_erase hz)))
            have hlt := mass_erase_lt hxA (hw x hxV)
            linarith
          obtain ⟨w₂, hw₂_out, hw₂_nA⟩ := hexC
          have hw₂C : w₂ ∈ C := (mem_union.mp (hsub hw₂_out)).resolve_left hw₂_nA
          by_cases hw₂_eq : w₂ = v₁
          · subst hw₂_eq
            exact (digonfree free (by omega) (hCV hv₁C) hxV hv₁x (mem_outN.mp hw₂_out).2).elim
          · exact (qfree_no_cycle3 free (hCV hv₁C) hxV (hCV hw₂C) hv₁x
              (mem_outN.mp hw₂_out).2 (hv₁_in w₂ hw₂C hw₂_eq)).elim
        · exact hxB
  exact ⟨hC_ne, hTC, hno_AB, hpart, v₁, hv₁C, hv₁_sink, hv₁_in, hv₁_out⟩

/-- **Weighted Lichiardopol (`q = 4`) on Positive Strict Rows:**
every nonempty `4`-free digraph with `w > 0` and `∀ x ∈ V, mass V w < w x + 4 * mass (outN D V x) w`
contains an independent `3`-set! -/
theorem weighted_lichiardopol_q4_of_strict {D : CH.Digraph} {V : Finset ℕ} {w : ℕ → ℚ}
    (free : QFree D V 4) (live : V.Nonempty) (hw : ∀ x ∈ V, 0 < w x)
    (hrow : ∀ x ∈ V, mass V w < w x + 4 * mass (outN D V x) w) :
    HasIndepSet D V 3 := by
  classical
  have free3 : QFree D V 3 := qfree_of_le (by decide : 3 ≤ 4) free
  by_contra hα
  obtain ⟨v, hvV, hv_min⟩ := V.exists_min_image (fun x => mass (outN D V x) w) live
  set d₀ : ℚ := mass (outN D V v) w
  change ∀ x ∈ V, d₀ ≤ mass (outN D V x) w at hv_min
  have hwv_le : w v ≤ mass V w := single_le_sum (fun x hx => (hw x hx).le) hvV
  have hrow_v : mass V w < w v + 4 * d₀ := hrow v hvV
  have hd₀ : 0 < d₀ := by linarith
  let A := outN D V v
  let B := inN D V v
  let C := V \ insert v (A ∪ B)
  obtain ⟨_, hTC, hno_AB, hpart, v₁, hv₁C, _, _, hv₁_out⟩ :=
    weighted_base_layer_decomp free3 hα hw hd₀ hvV hv_min rfl
  change w v + mass A w + mass B w + mass C w = mass V w at hpart
  have hAV : A ⊆ V := outN_subset
  have hBV : B ⊆ V := fun _ h => (mem_inN.mp h).1
  have hCV : C ⊆ V := sdiff_subset
  have hdisj_AB : Disjoint A B := disjoint_left.mpr fun x hxA hxB =>
    digonfree free3 (by omega) hvV (hAV hxA) (mem_outN.mp hxA).2 (mem_inN.mp hxB).2
  have hB_ge : d₀ ≤ mass B w :=
    (hv_min v₁ (hCV hv₁C)).trans (mass_mono_pos hv₁_out fun x hx => hw x (hBV hx))
  have hA_eq : mass A w = d₀ := rfl
  have hC_lt : mass C w < 2 * d₀ := by linarith
  obtain ⟨b₀, hb₀⟩ : (outN D V v₁).Nonempty :=
    nonempty_of_mass_pos (lt_of_lt_of_le hd₀ (hv_min v₁ (hCV hv₁C)))
  have hstab_v₁A : StableBetween D {v₁} A := by
    refine ⟨disjoint_left.mpr fun x hxv hxA => ?_, fun x hxv a ha => ?_⟩
    · rw [mem_singleton.mp hxv] at hxA
      exact (mem_sdiff.mp hv₁C).2 (mem_insert_of_mem (mem_union_left B hxA))
    · rw [mem_singleton.mp hxv]
      refine ⟨eq_false_of_ne_true fun hv₁a => disjoint_left.mp hdisj_AB ha
        (hv₁_out (mem_outN.mpr ⟨hAV ha, hv₁a⟩)), eq_false_of_ne_true fun hav₁ => ?_⟩
      exact qfree_no_cycle4 free hvV (hAV ha) (hCV hv₁C) (hBV (hv₁_out hb₀))
        (mem_outN.mp ha).2 hav₁ (mem_outN.mp hb₀).2 (mem_inN.mp (hv₁_out hb₀)).2
  have hA_ne : A.Nonempty := nonempty_of_mass_pos (hA_eq.symm ▸ hd₀)
  obtain ⟨_, u_d, hu_dA, hu_d_sink, hu_d_in⟩ :=
    weighted_sink_of_stable_singleton free3 hα (hCV hv₁C) hAV hA_ne hstab_v₁A
  have hu_d_out : outN D V u_d ⊆ C := fun z hz =>
    (mem_union.mp (hno_AB u_d hu_dA hz)).resolve_left fun hzA => hu_d_sink z hzA (mem_outN.mp hz).2
  obtain ⟨l, _, _, hl_mem, hl_adj⟩ := tournament_linear_chain free3 hCV hTC
  -- Indexing Fin l.length → ℕ into C is injective and surjective onto C
  let g : Fin l.length → ℕ := fun i => l[i.val]
  have hg_mem : ∀ i : Fin l.length, g i ∈ C := fun i => (hl_mem (g i)).mp (List.getElem_mem i.isLt)
  have hg_inj : Function.Injective g := by
    intro i j heq
    by_contra hne
    rcases lt_trichotomy i.val j.val with hij | heqv | hji
    · have hadj : D (g i) (g j) = true := hl_adj i.val j.val i.isLt j.isLt hij
      rw [heq] at hadj
      exact loopfree free3 (by omega) (hCV (hg_mem j)) hadj
    · exact hne (Fin.ext heqv)
    · have hadj : D (g j) (g i) = true := hl_adj j.val i.val j.isLt i.isLt hji
      rw [heq] at hadj
      exact loopfree free3 (by omega) (hCV (hg_mem j)) hadj
  have hg_img : univ.image g = C := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact hg_mem i
    · intro hxC
      obtain ⟨k_nat, hk_lt, hk_eq⟩ := List.getElem_of_mem ((hl_mem x).mpr hxC)
      exact ⟨⟨k_nat, hk_lt⟩, hk_eq⟩
  let P : Fin l.length → ℚ := fun k => ∑ i ∈ univ.filter (fun i : Fin l.length => i.val ≤ k.val), w (g i)
  have hP_mono : ∀ {a b : Fin l.length}, a.val ≤ b.val → P a ≤ P b := by
    intro a b hab
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => (hw (g i) (hCV (hg_mem i))).le)
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans hab⟩
  have hsum_img : ∀ S : Finset (Fin l.length), mass (S.image g) w = ∑ i ∈ S, w (g i) := fun S =>
    sum_image (fun a _ b _ hab => hg_inj hab)
  have hC_mass : mass C w = ∑ i : Fin l.length, w (g i) := by
    rw [← hg_img, hsum_img]
  have hex_k : ∃ k : Fin l.length, d₀ ≤ P k ∧ D u_d (g k) = true := by
    by_contra hno
    push Not at hno
    let I : Finset (Fin l.length) := univ.filter fun i => P i < d₀
    have hsub : outN D V u_d ⊆ I.image g := by
      intro z hz
      obtain ⟨k_nat, hk_lt, hk_eq⟩ := List.getElem_of_mem ((hl_mem z).mpr (hu_d_out hz))
      have hk_lt_d₀ : P ⟨k_nat, hk_lt⟩ < d₀ :=
        lt_of_not_ge fun hge => hno ⟨k_nat, hk_lt⟩ hge (by simpa only [g, hk_eq] using (mem_outN.mp hz).2)
      exact mem_image.mpr ⟨⟨k_nat, hk_lt⟩, mem_filter.mpr ⟨mem_univ _, hk_lt_d₀⟩, hk_eq⟩
    have hI_ne : I.Nonempty := by
      have hout_ne : (outN D V u_d).Nonempty := nonempty_of_mass_pos (lt_of_lt_of_le hd₀ (hv_min u_d (hAV hu_dA)))
      obtain ⟨z, hz⟩ := hout_ne
      obtain ⟨i, hiI, _⟩ := mem_image.mp (hsub hz)
      exact ⟨i, hiI⟩
    obtain ⟨k_max, hk_mem, hk_max⟩ := I.exists_max_image (fun i : Fin l.length => i.val) hI_ne
    have hI_sub : I ⊆ univ.filter (fun i : Fin l.length => i.val ≤ k_max.val) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, hk_max i hi⟩
    have hI_le : ∑ i ∈ I, w (g i) ≤ P k_max :=
      sum_le_sum_of_subset_of_nonneg hI_sub fun i _ _ => (hw (g i) (hCV (hg_mem i))).le
    have hout_le : d₀ ≤ ∑ i ∈ I, w (g i) := by
      have h1 := (hv_min u_d (hAV hu_dA)).trans
        (mass_mono_pos hsub fun x hx => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx
          exact hw (g i) (hCV (hg_mem i)))
      rwa [hsum_img] at h1
    have hPk_lt : P k_max < d₀ := (mem_filter.mp hk_mem).2
    linarith
  obtain ⟨k, hk_ge, h_ud_wk⟩ := hex_k
  let w_k := g k
  have hwkC : w_k ∈ C := hg_mem k
  have hex_z : ∃ z ∈ outN D V w_k, z ∉ C := by
    by_contra hno
    push Not at hno
    let J : Finset (Fin l.length) := univ.filter fun j => k.val < j.val
    have hsub : outN D V w_k ⊆ J.image g := by
      intro z hz
      have hzC : z ∈ C := hno z hz
      obtain ⟨j_nat, hj_lt, hj_eq⟩ := List.getElem_of_mem ((hl_mem z).mpr hzC)
      have hz_adj : D (g k) (g ⟨j_nat, hj_lt⟩) = true := by
        simpa only [g, hj_eq] using (mem_outN.mp hz).2
      have hkj : k.val < j_nat := by
        rcases lt_trichotomy k.val j_nat with hlt | heq | hgt
        · exact hlt
        · have hz_eq : g ⟨j_nat, hj_lt⟩ = g k := congrArg g (Fin.ext heq.symm)
          rw [hz_eq] at hz_adj
          exact (loopfree free3 (by omega) (hCV hwkC) hz_adj).elim
        · exact (digonfree free3 (by omega) (hCV (hg_mem ⟨j_nat, hj_lt⟩))
            (hCV hwkC) (hl_adj j_nat k.val hj_lt k.isLt hgt) hz_adj).elim
      exact mem_image.mpr ⟨⟨j_nat, hj_lt⟩, mem_filter.mpr ⟨mem_univ _, hkj⟩, hj_eq⟩
    have hpart_PJ : P k + ∑ j ∈ J, w (g j) = mass C w := by
      rw [hC_mass]
      have hdisj : Disjoint (univ.filter (fun i : Fin l.length => i.val ≤ k.val)) J := by
        rw [disjoint_left]
        intro i hi1 hi2
        have h1 := (mem_filter.mp hi1).2
        have h2 := (mem_filter.mp hi2).2
        omega
      have hunion : univ.filter (fun i : Fin l.length => i.val ≤ k.val) ∪ J = univ := by
        ext i
        simp only [J, mem_union, mem_filter, mem_univ, true_and, iff_true]
        omega
      rw [← sum_union hdisj, hunion]
    have hle := (hv_min w_k (hCV hwkC)).trans
      (mass_mono_pos hsub fun x hx => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        exact hw (g i) (hCV (hg_mem i)))
    rw [hsum_img] at hle
    linarith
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

/-- **Unconditional Weighted Lichiardopol (`q = 4`) on EVERY `¬SmallRow 4 D V`!** -/
theorem weighted_lichiardopol_q4 {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V 4) (bad : ¬WeightedSD.SmallRow 4 D V) :
    HasIndepSet D V 3 := by
  obtain ⟨U, hUV, hUne, w, hw, hrow⟩ := positive_support_of_not_smallRow bad
  exact hasIndepSet_mono hUV (weighted_lichiardopol_q4_of_strict (free.mono_set hUV) hUne hw hrow)

end WeightedLichiardopolQ4

/-! ### 3. Weighted Hompe Layer Machinery & All-`q` (`q ≥ 5`) Theorem on `¬SmallRow q` -/

section WeightedHompeLayers

private noncomputable def winBall (D : CH.Digraph) (V : Finset ℕ) (v : ℕ) (i : ℕ) : Finset ℕ := by
  classical exact V.filter (fun u => ∃ k ≤ i, Walk D V u v k)

private theorem mem_winBall {D : CH.Digraph} {V : Finset ℕ} {v i u : ℕ} :
    u ∈ winBall D V v i ↔ u ∈ V ∧ ∃ k ≤ i, Walk D V u v k := by
  classical simp [winBall]

private noncomputable def winLayer (D : CH.Digraph) (V : Finset ℕ) (v : ℕ) (i : ℕ) : Finset ℕ :=
  match i with
  | 0 => {v}
  | j + 1 => winBall D V v (j + 1) \ winBall D V v j

private noncomputable def wremSet (D : CH.Digraph) (V : Finset ℕ) (v : ℕ) (i : ℕ) : Finset ℕ :=
  V \ (outN D V v ∪ winBall D V v i)

private noncomputable def wsinkSet (D : CH.Digraph) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun u => ∀ y ∈ S, D u y ≠ true)

private theorem winBall_sub (D : CH.Digraph) (V : Finset ℕ) (v i : ℕ) :
    winBall D V v i ⊆ V := fun _ hu => (mem_winBall.mp hu).1

private theorem winBall_mono {D : CH.Digraph} {V : Finset ℕ} {v i j : ℕ} (hij : i ≤ j) :
    winBall D V v i ⊆ winBall D V v j := by
  intro u hu
  obtain ⟨huV, k, hki, w⟩ := mem_winBall.mp hu
  exact mem_winBall.mpr ⟨huV, k, hki.trans hij, w⟩

private theorem winBall_zero {D : CH.Digraph} {V : Finset ℕ} {v : ℕ} (hv : v ∈ V) :
    winBall D V v 0 = {v} := by
  ext u
  rw [mem_winBall, mem_singleton]
  constructor
  · rintro ⟨_, k, hk0, w⟩
    have h0 : k = 0 := by omega
    rcases h0 with rfl
    cases w
    rfl
  · rintro h
    rw [h]
    exact ⟨hv, 0, le_rfl, Walk.refl v⟩

private theorem self_mem_winBall {D : CH.Digraph} {V : Finset ℕ} {v : ℕ} (hv : v ∈ V) (i : ℕ) :
    v ∈ winBall D V v i :=
  mem_winBall.mpr ⟨hv, 0, Nat.zero_le i, Walk.refl v⟩

private theorem inN_sub_winBall_one {D : CH.Digraph} {V : Finset ℕ} {v : ℕ} (hv : v ∈ V) :
    inN D V v ⊆ winBall D V v 1 := by
  intro u hu
  obtain ⟨huV, huv⟩ := mem_inN.mp hu
  exact mem_winBall.mpr ⟨huV, 1, le_rfl, Walk.step hv huv (Walk.refl v)⟩

private theorem step_mem_winBall {D : CH.Digraph} {V : Finset ℕ} {v i u w : ℕ}
    (huV : u ∈ V) (hw : w ∈ winBall D V v i) (huw : D u w = true) :
    u ∈ winBall D V v (i + 1) := by
  obtain ⟨hwV, k, hki, p⟩ := mem_winBall.mp hw
  exact mem_winBall.mpr ⟨huV, k + 1, by omega, Walk.step hwV huw p⟩

private theorem winLayer_eq_sdiff {D : CH.Digraph} {V : Finset ℕ} {v n : ℕ} (hn : 1 ≤ n) :
    winLayer D V v n = winBall D V v n \ winBall D V v (n - 1) := by
  cases n with
  | zero => omega
  | succ m => rfl

private theorem winLayer_sub_winBall {D : CH.Digraph} {V : Finset ℕ} {v : ℕ} (hv : v ∈ V) :
    ∀ i, winLayer D V v i ⊆ winBall D V v i
  | 0 => by rw [winLayer, winBall_zero hv]
  | _ + 1 => sdiff_subset

private theorem winLayer_disjoint_prev {D : CH.Digraph} {V : Finset ℕ} {v j : ℕ} :
    Disjoint (winLayer D V v (j + 1)) (winBall D V v j) :=
  disjoint_sdiff_self_left

private theorem mass_winBall_succ {D : CH.Digraph} {V : Finset ℕ} {v j : ℕ} {w : ℕ → ℚ} :
    mass (winBall D V v (j + 1)) w = mass (winBall D V v j) w + mass (winLayer D V v (j + 1)) w := by
  have h := sum_sdiff (winBall_mono (D := D) (V := V) (v := v) (Nat.le_succ j)) (f := w)
  change mass (winLayer D V v (j + 1)) w + mass (winBall D V v j) w = mass (winBall D V v (j + 1)) w at h
  linarith

private theorem wremSet_sub (D : CH.Digraph) (V : Finset ℕ) (v i : ℕ) :
    wremSet D V v i ⊆ V := sdiff_subset

private theorem wremSet_anti {D : CH.Digraph} {V : Finset ℕ} {v i j : ℕ} (hij : i ≤ j) :
    wremSet D V v j ⊆ wremSet D V v i := by
  intro u hu
  obtain ⟨huV, hnot⟩ := mem_sdiff.mp hu
  refine mem_sdiff.mpr ⟨huV, fun hin => hnot ?_⟩
  rcases mem_union.mp hin with h1 | h2
  · exact mem_union_left _ h1
  · exact mem_union_right _ (winBall_mono hij h2)

private theorem wremSet_nonadj_v {D : CH.Digraph} {V : Finset ℕ} {v i u : ℕ}
    (hv : v ∈ V) (hi : 1 ≤ i) (hu : u ∈ wremSet D V v i) :
    u ≠ v ∧ D v u = false ∧ D u v = false := by
  obtain ⟨huV, hnot⟩ := mem_sdiff.mp hu
  refine ⟨fun heq => hnot (mem_union_right _ (by rw [heq]; exact self_mem_winBall hv i)), ?_, ?_⟩
  · apply eq_false_of_ne_true
    intro hvu
    exact hnot (mem_union_left _ (mem_outN.mpr ⟨huV, hvu⟩))
  · apply eq_false_of_ne_true
    intro huv
    exact hnot (mem_union_right _ (winBall_mono hi (inN_sub_winBall_one hv (mem_inN.mpr ⟨huV, huv⟩))))

private theorem outN_v_disjoint_winBall {D : CH.Digraph} {V : Finset ℕ} {q v i : ℕ}
    (free : QFree D V q) (hiq : i + 1 ≤ q) :
    Disjoint (outN D V v) (winBall D V v i) := by
  rw [disjoint_left]
  intro u hu_out hu_in
  obtain ⟨huV, hvu⟩ := mem_outN.mp hu_out
  obtain ⟨_, k, hki, p⟩ := mem_winBall.mp hu_in
  exact free v (k + 1) (by omega) (by omega) (Walk.step huV hvu p)

private theorem woutN_v_hits_remSet {D : CH.Digraph} {V : Finset ℕ} {q v i : ℕ} {w : ℕ → ℚ} {d : ℚ}
    (hq : 1 ≤ q) (free : QFree D V q) (hiq : i + 2 ≤ q)
    (hw : ∀ x ∈ V, 0 < w x)
    (hvdeg : mass (outN D V v) w = d) (hmin : ∀ x ∈ V, d ≤ mass (outN D V x) w)
    {u : ℕ} (hu : u ∈ outN D V v) :
    ∃ y ∈ wremSet D V v i, D u y = true := by
  obtain ⟨huV, hvu⟩ := mem_outN.mp hu
  by_contra hnone
  push Not at hnone
  have hsub : outN D V u ⊆ (outN D V v).erase u := by
    intro y hy
    obtain ⟨hyV, huy⟩ := mem_outN.mp hy
    refine mem_erase.mpr ⟨fun heq => loopfree free hq huV (heq ▸ huy), ?_⟩
    by_contra hy_not_out
    have hy_in : y ∈ winBall D V v i := by
      by_contra hy_not_in
      have hy_rem : y ∈ wremSet D V v i :=
        mem_sdiff.mpr ⟨hyV, fun hu' => (mem_union.mp hu').elim hy_not_out hy_not_in⟩
      exact hnone y hy_rem huy
    obtain ⟨_, k, hki, p⟩ := mem_winBall.mp hy_in
    exact free v (k + 2) (by omega) (by omega) (Walk.step huV hvu (Walk.step hyV huy p))
  have hle := (hmin u huV).trans (mass_mono_pos hsub fun y hy => hw y (outN_subset (mem_of_mem_erase hy)))
  have hlt := mass_erase_lt hu (hw u huV)
  linarith

private theorem woutN_sink_sub {D : CH.Digraph} {V : Finset ℕ} {v i u : ℕ}
    (hi : 1 ≤ i) (hu : u ∈ wsinkSet D (wremSet D V v i)) :
    outN D V u ⊆ outN D V v ∪ winLayer D V v i := by
  obtain ⟨hu_rem, hu_sink⟩ := mem_filter.mp hu
  obtain ⟨huV, hu_not⟩ := mem_sdiff.mp hu_rem
  intro z hz
  obtain ⟨hzV, huz⟩ := mem_outN.mp hz
  by_cases hz_out : z ∈ outN D V v
  · exact mem_union_left _ hz_out
  · apply mem_union_right
    have hz_in : z ∈ winBall D V v i := by
      by_contra hz_not_in
      have hz_rem : z ∈ wremSet D V v i :=
        mem_sdiff.mpr ⟨hzV, fun hu' => (mem_union.mp hu').elim hz_out hz_not_in⟩
      exact hu_sink z hz_rem huz
    have hz_not_prev : z ∉ winBall D V v (i - 1) := by
      intro hprev
      have hu_in : u ∈ winBall D V v i := by
        simpa only [Nat.sub_add_cancel hi] using step_mem_winBall huV hprev huz
      exact hu_not (mem_union_right _ hu_in)
    rw [winLayer_eq_sdiff hi]
    exact mem_sdiff.mpr ⟨hz_in, hz_not_prev⟩

private theorem wno_indep_of_stable_add {D : CH.Digraph} {V S A : Finset ℕ} {m : ℕ}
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

/-- **Weighted Hompe Core Structure (`α ≥ 3`):**
exact positive-weight lift of `HompeAllQIndependenceClosure.hompe_core_structure`! -/
private theorem weighted_hompe_core_structure {D : CH.Digraph} {V : Finset ℕ} {α v : ℕ}
    {w : ℕ → ℚ} {d : ℚ}
    (hα : 3 ≤ α) (free : QFree D V (2 * α - 1)) (hno : ¬HasIndepSet D V (α + 1))
    (hw : ∀ x ∈ V, 0 < w x) (hd : 0 < d) (hv : v ∈ V)
    (hmin : ∀ x ∈ V, d ≤ mass (outN D V x) w) (hvdeg : mass (outN D V v) w = d) :
    let p := 2 * α - 3
    w v + ((2 * α - 2 : ℕ) : ℚ) * d ≤ mass (V \ wremSet D V v p) w ∧
    (∀ x ∈ outN D V v, ∀ L, 1 ≤ L → ¬Walk D (outN D V v) x x L) ∧
    (∀ x ∈ wremSet D V v p, ∀ y ∈ wremSet D V v p, x ≠ y → D x y = true ∨ D y x = true) := by
  classical
  intro p
  have hq1 : 1 ≤ 2 * α - 1 := by omega
  have hvv : D v v = false := eq_false_of_ne_true (loopfree free hq1 hv)
  have hno_rem : ∀ i, 1 ≤ i → ¬HasIndepSet D (wremSet D V v i) α := fun i hi =>
    wno_indep_of_stable_add (V := V) (S := wremSet D V v i) (A := {v}) (m := α)
      (wremSet_sub D V v i) (singleton_subset_iff.mpr hv)
      (disjoint_singleton_left.mpr fun hv' => (wremSet_nonadj_v hv hi hv').1 rfl)
      (fun a ha b hb => by rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact hvv)
      (fun a ha s hs => by rw [mem_singleton.mp ha]; exact (wremSet_nonadj_v hv hi hs).2)
      (by simpa only [card_singleton] using hno)
  have hacyc_rem : ∀ i, 1 ≤ i → ∀ x ∈ wremSet D V v i, ∀ L, 1 ≤ L →
      ¬Walk D (wremSet D V v i) x x L := fun i hi =>
    acyclic_of_qfree_no_indep (by omega : 2 ≤ α) free (wremSet_sub D V v i) (hno_rem i hi)
  let Z := (wremSet D V v 1).filter (fun u => outN D V u = outN D V v)
  have hZ_sub_rem : ∀ i, i + 1 ≤ 2 * α - 1 → Z ⊆ wremSet D V v i := by
    intro i hiq u hu
    obtain ⟨hu1, hu_eq⟩ := mem_filter.mp hu
    obtain ⟨huV, hu_not1⟩ := mem_sdiff.mp hu1
    refine mem_sdiff.mpr ⟨huV, fun hin => ?_⟩
    rcases mem_union.mp hin with hout | hbin
    · exact hu_not1 (mem_union_left _ hout)
    · obtain ⟨_, k, hki, path⟩ := mem_winBall.mp hbin
      cases path with
      | refl => exact hu_not1 (mem_union_right _ (self_mem_winBall hv 1))
      | @step _ y _ m hyV huy tail =>
        have hy_outv : y ∈ outN D V v := hu_eq ▸ mem_outN.mpr ⟨hyV, huy⟩
        exact free v (m + 1) (by omega) (by omega) (Walk.step hyV (mem_outN.mp hy_outv).2 tail)
  let Vp : ℕ → Finset ℕ := fun k => wsinkSet D (wremSet D V v (2 * k + 1)) \ Z
  have hVp_sub_sink : ∀ k, Vp k ⊆ wsinkSet D (wremSet D V v (2 * k + 1)) := fun _ => sdiff_subset
  have hVp_sub_rem : ∀ k, Vp k ⊆ wremSet D V v (2 * k + 1) :=
    fun k => (hVp_sub_sink k).trans (filter_subset _ _)
  have hVp_in_layer : ∀ k, Vp k ⊆ winLayer D V v (2 * k + 2) := by
    intro k u hu
    obtain ⟨hu_sink, hu_notZ⟩ := mem_sdiff.mp hu
    have hu_rem : u ∈ wremSet D V v (2 * k + 1) := (mem_filter.mp hu_sink).1
    have huV : u ∈ V := wremSet_sub D V v _ hu_rem
    have hout_sub := woutN_sink_sub (by omega : 1 ≤ 2 * k + 1) hu_sink
    have hhit : ∃ z ∈ winLayer D V v (2 * k + 1), D u z = true := by
      by_contra hnone
      push Not at hnone
      have hsub_v : outN D V u ⊆ outN D V v := by
        intro z hz
        rcases mem_union.mp (hout_sub hz) with h1 | h2
        · exact h1
        · exact (hnone z h2 (mem_outN.mp hz).2).elim
      have heq : outN D V u = outN D V v :=
        eq_of_subset_of_mass_le hsub_v (fun z hz => hw z (outN_subset hz)) (by rw [hvdeg]; exact hmin u huV)
      have hu1 : u ∈ wremSet D V v 1 := wremSet_anti (by omega : 1 ≤ 2 * k + 1) hu_rem
      exact hu_notZ (mem_filter.mpr ⟨hu1, heq⟩)
    obtain ⟨z, hzL, huz⟩ := hhit
    have hzB : z ∈ winBall D V v (2 * k + 1) := winLayer_sub_winBall hv _ hzL
    have huB : u ∈ winBall D V v (2 * k + 2) := step_mem_winBall huV hzB huz
    have hu_notB : u ∉ winBall D V v (2 * k + 1) :=
      fun h => (mem_sdiff.mp hu_rem).2 (mem_union_right _ h)
    exact mem_sdiff.mpr ⟨huB, hu_notB⟩
  have hVp_ne : ∀ k < α - 1, (Vp k).Nonempty := by
    intro k hk
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    obtain ⟨u, hu⟩ := nonempty_of_mass_pos (hvdeg.symm ▸ hd)
    obtain ⟨y, hyS, huy⟩ := woutN_v_hits_remSet hq1 free (by omega : (2 * k + 1) + 2 ≤ 2 * α - 1)
      hw hvdeg hmin hu
    obtain ⟨s, hsS, hs_sink, L, hLle, wy⟩ :=
      acyclic_short_path_to_sink (k := α - 1) (by omega)
        (hacyc_rem (2 * k + 1) (by omega))
        (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ α)] using hno_rem (2 * k + 1) (by omega)) hyS
    have hs_in_sink : s ∈ wsinkSet D (wremSet D V v (2 * k + 1)) := mem_filter.mpr ⟨hsS, hs_sink⟩
    have hsZ : s ∈ Z := by
      by_contra hnotZ
      have hmem : s ∈ Vp k := mem_sdiff.mpr ⟨hs_in_sink, hnotZ⟩
      rw [hne] at hmem
      exact notMem_empty s hmem
    have hsu : D s u = true := by
      have heq := (mem_filter.mp hsZ).2
      exact (mem_outN.mp (heq.symm ▸ hu)).2
    have huV : u ∈ V := (mem_outN.mp hu).1
    have hyV : y ∈ V := wremSet_sub D V v _ hyS
    have wc := Walk.step hyV huy ((wy.mono (wremSet_sub D V v _)).append (Walk.step huV hsu (Walk.refl u)))
    exact free u (L + 2) (by omega) (by omega) wc
  let U := (range (α - 1)).biUnion Vp
  have hVp_disj : ∀ k₁ < α - 1, ∀ k₂ < α - 1, k₁ ≠ k₂ → Disjoint (Vp k₁) (Vp k₂) := by
    intro k₁ _ k₂ _ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this k₂ ‹_› k₁ ‹_› hne.symm (by omega)).symm
    rw [disjoint_left]
    intro x hx1 hx2
    have hxB : x ∈ winBall D V v (2 * k₂ + 1) :=
      winBall_mono (by omega : 2 * k₁ + 2 ≤ 2 * k₂ + 1) (winLayer_sub_winBall hv _ (hVp_in_layer k₁ hx1))
    exact (mem_sdiff.mp (hVp_sub_rem k₂ hx2)).2 (mem_union_right _ hxB)
  have hdisj_ZU : Disjoint Z U := by
    rw [disjoint_left]
    intro x hxZ hxU
    obtain ⟨k, _, hxk⟩ := mem_biUnion.mp hxU
    exact (mem_sdiff.mp hxk).2 hxZ
  have hv_notZU : v ∉ Z ∪ U := by
    intro h
    rcases mem_union.mp h with hZ | hU
    · exact (wremSet_nonadj_v hv le_rfl (filter_subset _ _ hZ)).1 rfl
    · obtain ⟨k, _, hxk⟩ := mem_biUnion.mp hU
      exact (wremSet_nonadj_v hv (by omega : 1 ≤ 2 * k + 1) (hVp_sub_rem k hxk)).1 rfl
  let H := insert v (Z ∪ U)
  have hH_ind : IndepSet D V H := by
    refine ⟨?_, ?_⟩
    · refine insert_subset hv (union_subset ((filter_subset _ _).trans (wremSet_sub D V v 1)) ?_)
      intro x hx
      obtain ⟨k, _, hxk⟩ := mem_biUnion.mp hx
      exact wremSet_sub D V v _ (hVp_sub_rem k hxk)
    · intro x hx y hy
      have hrem1_of_ZU : ∀ z ∈ Z ∪ U, z ∈ wremSet D V v 1 := fun z hz => by
        rcases mem_union.mp hz with hZ | hU
        · exact (mem_filter.mp hZ).1
        · obtain ⟨k, _, hzk⟩ := mem_biUnion.mp hU
          exact wremSet_anti (by omega : 1 ≤ 2 * k + 1) (hVp_sub_rem k hzk)
      rcases mem_insert.mp hx with rfl | hxZU <;> rcases mem_insert.mp hy with rfl | hyZU
      · exact hvv
      · exact (wremSet_nonadj_v hv le_rfl (hrem1_of_ZU y hyZU)).2.1
      · exact (wremSet_nonadj_v hv le_rfl (hrem1_of_ZU x hxZU)).2.2
      · rcases mem_union.mp hxZU with hxZ | hxU <;> rcases mem_union.mp hyZU with hyZ | hyU
        · apply eq_false_of_ne_true; intro hxy
          have hy_outv : y ∈ outN D V v :=
            (mem_filter.mp hxZ).2 ▸ mem_outN.mpr ⟨wremSet_sub D V v 1 (hrem1_of_ZU y (mem_union_left _ hyZ)), hxy⟩
          exact (mem_sdiff.mp (hrem1_of_ZU y (mem_union_left _ hyZ))).2 (mem_union_left _ hy_outv)
        · apply eq_false_of_ne_true; intro hxy
          have hy_outv : y ∈ outN D V v :=
            (mem_filter.mp hxZ).2 ▸ mem_outN.mpr ⟨wremSet_sub D V v 1 (hrem1_of_ZU y (mem_union_right _ hyU)), hxy⟩
          exact (mem_sdiff.mp (hrem1_of_ZU y (mem_union_right _ hyU))).2 (mem_union_left _ hy_outv)
        · obtain ⟨k, hk, hxk⟩ := mem_biUnion.mp hxU
          have hklt : k < α - 1 := mem_range.mp hk
          have hy_rem : y ∈ wremSet D V v (2 * k + 1) := hZ_sub_rem (2 * k + 1) (by omega) hyZ
          exact eq_false_of_ne_true ((mem_filter.mp (hVp_sub_sink k hxk)).2 y hy_rem)
        · obtain ⟨k₁, _, hxk₁⟩ := mem_biUnion.mp hxU
          obtain ⟨k₂, _, hyk₂⟩ := mem_biUnion.mp hyU
          rcases le_or_gt k₁ k₂ with hle | hgt
          · have hy_rem : y ∈ wremSet D V v (2 * k₁ + 1) :=
              wremSet_anti (by omega : 2 * k₁ + 1 ≤ 2 * k₂ + 1) (hVp_sub_rem k₂ hyk₂)
            exact eq_false_of_ne_true ((mem_filter.mp (hVp_sub_sink k₁ hxk₁)).2 y hy_rem)
          · apply eq_false_of_ne_true; intro hxy
            have hyB : y ∈ winBall D V v (2 * k₂ + 2) := winLayer_sub_winBall hv _ (hVp_in_layer k₂ hyk₂)
            have hyB' : y ∈ winBall D V v (2 * k₁) := winBall_mono (by omega : 2 * k₂ + 2 ≤ 2 * k₁) hyB
            have hxB : x ∈ winBall D V v (2 * k₁ + 1) :=
              step_mem_winBall (wremSet_sub D V v _ (hVp_sub_rem k₁ hxk₁)) hyB' hxy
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
  have hsink_eq_Vp : ∀ k, wsinkSet D (wremSet D V v (2 * k + 1)) = Vp k := fun k => by
    dsimp only [Vp]; rw [hZ_empty, sdiff_empty]
  have huniq_sink : ∀ k < α - 1, ∃ u ∈ wremSet D V v (2 * k + 1),
      wsinkSet D (wremSet D V v (2 * k + 1)) = {u} ∧
      u ∈ winLayer D V v (2 * k + 2) ∧ outN D V u ⊆ winLayer D V v (2 * k + 1) := by
    intro k hk
    have hcard1 : (wsinkSet D (wremSet D V v (2 * k + 1))).card = 1 := by
      rw [hsink_eq_Vp k]; exact hVp_one k hk
    obtain ⟨u, hu_eq⟩ := card_eq_one.mp hcard1
    have hu_sink : u ∈ wsinkSet D (wremSet D V v (2 * k + 1)) := hu_eq ▸ mem_singleton_self u
    have hu_rem : u ∈ wremSet D V v (2 * k + 1) := (mem_filter.mp hu_sink).1
    have hu_layer : u ∈ winLayer D V v (2 * k + 2) := hVp_in_layer k (hsink_eq_Vp k ▸ hu_sink)
    have hout_sub : outN D V u ⊆ winLayer D V v (2 * k + 1) := by
      intro z hz
      rcases mem_union.mp (woutN_sink_sub (by omega : 1 ≤ 2 * k + 1) hu_sink hz) with hz_outv | hzL
      · exfalso
        obtain ⟨y, hyS, hzy⟩ := woutN_v_hits_remSet hq1 free (by omega : (2 * k + 1) + 2 ≤ 2 * α - 1)
          hw hvdeg hmin hz_outv
        obtain ⟨s, hsS, hs_sink, L, hLle, wy⟩ :=
          acyclic_short_path_to_sink (k := α - 1) (by omega)
            (hacyc_rem (2 * k + 1) (by omega))
            (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ α)] using hno_rem (2 * k + 1) (by omega)) hyS
        have hs_eq : s = u := mem_singleton.mp (hu_eq ▸ mem_filter.mpr ⟨hsS, hs_sink⟩)
        rcases hs_eq with rfl
        have hzV : z ∈ V := (mem_outN.mp hz_outv).1
        have hyV : y ∈ V := wremSet_sub D V v _ hyS
        have wc := Walk.step hzV (mem_outN.mp hz).2 (Walk.step hyV hzy (wy.mono (wremSet_sub D V v _)))
        exact free s (L + 2) (by omega) (by omega) wc
      · exact hzL
    exact ⟨u, hu_rem, hu_eq, hu_layer, hout_sub⟩
  let vs : ℕ → ℕ := fun k => if hk : k < α - 1 then (huniq_sink k hk).choose else v
  have hvs_spec : ∀ k (hk : k < α - 1), vs k ∈ wremSet D V v (2 * k + 1) ∧
      wsinkSet D (wremSet D V v (2 * k + 1)) = {vs k} ∧
      vs k ∈ winLayer D V v (2 * k + 2) ∧ outN D V (vs k) ⊆ winLayer D V v (2 * k + 1) := by
    intro k hk
    have heq : vs k = (huniq_sink k hk).choose := by dsimp only [vs]; split_ifs; rfl
    rw [heq]
    exact (huniq_sink k hk).choose_spec
  have hvs_mem_H : ∀ k (hk : k < α - 1), vs k ∈ H := fun k hk => by
    have hv_in : vs k ∈ Vp k := by
      rw [← hsink_eq_Vp k, (hvs_spec k hk).2.1]; exact mem_singleton_self _
    exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨k, mem_range.mpr hk, hv_in⟩))
  -- 1. Weighted layer-pair lower bound: 2 * d ≤ mass (winLayer 2k) + mass (winLayer (2k + 1))
  have hpair_ge : ∀ k, 1 ≤ k → k < α - 1 →
      2 * d ≤ mass (winLayer D V v (2 * k)) w + mass (winLayer D V v (2 * k + 1)) w := by
    intro k hk1 hklt
    let i := 2 * k + 1
    let Si := wremSet D V v i
    have h0_spec := hvs_spec 0 (by omega)
    have hv_ne_v0 : v ≠ vs 0 := (wremSet_nonadj_v hv le_rfl h0_spec.1).1.symm
    have hpair_sub_H : ∀ x ∈ ({v, vs 0} : Finset ℕ), x ∈ H := by
      intro x hx
      rcases mem_insert.mp hx with rfl | h0
      · exact mem_insert_self _ _
      · rw [mem_singleton.mp h0]; exact hvs_mem_H 0 (by omega)
    have hpair_ind : ∀ a ∈ ({v, vs 0} : Finset ℕ), ∀ b ∈ ({v, vs 0} : Finset ℕ), D a b = false :=
      fun a ha b hb => hH_ind.2 a (hpair_sub_H a ha) b (hpair_sub_H b hb)
    have hpair_disj : Disjoint ({v, vs 0} : Finset ℕ) Si := by
      rw [disjoint_left]
      intro a ha haS
      rcases mem_insert.mp ha with rfl | h0
      · exact (wremSet_nonadj_v hv (by omega : 1 ≤ i) haS).1 rfl
      · rw [mem_singleton.mp h0] at haS
        have hv0B : vs 0 ∈ winBall D V v i :=
          winBall_mono (by omega : 2 ≤ i) (winLayer_sub_winBall hv 2 h0_spec.2.2.1)
        exact (mem_sdiff.mp haS).2 (mem_union_right _ hv0B)
    have hpair_nonadj : ∀ a ∈ ({v, vs 0} : Finset ℕ), ∀ z ∈ Si, D a z = false ∧ D z a = false := by
      intro a ha z hzS
      rcases mem_insert.mp ha with rfl | h0
      · exact (wremSet_nonadj_v hv (by omega : 1 ≤ i) hzS).2
      · rw [mem_singleton.mp h0]
        constructor
        · have hz1 : z ∈ wremSet D V v 1 := wremSet_anti (by omega : 1 ≤ i) hzS
          have hv0_sink : ∀ y ∈ wremSet D V v 1, D (vs 0) y ≠ true :=
            (mem_filter.mp (h0_spec.2.1 ▸ mem_singleton_self (vs 0))).2
          exact eq_false_of_ne_true (hv0_sink z hz1)
        · apply eq_false_of_ne_true; intro hzv0
          have hv0B : vs 0 ∈ winBall D V v (i - 1) :=
            winBall_mono (by omega : 2 ≤ i - 1) (winLayer_sub_winBall hv 2 h0_spec.2.2.1)
          have hzB : z ∈ winBall D V v i := by
            simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using
              step_mem_winBall (wremSet_sub D V v i hzS) hv0B hzv0
          exact (mem_sdiff.mp hzS).2 (mem_union_right _ hzB)
    have hno_Si_small : ¬HasIndepSet D Si (α - 1) := by
      have hcard2 : ({v, vs 0} : Finset ℕ).card = 2 := by
        rw [card_insert_of_notMem (by simp [hv_ne_v0]), card_singleton]
      exact wno_indep_of_stable_add (wremSet_sub D V v i)
        (insert_subset hv (singleton_subset_iff.mpr (wremSet_sub D V v 1 h0_spec.1)))
        hpair_disj hpair_ind hpair_nonadj (by rw [hcard2]; simpa only [show α - 1 + 2 = α + 1 by omega] using hno)
    have hk_spec := hvs_spec k hklt
    let A := outN D V (vs k)
    have hA_sub_Li : A ⊆ winLayer D V v i := hk_spec.2.2.2
    have hA_sub_S1 : A ⊆ wremSet D V v 1 := by
      intro y hy
      have hyL := hA_sub_Li hy
      have hyB := winLayer_sub_winBall hv i hyL
      have hyV := winBall_sub D V v i hyB
      refine mem_sdiff.mpr ⟨hyV, fun hin => ?_⟩
      rcases mem_union.mp hin with hout | hB1
      · exact disjoint_left.mp (outN_v_disjoint_winBall free (by omega : i + 1 ≤ 2 * α - 1)) hout hyB
      · exact (mem_sdiff.mp hyL).2 (winBall_mono (by omega : 1 ≤ 2 * k) hB1)
    have hA_acyc : ∀ x ∈ A, ∀ L, 1 ≤ L → ¬Walk D A x x L :=
      fun x hx L hL path => hacyc_rem 1 le_rfl x (hA_sub_S1 hx) L hL (path.mono hA_sub_S1)
    have hA_ne : A.Nonempty :=
      nonempty_of_mass_pos (lt_of_lt_of_le hd (hmin (vs k) (wremSet_sub D V v i hk_spec.1)))
    obtain ⟨x, hxA, hx_sinkA⟩ := acyclic_has_sink hA_ne hA_acyc
    have hxV : x ∈ V := (mem_outN.mp hxA).1
    have hvkx : D (vs k) x = true := (mem_outN.mp hxA).2
    have hxL : x ∈ winLayer D V v i := hA_sub_Li hxA
    have hout_x_sub : outN D V x ⊆ (winLayer D V v (2 * k) ∪ winLayer D V v i) \ A := by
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
        have wc := Walk.step hxV hvkx (Walk.step hzV hxz (wz.mono (wremSet_sub D V v i)))
        exact free (vs k) (L + 2) (by omega) (by omega) wc
      have hz_not_outv : z ∉ outN D V v := by
        intro hz_outv
        obtain ⟨y, hyS, hzy⟩ := woutN_v_hits_remSet hq1 free (by omega : i + 2 ≤ 2 * α - 1)
          hw hvdeg hmin hz_outv
        obtain ⟨s, hsS, hs_sink, L, hLle, wy⟩ :=
          acyclic_short_path_to_sink (k := α - 2) (by omega)
            (hacyc_rem i (by omega))
            (by simpa only [show α - 2 + 1 = α - 1 by omega] using hno_Si_small) hyS
        have hs_eq : s = vs k := mem_singleton.mp (hk_spec.2.1 ▸ mem_filter.mpr ⟨hsS, hs_sink⟩)
        rcases hs_eq with rfl
        have hyV : y ∈ V := wremSet_sub D V v i hyS
        have wc := Walk.step hxV hvkx (Walk.step hzV hxz (Walk.step hyV hzy (wy.mono (wremSet_sub D V v i))))
        exact free (vs k) (L + 3) (by omega) (by omega) wc
      have hz_inB : z ∈ winBall D V v i := by
        by_contra hnotB
        exact hz_not_Si (mem_sdiff.mpr ⟨hzV, fun hu => (mem_union.mp hu).elim hz_not_outv hnotB⟩)
      have hz_not_prev2 : z ∉ winBall D V v (2 * k - 1) := by
        intro hprev
        have hxB : x ∈ winBall D V v (2 * k) := by
          simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)] using step_mem_winBall hxV hprev hxz
        exact (mem_sdiff.mp hxL).2 hxB
      by_cases hzB2k : z ∈ winBall D V v (2 * k)
      · apply mem_union_left
        rw [winLayer_eq_sdiff (by omega : 1 ≤ 2 * k)]
        exact mem_sdiff.mpr ⟨hzB2k, hz_not_prev2⟩
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hz_inB, hzB2k⟩)
    have hdisj_A : Disjoint (outN D V x) A := disjoint_of_subset_left hout_x_sub disjoint_sdiff_self_left
    have hunion_sub : outN D V x ∪ A ⊆ winLayer D V v (2 * k) ∪ winLayer D V v i :=
      union_subset (hout_x_sub.trans sdiff_subset) (hA_sub_Li.trans subset_union_right)
    have hdisj_L : Disjoint (winLayer D V v (2 * k)) (winLayer D V v i) :=
      disjoint_of_subset_left (winLayer_sub_winBall hv (2 * k)) (winLayer_disjoint_prev (j := 2 * k)).symm
    have hsub_V : winLayer D V v (2 * k) ∪ winLayer D V v i ⊆ V :=
      union_subset ((winLayer_sub_winBall hv _).trans (winBall_sub D V v _))
        ((winLayer_sub_winBall hv _).trans (winBall_sub D V v _))
    have hmass := mass_mono_pos hunion_sub fun z hz => hw z (hsub_V hz)
    have hmu1 : mass (outN D V x ∪ A) w = mass (outN D V x) w + mass A w := sum_union hdisj_A
    have hmu2 : mass (winLayer D V v (2 * k) ∪ winLayer D V v i) w =
        mass (winLayer D V v (2 * k)) w + mass (winLayer D V v i) w := sum_union hdisj_L
    rw [hmu1, hmu2] at hmass
    have hxdeg : d ≤ mass (outN D V x) w := hmin x hxV
    have hvkdeg : d ≤ mass A w := hmin (vs k) (wremSet_sub D V v i hk_spec.1)
    linarith
  -- Telescoping lower bound on mass (winBall p) w
  have hB1_ge : w v + d ≤ mass (winBall D V v 1) w := by
    have h0 := hvs_spec 0 (by omega)
    have hL1 : d ≤ mass (winLayer D V v 1) w :=
      (hmin (vs 0) (wremSet_sub D V v 1 h0.1)).trans
        (mass_mono_pos h0.2.2.2 fun z hz => hw z (winBall_sub D V v 1 (winLayer_sub_winBall hv 1 hz)))
    have hstep := mass_winBall_succ (D := D) (V := V) (v := v) (j := 0) (w := w)
    rw [winBall_zero hv] at hstep
    have hsing : mass {v} w = w v := sum_singleton w v
    change mass (winBall D V v 1) w = mass {v} w + mass (winLayer D V v 1) w at hstep
    linarith
  have hB_odd : ∀ m ≤ α - 2, w v + ((2 * m + 1 : ℕ) : ℚ) * d ≤ mass (winBall D V v (2 * m + 1)) w := by
    intro m
    induction m with
    | zero => intro _; simpa using hB1_ge
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have h1 := mass_winBall_succ (D := D) (V := V) (v := v) (j := 2 * m + 1) (w := w)
      have h2 := mass_winBall_succ (D := D) (V := V) (v := v) (j := 2 * m + 2) (w := w)
      have hp := hpair_ge (m + 1) (by omega) (by omega)
      have heq1 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq1] at hp
      have hidx : 2 * (m + 1) + 1 = 2 * m + 2 + 1 := by omega
      rw [hidx]
      have hcast : ((2 * m + 2 + 1 : ℕ) : ℚ) = ((2 * m + 1 : ℕ) : ℚ) + 2 := by push_cast; ring
      rw [hcast]
      linarith
  have hBp_ge : w v + ((2 * α - 3 : ℕ) : ℚ) * d ≤ mass (winBall D V v p) w := by
    have h := hB_odd (α - 2) le_rfl
    have heq : 2 * (α - 2) + 1 = p := by omega
    rw [heq] at h
    exact h
  have hcomp_eq : V \ wremSet D V v p = outN D V v ∪ winBall D V v p := by
    ext x
    simp only [wremSet, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hxV, hnot⟩
      by_contra h
      exact hnot ⟨hxV, h⟩
    · rintro (h1 | h2)
      · exact ⟨(mem_outN.mp h1).1, fun h => h.2 (Or.inl h1)⟩
      · exact ⟨winBall_sub D V v p h2, fun h => h.2 (Or.inr h2)⟩
  have hcomp_ge : w v + ((2 * α - 2 : ℕ) : ℚ) * d ≤ mass (V \ wremSet D V v p) w := by
    have hmu : mass (V \ wremSet D V v p) w = mass (outN D V v) w + mass (winBall D V v p) w := by
      rw [hcomp_eq]
      exact sum_union (outN_v_disjoint_winBall free (by omega : p + 1 ≤ 2 * α - 1))
    have hcast : ((2 * α - 2 : ℕ) : ℚ) = 1 + ((2 * α - 3 : ℕ) : ℚ) := by
      have hsub : 2 * α - 2 = 1 + (2 * α - 3) := by omega
      rw [hsub]; push_cast; ring
    rw [hcast]
    linarith
  -- 2. outN D V v is acyclic
  have houtv_acyc : ∀ x ∈ outN D V v, ∀ L, 1 ≤ L → ¬Walk D (outN D V v) x x L := by
    have h0 := hvs_spec 0 (by omega)
    have hv0V : vs 0 ∈ V := wremSet_sub D V v 1 h0.1
    have hdisj_v0 : Disjoint ({vs 0} : Finset ℕ) (outN D V v) :=
      disjoint_singleton_left.mpr fun h => (mem_sdiff.mp h0.1).2 (mem_union_left _ h)
    have hnonadj_v0 : ∀ a ∈ ({vs 0} : Finset ℕ), ∀ z ∈ outN D V v, D a z = false ∧ D z a = false := by
      intro a ha z hz
      rw [mem_singleton.mp ha]
      constructor
      · apply eq_false_of_ne_true; intro hv0z
        have hzL := h0.2.2.2 (mem_outN.mpr ⟨(mem_outN.mp hz).1, hv0z⟩)
        exact disjoint_left.mp (outN_v_disjoint_winBall free (by omega : 1 + 1 ≤ 2 * α - 1)) hz (winLayer_sub_winBall hv 1 hzL)
      · apply eq_false_of_ne_true; intro hzv0
        obtain ⟨z', hz'⟩ := nonempty_of_mass_pos (lt_of_lt_of_le hd (hmin (vs 0) hv0V))
        have hzB1 : z' ∈ winBall D V v 1 := winLayer_sub_winBall hv 1 (h0.2.2.2 hz')
        obtain ⟨hz'V, k, hk1, pzv⟩ := mem_winBall.mp hzB1
        have hzV : z ∈ V := (mem_outN.mp hz).1
        have wc := Walk.step hzV (mem_outN.mp hz).2 (Walk.step hv0V hzv0 (Walk.step hz'V (mem_outN.mp hz').2 pzv))
        exact free v (k + 3) (by omega) (by omega) wc
    have hno_outv : ¬HasIndepSet D (outN D V v) α :=
      wno_indep_of_stable_add outN_subset (singleton_subset_iff.mpr hv0V) hdisj_v0
        (fun a ha b hb => by
          rw [mem_singleton.mp ha, mem_singleton.mp hb]
          exact eq_false_of_ne_true (loopfree free hq1 hv0V))
        hnonadj_v0 (by simpa only [card_singleton] using hno)
    exact acyclic_of_qfree_no_indep (by omega : 2 ≤ α) free outN_subset hno_outv
  -- 3. wremSet D V v p is a tournament
  have hSp_tourn : ∀ x ∈ wremSet D V v p, ∀ y ∈ wremSet D V v p, x ≠ y →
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
        exact (wremSet_nonadj_v hv (by omega : 1 ≤ 2 * k + 1) (hvs_spec k (by have := mem_range.mp hk; omega)).1).1 heq
      rw [card_insert_of_notMem hv_not_img, card_image_of_injOn hinj, card_range]
      omega
    have hA_disj : Disjoint A (wremSet D V v p) := by
      rw [disjoint_left]
      intro a ha haS
      rcases mem_insert.mp ha with rfl | hmem
      · exact (wremSet_nonadj_v hv (by omega : 1 ≤ p) haS).1 rfl
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hmem
        have hklt : k < α - 2 := mem_range.mp hk
        have hvkB : vs k ∈ winBall D V v p :=
          winBall_mono (by omega : 2 * k + 2 ≤ p) (winLayer_sub_winBall hv _ (hvs_spec k (by omega)).2.2.1)
        exact (mem_sdiff.mp haS).2 (mem_union_right _ hvkB)
    have hA_nonadj : ∀ a ∈ A, ∀ z ∈ wremSet D V v p, D a z = false ∧ D z a = false := by
      intro a ha z hzS
      rcases mem_insert.mp ha with rfl | hmem
      · exact (wremSet_nonadj_v hv (by omega : 1 ≤ p) hzS).2
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hmem
        have hklt : k < α - 2 := mem_range.mp hk
        have hspec := hvs_spec k (by omega)
        constructor
        · have hz_rem : z ∈ wremSet D V v (2 * k + 1) := wremSet_anti (by omega : 2 * k + 1 ≤ p) hzS
          have hsink : ∀ y ∈ wremSet D V v (2 * k + 1), D (vs k) y ≠ true :=
            (mem_filter.mp (hspec.2.1 ▸ mem_singleton_self (vs k))).2
          exact eq_false_of_ne_true (hsink z hz_rem)
        · apply eq_false_of_ne_true; intro hzvk
          have hvkB : vs k ∈ winBall D V v (p - 1) :=
            winBall_mono (by omega : 2 * k + 2 ≤ p - 1) (winLayer_sub_winBall hv _ hspec.2.2.1)
          have hzB : z ∈ winBall D V v p := by
            simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using
              step_mem_winBall (wremSet_sub D V v p hzS) hvkB hzvk
          exact (mem_sdiff.mp hzS).2 (mem_union_right _ hzB)
    have hno_Sp2 : ¬HasIndepSet D (wremSet D V v p) 2 :=
      wno_indep_of_stable_add (wremSet_sub D V v p) (hA_sub_H.trans hH_ind.1) hA_disj
        (fun a ha b hb => hH_ind.2 a (hA_sub_H ha) b (hA_sub_H hb)) hA_nonadj
        (by rw [hA_card]; simpa only [show 2 + (α - 1) = α + 1 by omega] using hno)
    intro x hx y hy hxy
    by_contra hboth
    push Not at hboth
    have hxx : D x x = false := eq_false_of_ne_true (loopfree free hq1 (wremSet_sub D V v p hx))
    have hyy : D y y = false := eq_false_of_ne_true (loopfree free hq1 (wremSet_sub D V v p hy))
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

/-- **Weighted Hompe (Odd `q = 2 * α - 1`, `α ≥ 3`) on Positive Strict Rows!** -/
theorem weighted_hompe_odd_q_of_strict {D : CH.Digraph} {V : Finset ℕ} {α : ℕ} {w : ℕ → ℚ}
    (hα : 3 ≤ α) (free : QFree D V (2 * α - 1)) (live : V.Nonempty)
    (hw : ∀ x ∈ V, 0 < w x)
    (hrow : ∀ x ∈ V, mass V w < w x + ((2 * α - 1 : ℕ) : ℚ) * mass (outN D V x) w) :
    HasIndepSet D V (α + 1) := by
  classical
  by_contra hno
  obtain ⟨v, hvV, hvmin⟩ := V.exists_min_image (fun x => mass (outN D V x) w) live
  set d : ℚ := mass (outN D V v) w
  have hmin : ∀ x ∈ V, d ≤ mass (outN D V x) w := fun x hx => hvmin x hx
  have hwv_le : w v ≤ mass V w := single_le_sum (fun x hx => (hw x hx).le) hvV
  have hrow_v : mass V w < w v + ((2 * α - 1 : ℕ) : ℚ) * d := hrow v hvV
  have hq_pos : (0 : ℚ) < ((2 * α - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < 2 * α - 1 by omega)
  have hd : 0 < d := by
    by_contra hle
    have hmul : ((2 * α - 1 : ℕ) : ℚ) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq_pos.le (not_lt.mp hle)
    linarith
  let p := 2 * α - 3
  obtain ⟨hcomp_ge, houtv_acyc, _⟩ := weighted_hompe_core_structure hα free hno hw hd hvV hmin rfl
  obtain ⟨u, hu_out, hu_sink⟩ := acyclic_has_sink (nonempty_of_mass_pos hd) houtv_acyc
  obtain ⟨huV, hvu⟩ := mem_outN.mp hu_out
  have hu_sub : outN D V u ⊆ wremSet D V v p := by
    intro z hz
    obtain ⟨hzV, huz⟩ := mem_outN.mp hz
    refine mem_sdiff.mpr ⟨hzV, fun hin => ?_⟩
    rcases mem_union.mp hin with hz_out | hzB
    · exact hu_sink z hz_out huz
    · obtain ⟨_, k, hkp, path⟩ := mem_winBall.mp hzB
      exact free v (k + 2) (by omega) (by omega) (Walk.step huV hvu (Walk.step hzV huz path))
  have hSp_ge : d ≤ mass (wremSet D V v p) w :=
    (hmin u huV).trans (mass_mono_pos hu_sub fun z hz => hw z (wremSet_sub D V v p hz))
  have hsplit : mass (V \ wremSet D V v p) w + mass (wremSet D V v p) w = mass V w :=
    sum_sdiff (wremSet_sub D V v p)
  have hcast : ((2 * α - 1 : ℕ) : ℚ) = ((2 * α - 2 : ℕ) : ℚ) + 1 := by
    have hsub : 2 * α - 1 = (2 * α - 2) + 1 := by omega
    rw [hsub]; push_cast; ring
  rw [hcast] at hrow_v
  linarith

/-- **Weighted Hompe (Even `q = 2 * α`, `α ≥ 3`) on Positive Strict Rows!** -/
theorem weighted_hompe_even_q_of_strict {D : CH.Digraph} {V : Finset ℕ} {α : ℕ} {w : ℕ → ℚ}
    (hα : 3 ≤ α) (free : QFree D V (2 * α)) (live : V.Nonempty)
    (hw : ∀ x ∈ V, 0 < w x)
    (hrow : ∀ x ∈ V, mass V w < w x + ((2 * α : ℕ) : ℚ) * mass (outN D V x) w) :
    HasIndepSet D V (α + 1) := by
  classical
  by_contra hno
  obtain ⟨v, hvV, hvmin⟩ := V.exists_min_image (fun x => mass (outN D V x) w) live
  set d : ℚ := mass (outN D V v) w
  have hmin : ∀ x ∈ V, d ≤ mass (outN D V x) w := fun x hx => hvmin x hx
  have hwv_le : w v ≤ mass V w := single_le_sum (fun x hx => (hw x hx).le) hvV
  have hrow_v : mass V w < w v + ((2 * α : ℕ) : ℚ) * d := hrow v hvV
  have hq_pos : (0 : ℚ) < ((2 * α : ℕ) : ℚ) := by exact_mod_cast (show 0 < 2 * α by omega)
  have hd : 0 < d := by
    by_contra hle
    have hmul : ((2 * α : ℕ) : ℚ) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq_pos.le (not_lt.mp hle)
    linarith
  let p := 2 * α - 3
  have free_odd : QFree D V (2 * α - 1) := qfree_of_le (by omega) free
  obtain ⟨hcomp_ge, houtv_acyc, hSp_tourn⟩ :=
    weighted_hompe_core_structure hα free_odd hno hw hd hvV hmin rfl
  obtain ⟨u, hu_out, hu_sink⟩ := acyclic_has_sink (nonempty_of_mass_pos hd) houtv_acyc
  obtain ⟨huV, hvu⟩ := mem_outN.mp hu_out
  have hu_sub : outN D V u ⊆ wremSet D V v (p + 1) := by
    intro z hz
    obtain ⟨hzV, huz⟩ := mem_outN.mp hz
    refine mem_sdiff.mpr ⟨hzV, fun hin => ?_⟩
    rcases mem_union.mp hin with hz_out | hzB
    · exact hu_sink z hz_out huz
    · obtain ⟨_, k, hkp, path⟩ := mem_winBall.mp hzB
      exact free v (k + 2) (by omega) (by omega) (Walk.step huV hvu (Walk.step hzV huz path))
  have hSp1_ge : d ≤ mass (wremSet D V v (p + 1)) w :=
    (hmin u huV).trans (mass_mono_pos hu_sub fun z hz => hw z (wremSet_sub D V v (p + 1) hz))
  have hSp1_sub : wremSet D V v (p + 1) ⊆ wremSet D V v p := wremSet_anti (Nat.le_succ p)
  have hSp1_tourn : ∀ x ∈ wremSet D V v (p + 1), ∀ y ∈ wremSet D V v (p + 1), x ≠ y →
      D x y = true ∨ D y x = true :=
    fun x hx y hy hne => hSp_tourn x (hSp1_sub hx) y (hSp1_sub hy) hne
  have free3 : QFree D V 3 := qfree_of_le (by omega) free
  obtain ⟨y, hySp1, hy_sink, hy_in⟩ :=
    tournament_sink free3 (wremSet_sub D V v (p + 1))
      (nonempty_of_mass_pos (lt_of_lt_of_le hd hSp1_ge)) hSp1_tourn
  have hy_out_sub : outN D V y ⊆ winLayer D V v (p + 1) := by
    intro z hz
    obtain ⟨hzV, hyz⟩ := mem_outN.mp hz
    have hz_not_Sp1 : z ∉ wremSet D V v (p + 1) := fun h => hy_sink z h hyz
    have hz_not_outv : z ∉ outN D V v := by
      intro hz_outv
      obtain ⟨z', hz'Sp1, hzz'⟩ :=
        woutN_v_hits_remSet (by omega : 1 ≤ 2 * α) free (by omega : (p + 1) + 2 ≤ 2 * α)
          hw rfl hmin hz_outv
      have hyV : y ∈ V := wremSet_sub D V v (p + 1) hySp1
      by_cases hz'y : z' = y
      · rcases hz'y with rfl
        exact digonfree free (by omega) hyV hzV hyz hzz'
      · have hz'y_arc : D z' y = true := hy_in z' hz'Sp1 hz'y
        have hz'V : z' ∈ V := wremSet_sub D V v (p + 1) hz'Sp1
        exact free y 3 (by decide) (by omega) (Walk.step hzV hyz (Walk.step hz'V hzz' (Walk.step hyV hz'y_arc (Walk.refl y))))
    have hz_inB : z ∈ winBall D V v (p + 1) := by
      by_contra hnotB
      exact hz_not_Sp1 (mem_sdiff.mpr ⟨hzV, fun hu' => (mem_union.mp hu').elim hz_not_outv hnotB⟩)
    have hz_not_Bp : z ∉ winBall D V v p := by
      intro hzBp
      have hyBp1 := step_mem_winBall (wremSet_sub D V v (p + 1) hySp1) hzBp hyz
      exact (mem_sdiff.mp hySp1).2 (mem_union_right _ hyBp1)
    exact mem_sdiff.mpr ⟨hz_inB, hz_not_Bp⟩
  have hLp1_ge : d ≤ mass (winLayer D V v (p + 1)) w :=
    (hmin y (wremSet_sub D V v (p + 1) hySp1)).trans
      (mass_mono_pos hy_out_sub fun z hz => hw z (winBall_sub D V v (p + 1) (winLayer_sub_winBall hvV (p + 1) hz)))
  have hLp1_sub_Sp : winLayer D V v (p + 1) ⊆ wremSet D V v p := by
    intro x hx
    obtain ⟨hxBp1, hxNotBp⟩ := mem_sdiff.mp hx
    have hxV := winBall_sub D V v (p + 1) hxBp1
    refine mem_sdiff.mpr ⟨hxV, fun hin => ?_⟩
    rcases mem_union.mp hin with hx_outv | hxBp
    · exact disjoint_left.mp (outN_v_disjoint_winBall free (by omega : (p + 1) + 1 ≤ 2 * α)) hx_outv hxBp1
    · exact hxNotBp hxBp
  have hdisj_tail : Disjoint (winLayer D V v (p + 1)) (wremSet D V v (p + 1)) := by
    rw [disjoint_left]
    intro x hxL hxR
    exact (mem_sdiff.mp hxR).2 (mem_union_right _ (winLayer_sub_winBall hvV (p + 1) hxL))
  have hSp_ge : 2 * d ≤ mass (wremSet D V v p) w := by
    have hmu := mass_mono_pos (union_subset hLp1_sub_Sp hSp1_sub) fun z hz => hw z (wremSet_sub D V v p hz)
    have hsum : mass (winLayer D V v (p + 1) ∪ wremSet D V v (p + 1)) w =
        mass (winLayer D V v (p + 1)) w + mass (wremSet D V v (p + 1)) w := sum_union hdisj_tail
    linarith
  have hsplit : mass (V \ wremSet D V v p) w + mass (wremSet D V v p) w = mass V w :=
    sum_sdiff (wremSet_sub D V v p)
  have hcast : ((2 * α : ℕ) : ℚ) = ((2 * α - 2 : ℕ) : ℚ) + 2 := by
    have hsub : 2 * α = (2 * α - 2) + 2 := by omega
    rw [hsub]; push_cast; ring
  rw [hcast] at hrow_v
  linarith

end WeightedHompeLayers

/-! ### 4. Unified All-`q ≥ 4` Weighted Independence Theorem & Pass 4 Catalog Forward Rules -/

/-- **UNCONDITIONAL ALL-`q ≥ 4` WEIGHTED HOMPE & LICHIARDOPOL THEOREM ON `¬SmallRow q D V`:**
for EVERY `q ≥ 4`, EVERY `QFree D V q` carrier with `¬WeightedSD.SmallRow q D V` (ZERO flatness,
ZERO `SmallerSmallRow`, ZERO degree floor!) contains an independent set of size `(q + 1) / 2 + 1`! -/
theorem weighted_hompe_all_q_ge_four {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq : 4 ≤ q) (free : QFree D V q) (bad : ¬WeightedSD.SmallRow q D V) :
    HasIndepSet D V ((q + 1) / 2 + 1) := by
  by_cases hq4 : q = 4
  · rcases hq4 with rfl
    exact weighted_lichiardopol_q4 free bad
  · obtain ⟨U, hUV, hUne, w, hw, hrow⟩ := positive_support_of_not_smallRow bad
    have freeU : QFree D U q := free.mono_set hUV
    let α := (q + 1) / 2
    have hα3 : 3 ≤ α := by omega
    by_cases heven : q % 2 = 0
    · have hq_eq : q = 2 * α := by omega
      have free' : QFree D U (2 * α) := hq_eq ▸ freeU
      have hrow' : ∀ x ∈ U, mass U w < w x + ((2 * α : ℕ) : ℚ) * mass (outN D U x) w := by
        simpa only [hq_eq] using hrow
      exact hasIndepSet_mono hUV (weighted_hompe_even_q_of_strict hα3 free' hUne hw hrow')
    · have hq_eq : q = 2 * α - 1 := by omega
      have free' : QFree D U (2 * α - 1) := hq_eq ▸ freeU
      have hrow' : ∀ x ∈ U, mass U w < w x + ((2 * α - 1 : ℕ) : ℚ) * mass (outN D U x) w := by
        simpa only [hq_eq] using hrow
      exact hasIndepSet_mono hUV (weighted_hompe_odd_q_of_strict hα3 free' hUne hw hrow')

/-- Carrier weighted Hompe independence rule (fires directly on `dualSource`, `selectedFamily`,
`dualFamily`, and EVERY `¬SmallRow q` subgraph for `4 ≤ q`!). -/
theorem carrier_bad_hompe_indep {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq : 4 ≤ q) (free : QFree D V q) (bad : ¬WeightedSD.SmallRow q D V) :
    HasIndepSet D V ((q + 1) / 2 + 1) :=
  weighted_hompe_all_q_ge_four hq free bad

private theorem indep_ne_V_of_not_smallRow {D : CH.Digraph} {V I : Finset ℕ} {q : ℕ}
    (bad : ¬WeightedSD.SmallRow q D V) (hind : ∀ x ∈ I, ∀ y ∈ I, D x y = false) :
    I ≠ V := by
  intro heq
  obtain ⟨U, hUV, hUne, w, hw, hrow⟩ := positive_support_of_not_smallRow bad
  obtain ⟨u, huU⟩ := hUne
  have huV : u ∈ V := hUV huU
  have hout0 : mass (outN D U u) w = 0 := by
    have hemp : outN D U u = ∅ := by
      ext y
      simp only [mem_outN, notMem_empty, iff_false, not_and]
      intro hyU huy
      exact Bool.noConfusion (huy.symm.trans (hind u (heq ▸ huV) y (heq ▸ hUV hyU)))
    rw [hemp]; rfl
  have hru := hrow u huU
  rw [hout0, mul_zero, add_zero] at hru
  have hwu_le : w u ≤ mass U w := single_le_sum (fun x hx => (hw x hx).le) huU
  linarith

/-- **Unpacked Weighted Hompe Witness on EVERY `¬SmallRow q D V` (`4 ≤ q`, `ch_family_split_result`):**
emits exact `OutForkDefect` lingua franca (`I ⊆ V`, `(q + 1)/2 + 1 ≤ I.card`, `3 ≤ I.card`,
`2 ≤ I.card`, `I ≠ V`, `∀ x ∈ I, ∀ y ∈ I, D x y = false`, and explicit non-adjacent `a ≠ b ∈ I`)! -/
theorem carrier_bad_hompe_indep_witness {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq : 4 ≤ q) (free : QFree D V q) (bad : ¬WeightedSD.SmallRow q D V) :
    ∃ I : Finset ℕ, I ⊆ V ∧ (q + 1) / 2 + 1 ≤ I.card ∧ 3 ≤ I.card ∧ 2 ≤ I.card ∧ I ≠ V ∧
      (∀ x ∈ I, ∀ y ∈ I, D x y = false) ∧
      ∃ a ∈ I, ∃ b ∈ I, a ∈ V ∧ b ∈ V ∧ a ≠ b ∧ D a b = false ∧ D b a = false := by
  obtain ⟨I, ⟨hIV, hind⟩, hcard⟩ := weighted_hompe_all_q_ge_four hq free bad
  have hI3 : 3 ≤ I.card := by omega
  have hI2 : 2 ≤ I.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < I.card)
  have hproper : I ≠ V := indep_ne_V_of_not_smallRow bad hind
  exact ⟨I, hIV, hcard, hI3, hI2, hproper, hind,
    a, ha, b, hb, hIV ha, hIV hb, hab, hind a ha b hb, hind b hb a ha⟩

/-- **Unpacked Weighted Hompe Witness on EVERY `ShortestCycleWeights.Model q n` (`4 ≤ q`,
`ch_family_split_result`):** ALSO emits exterior strictness `∀ x ∈ X.V \ I, mass < row` so ALL 6
`OutForkDefect` & `ClusterNonModularity` upstream rules fire on `dualSource` with size `(q+1)/2 + 1`! -/
theorem model_hompe_indep_witness {q budget : ℕ} (X : Closure.ShortestCycleWeights.Model q budget)
    (hq : 4 ≤ q) :
    ∃ I : Finset ℕ, I ⊆ X.V ∧ (q + 1) / 2 + 1 ≤ I.card ∧ 3 ≤ I.card ∧ 2 ≤ I.card ∧ I ≠ X.V ∧
      (∀ x ∈ I, ∀ y ∈ I, X.D x y = false) ∧
      (∀ x ∈ X.V \ I, WeightedSD.mass X.V (fun v => (X.weights v : ℚ)) <
        WeightedSD.row q X.D X.V (fun v => (X.weights v : ℚ)) x) ∧
      ∃ a ∈ I, ∃ b ∈ I, a ∈ X.V ∧ b ∈ X.V ∧ a ≠ b ∧ X.D a b = false ∧ X.D b a = false := by
  have hbad : ¬WeightedSD.SmallRow q X.D X.V := by
    intro hsr
    obtain ⟨i, hiV, hle⟩ := hsr (fun v => (X.weights v : ℚ)) (fun _ _ => Nat.cast_nonneg _) X.live
    exact (X.strict i hiV).not_ge hle
  obtain ⟨I, hIV, hcard, hI3, hI2, hproper, hind, a, ha, b, hb, haV, hbV, hab, h1, h2⟩ :=
    carrier_bad_hompe_indep_witness hq X.free hbad
  exact ⟨I, hIV, hcard, hI3, hI2, hproper, hind,
    fun x hx => X.strict x (mem_sdiff.mp hx).1,
    a, ha, b, hb, haV, hbV, hab, h1, h2⟩

/-- **Weighted All-`q ≥ 4` Shortest-`(q + 1)`-Cycle Exterior Independent Vertex on EVERY `¬SmallRow q`:**
fires directly on `dualFamily` cycles (`slackA`, `slackB`, `leftPortCycle`, `outsideCycle`, …)! -/
theorem carrier_bad_cycle_exterior_indep {D : CH.Digraph} {V C : Finset ℕ} {q : ℕ}
    (hq : 4 ≤ q) (hC : Cycle D V q C) (free : QFree D V q) (bad : ¬WeightedSD.SmallRow q D V) :
    ∃ I : Finset ℕ, I ⊆ V ∧ (q + 1) / 2 + 1 ≤ I.card ∧ (∀ x ∈ I, ∀ y ∈ I, D x y = false) ∧
      ∃ x ∈ I, x ∈ V \ C := by
  obtain ⟨I, ⟨hIV, hind⟩, hcard⟩ := weighted_hompe_all_q_ge_four hq free bad
  obtain ⟨x, hxI, hxOut, _⟩ := cycle_exists_exterior_indep_vertex hC hIV hind hcard
  exact ⟨I, hIV, hcard, hind, x, hxI, hxOut⟩

-- Forward registrations retired in Pass 5 (100% subsumed by Module #32 `WeightedQ3IndepAndEndpointLaws` for ALL `3 ≤ q`).

ch_catalog_axioms positive_support_of_not_smallRow
ch_catalog_axioms weighted_lichiardopol_q4_of_strict
ch_catalog_axioms weighted_lichiardopol_q4
ch_catalog_axioms weighted_hompe_odd_q_of_strict
ch_catalog_axioms weighted_hompe_even_q_of_strict
ch_catalog_axioms weighted_hompe_all_q_ge_four
ch_catalog_axioms carrier_bad_hompe_indep
ch_catalog_axioms carrier_bad_hompe_indep_witness
ch_catalog_axioms model_hompe_indep_witness
ch_catalog_axioms carrier_bad_cycle_exterior_indep

end LeanCH.BR.WeightedHompeAndLichiardopolClosure
