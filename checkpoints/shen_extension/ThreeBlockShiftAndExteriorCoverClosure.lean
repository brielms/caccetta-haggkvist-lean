import checkpoints.shen_extension.BalancedOffsetAndRatioClosure
import checkpoints.shen_extension.Factor3aCorePack
import checkpoints.shen_extension.CatalogRuleRegistration

/-!
# 3-Block Asymmetric Shift Closure (`q = 5, r₀ = 2`) & Tight-Regular Exterior `k`-Fold Cover
# (`ThreeBlockShiftAndExteriorCoverClosure.lean`, Module #38)

Zero-`sorry`, zero-`native_decide`, `autoImplicit = false` Lean 4.35.0 formalization of:

1. **P-Independent 3-Block Asymmetric Shift & Asymmetric Box-LCP Criterion (`threeBlockShift_row_diff`,
   `smallRow_of_threeBlockShift_box`):**
   For ANY `BalancedOffsetOrbit q P m k r₀ E V W B f` with `3 ≤ P`, `1 ≤ r₀`, and `NoExtraCross O`,
   shifting block `0` by `-d` and blocks `1, 2` by `+d / 2` (leaving `3 ≤ t < P` and `W` untouched)
   yields the EXACT same operator `shiftL q m k r₀ d` on the asymmetric box `[-2 x, +x]^m`
   (`2×` wider on the negative side!).
2. **Even-`r₀` Book Closure (`q5_r2_noExtraCross_smallRow`):**
   Using 9 explicit rational vectors and 18 lines of pure `linarith` over `ℚ`, unconditionally closes
   EVERY `BalancedOffsetOrbit 5 P 5 1 2` (`NoExtraCross O`, ALL `3 ≤ P`, ALL `W`, ZERO `Sat`)!
   Combined with Module #36's Theorem 1A (`q ≡ 3 (mod 4)`), ALL `NoExtraCross` interior
   `BalancedOffsetOrbit`s up to `q = 5` (both `r₀ = 1` and `r₀ = 2`) are now 100% closed.
3. **Tight-Regular Exterior `k`-Fold Cover (`exterior_k_fold_cover`) & `C_4^k`-Stability Cut Obstruction
   (`c4_stability_exterior_cut_lower`, `c4_stability_exterior_cut_contra`):**
   On every tight-regular host (`V.card = q * (s - 1) + 2`, `2 ≤ q`, `2 ≤ s`, `∀ t < s, NoHost q t`):
   - Every subset `X ⊆ V` with `2 ≤ X.card < V.card` admits an **EXTERIOR** vertex `v ∈ V \ X`
     sending at least `(X.card + q - 1) / q` arcs into `X` (`X.card + q - 1 ≤ q * (outN D X v).card`),
     directly separating Factor 3a (`|V| = 3 * s - 1`) from the `C_4^k ⊕ X_{16}` barrier!
   - For `q = 3`, any partition `V = Y ∪ X` with `3 * e(Y, Y) ≤ |Y|^2` forces
     `(X.card + 1) * Y.card ≤ 3 * e(Y, X)`, refuting `4 * e(Y, X) ≤ X.card * Y.card`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.ThreeBlockShiftAndExteriorCoverClosure

open Finset BRq2 BRq3 BR45 WeightedSD AllOddQPetalAndOffsetOrbitClosure
open BalancedOffsetAndRatioClosure BypassRepair Factor3aCorePack
open scoped Classical

private lemma ite_eq_left {α : Type*} {p : Prop} [Decidable p] (hp : p) {a b : α} :
    (if p then a else b) = a := by simp only [hp, ↓reduceIte]

private lemma ite_eq_right {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) {a b : α} :
    (if p then a else b) = b := by simp only [hp, ↓reduceIte]

/-! ### Section 1: `P`-Independent 3-Block Asymmetric Shift (`[-2 x, +x]^m`) -/

/-- `P`-independent 3-block zero-sum primal shift: `-d i` on block `0`, `+d i / 2` on blocks
`1` and `2`, and `0` on blocks `3 ≤ t < P` and on `W`. -/
noncomputable def threeBlockShift (m : ℕ) (f : ℕ → ℕ → ℕ) (d : ℕ → ℚ) (v : ℕ) : ℚ :=
  (∑ c ∈ range m, if v = f 1 c then d c / 2 else 0) +
  (∑ c ∈ range m, if v = f 2 c then d c / 2 else 0) -
  (∑ c ∈ range m, if v = f 0 c then d c else 0)

private lemma threeBlockShift_eval {q P m k r₀ : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit q P m k r₀ E V W B f) (d : ℕ → ℚ) :
    (∀ i < m, threeBlockShift m f d (f 0 i) = -d i) ∧
    (∀ i < m, threeBlockShift m f d (f 1 i) = d i / 2) ∧
    (∀ i < m, threeBlockShift m f d (f 2 i) = d i / 2) ∧
    (∀ t < P, 3 ≤ t → ∀ i < m, threeBlockShift m f d (f t i) = 0) ∧
    (∀ u ∈ W, threeBlockShift m f d u = 0) := by
  have hP := O.hP
  have hsum_same : ∀ t < P, ∀ i < m, ∀ g : ℕ → ℚ,
      ∑ c ∈ range m, (if f t i = f t c then g c else 0) = g i := by
    intro t ht i hi g
    have hcongr : ∑ c ∈ range m, (if f t i = f t c then g c else 0) =
        ∑ c ∈ range m, (if i = c then g c else 0) :=
      Finset.sum_congr rfl fun c hc => by
        by_cases hic : i = c
        · subst hic; simp
        · have hne : f t i ≠ f t c := fun h => hic (O.f_inj ht ht hi (mem_range.mp hc) h).2
          simp [hic, hne]
    rw [hcongr, Finset.sum_ite_eq]; simp [hi]
  have hsum_diff : ∀ t₁ < P, ∀ t₂ < P, t₁ ≠ t₂ → ∀ i < m, ∀ g : ℕ → ℚ,
      ∑ c ∈ range m, (if f t₁ i = f t₂ c then g c else 0) = 0 := by
    intro t₁ ht₁ t₂ ht₂ hne i hi g
    refine Finset.sum_eq_zero fun c hc => ?_
    have hneq : f t₁ i ≠ f t₂ c := fun h => hne (O.f_inj ht₁ ht₂ hi (mem_range.mp hc) h).1
    simp [hneq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold threeBlockShift
    rw [hsum_diff 0 (by omega) 1 (by omega) (by omega) i hi,
        hsum_diff 0 (by omega) 2 (by omega) (by omega) i hi,
        hsum_same 0 (by omega) i hi]
    ring
  · intro i hi
    unfold threeBlockShift
    rw [hsum_same 1 (by omega) i hi,
        hsum_diff 1 (by omega) 2 (by omega) (by omega) i hi,
        hsum_diff 1 (by omega) 0 (by omega) (by omega) i hi]
    ring
  · intro i hi
    unfold threeBlockShift
    rw [hsum_diff 2 (by omega) 1 (by omega) (by omega) i hi,
        hsum_same 2 (by omega) i hi,
        hsum_diff 2 (by omega) 0 (by omega) (by omega) i hi]
    ring
  · intro t ht ht3 i hi
    unfold threeBlockShift
    rw [hsum_diff t ht 1 (by omega) (by omega) i hi,
        hsum_diff t ht 2 (by omega) (by omega) i hi,
        hsum_diff t ht 0 (by omega) (by omega) i hi]
    ring
  · intro u huW
    unfold threeBlockShift
    have hW : ∀ t < P, ∀ g : ℕ → ℚ, ∑ c ∈ range m, (if u = f t c then g c else 0) = 0 := by
      intro t ht g
      refine Finset.sum_eq_zero fun c hc => ?_
      have hne : u ≠ f t c := fun h => O.f_not_W ht (mem_range.mp hc) (h ▸ huW)
      simp [hne]
    rw [hW 1 (by omega), hW 2 (by omega), hW 0 (by omega)]
    ring

private lemma sum_V_threeBlockShift {q P m k r₀ : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit q P m k r₀ E V W B f) (d : ℕ → ℚ)
    (g : ℕ → ℚ → ℚ) (hg0 : ∀ v, g v 0 = 0) :
    ∑ v ∈ V, g v (threeBlockShift m f d v) =
      ∑ i ∈ range m, (g (f 0 i) (-d i) + g (f 1 i) (d i / 2) + g (f 2 i) (d i / 2)) := by
  have hP := O.hP
  obtain ⟨h0, h1, h2, hge3, hW⟩ := threeBlockShift_eval O d
  rw [O.sum_V_split (fun v => g v (threeBlockShift m f d v))]
  have hW0 : ∑ u ∈ W, g u (threeBlockShift m f d u) = 0 :=
    Finset.sum_eq_zero fun u hu => by rw [hW u hu, hg0]
  rw [hW0, add_zero]
  have h0m : (0 : ℕ) ∈ range P := mem_range.mpr (by omega)
  have h1m : (1 : ℕ) ∈ (range P).erase 0 := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  have h2m : (2 : ℕ) ∈ ((range P).erase 0).erase 1 :=
    mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩⟩
  rw [← add_sum_erase _ _ h0m, ← add_sum_erase _ _ h1m, ← add_sum_erase _ _ h2m]
  have hrest : ∑ t ∈ (((range P).erase 0).erase 1).erase 2,
      ∑ i ∈ range m, g (f t i) (threeBlockShift m f d (f t i)) = 0 := by
    refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun i hi => ?_
    have ht2 : t ≠ 2 := (mem_erase.mp ht).1
    have ht1 : t ≠ 1 := (mem_erase.mp (mem_erase.mp ht).2).1
    have ht0 : t ≠ 0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).1
    have htP : t < P := mem_range.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).2
    rw [hge3 t htP (by omega) i (mem_range.mp hi), hg0]
  rw [hrest, add_zero]
  have hS0 : ∑ i ∈ range m, g (f 0 i) (threeBlockShift m f d (f 0 i)) =
      ∑ i ∈ range m, g (f 0 i) (-d i) :=
    Finset.sum_congr rfl fun i hi => by rw [h0 i (mem_range.mp hi)]
  have hS1 : ∑ i ∈ range m, g (f 1 i) (threeBlockShift m f d (f 1 i)) =
      ∑ i ∈ range m, g (f 1 i) (d i / 2) :=
    Finset.sum_congr rfl fun i hi => by rw [h1 i (mem_range.mp hi)]
  have hS2 : ∑ i ∈ range m, g (f 2 i) (threeBlockShift m f d (f 2 i)) =
      ∑ i ∈ range m, g (f 2 i) (d i / 2) :=
    Finset.sum_congr rfl fun i hi => by rw [h2 i (mem_range.mp hi)]
  rw [hS0, hS1, hS2, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-- Exact row-sum shift identity for `threeBlockShift` under `NoExtraCross O`
(ALL `3 ≤ P`, ALL `1 ≤ r₀`, ALL `W`, ZERO `Sat`!). -/
theorem threeBlockShift_row_diff {q P m k r₀ : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit q P m k r₀ E V W B f) (hr0 : 1 ≤ r₀) (hno : NoExtraCross O)
    (w d : ℕ → ℚ) :
    let w' : ℕ → ℚ := fun v => w v + threeBlockShift m f d v
    mass V w' = mass V w ∧
    (∀ u ∈ W, WeightedSD.row q E V w' u = WeightedSD.row q E V w u) ∧
    (∀ t < P, 3 ≤ t → ∀ i < m, WeightedSD.row q E V w' (f t i) = WeightedSD.row q E V w (f t i)) ∧
    (∀ i < m, WeightedSD.row q E V w' (f 0 i) = WeightedSD.row q E V w (f 0 i) - shiftL q m k r₀ d i) ∧
    (∀ i < m, WeightedSD.row q E V w' (f 1 i) = WeightedSD.row q E V w (f 1 i) + shiftL q m k r₀ d i / 2) ∧
    (∀ i < m, WeightedSD.row q E V w' (f 2 i) = WeightedSD.row q E V w (f 2 i) + shiftL q m k r₀ d i / 2) := by
  intro w'
  have hP := O.hP
  have hm2 := O.hm_ge_two
  have hr0m := O.hr0_lt_m
  obtain ⟨h0, h1, h2, hge3, hW⟩ := threeBlockShift_eval O d
  have hrow_add : ∀ u, WeightedSD.row q E V w' u =
      WeightedSD.row q E V w u + threeBlockShift m f d u +
        (q : ℚ) * ∑ v ∈ V, if E u v = true then threeBlockShift m f d v else 0 := by
    intro u
    unfold WeightedSD.row outW
    dsimp only [w']
    have hsplit : ∑ v ∈ V, (if E u v = true then w v + threeBlockShift m f d v else 0) =
        (∑ v ∈ V, if E u v = true then w v else 0) +
        (∑ v ∈ V, if E u v = true then threeBlockShift m f d v else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hsplit]; ring
  have hout_sum : ∀ u, ∑ v ∈ V, (if E u v = true then threeBlockShift m f d v else 0) =
      ∑ j ∈ range m, (-(if E u (f 0 j) = true then d j else 0) +
        (if E u (f 1 j) = true then d j / 2 else 0) +
        (if E u (f 2 j) = true then d j / 2 else 0)) := by
    intro u
    have hs := sum_V_threeBlockShift O d (fun v x => if E u v = true then x else 0)
      (fun v => by split_ifs <;> rfl)
    rw [hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e0 : E u (f 0 j) = true <;> by_cases e1 : E u (f 1 j) = true <;>
      by_cases e2 : E u (f 2 j) = true <;> simp [e0, e1, e2]
  have hcross_iff : ∀ s < P, ∀ t < P, s ≠ t → ∀ i < m, ∀ j < m,
      E (f s i) (f t j) = true ↔ (i = r₀ + k - 1 ∧ j = 0) ∨ (i = m - 1 ∧ j = r₀) := by
    intro s hs t ht hst i hi j hj
    constructor
    · intro he
      exact hno i hi j hj ((O.cross_sym s hs t ht hst i hi j hj).symm.trans he)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact O.bridge_in s hs t ht hst
      · exact O.bridge_out s hs t ht hst
  have hsame_iff : ∀ t < P, ∀ i < m, ∀ j < m, E (f t i) (f t j) = true ↔ j = i + 1 := by
    intro t ht i hi j hj
    have he := (O.chain t ht).edge i ((O.card t ht).symm ▸ hi) j ((O.card t ht).symm ▸ hj)
    exact ⟨fun hx => by have := he.mp hx; omega, fun hx => he.mpr (by omega)⟩
  have hsame_sum : ∀ t < P, ∀ i < m,
      ∑ j ∈ range m, (if E (f t i) (f t j) = true then d j else 0) =
        if i + 1 < m then d (i + 1) else 0 := by
    intro t ht i hi
    have hcongr : ∑ j ∈ range m, (if E (f t i) (f t j) = true then d j else 0) =
        ∑ j ∈ range m, (if j = i + 1 then d j else 0) :=
      Finset.sum_congr rfl fun j hj => by
        by_cases h : j = i + 1
        · have he := (hsame_iff t ht i hi j (mem_range.mp hj)).mpr h
          rw [ite_eq_left he, ite_eq_left h]
        · have he : ¬(E (f t i) (f t j) = true) := fun h' => h ((hsame_iff t ht i hi j (mem_range.mp hj)).mp h')
          rw [ite_eq_right he, ite_eq_right h]
    rw [hcongr, Finset.sum_ite_eq']; simp
  have hcross_sum : ∀ s < P, ∀ t < P, s ≠ t → ∀ i < m,
      ∑ j ∈ range m, (if E (f s i) (f t j) = true then d j else 0) =
        (if i = r₀ + k - 1 then d 0 else 0) + (if i = m - 1 then d r₀ else 0) := by
    intro s hs t ht hst i hi
    have hterm : ∀ j ∈ range m, (if E (f s i) (f t j) = true then d j else 0) =
        (if i = r₀ + k - 1 ∧ j = 0 then d j else 0) + (if i = m - 1 ∧ j = r₀ then d j else 0) := by
      intro j hj
      have hjlt := mem_range.mp hj
      have hiff := hcross_iff s hs t ht hst i hi j hjlt
      by_cases hA : i = r₀ + k - 1 ∧ j = 0
      · have hB : ¬(i = m - 1 ∧ j = r₀) := by rintro ⟨_, h2'⟩; omega
        have he := hiff.mpr (Or.inl hA)
        rw [ite_eq_left he, ite_eq_left hA, ite_eq_right hB, add_zero]
      · by_cases hB : i = m - 1 ∧ j = r₀
        · have he := hiff.mpr (Or.inr hB)
          rw [ite_eq_left he, ite_eq_right hA, ite_eq_left hB, zero_add]
        · have he : ¬(E (f s i) (f t j) = true) := fun h' => by
            rcases hiff.mp h' with ha | hb
            · exact hA ha
            · exact hB hb
          rw [ite_eq_right he, ite_eq_right hA, ite_eq_right hB, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · by_cases hA : i = r₀ + k - 1
      · simp only [hA, true_and, ↓reduceIte, Finset.sum_ite_eq', mem_range, show 0 < m by omega]
      · simp [hA]
    · by_cases hB : i = m - 1
      · simp only [hB, true_and, ↓reduceIte, Finset.sum_ite_eq', mem_range, hr0m]
      · simp [hB]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mass
    dsimp only [w']
    rw [Finset.sum_add_distrib]
    have hzero : ∑ v ∈ V, threeBlockShift m f d v = 0 := by
      have hs := sum_V_threeBlockShift O d (fun _ x => x) (fun _ => rfl)
      rw [hs]; exact Finset.sum_eq_zero fun i _ => by ring
    rw [hzero, add_zero]
  · intro u huW
    rw [hrow_add u, hW u huW, hout_sum u]
    have hzero : ∑ j ∈ range m, (-(if E u (f 0 j) = true then d j else 0) +
        (if E u (f 1 j) = true then d j / 2 else 0) +
        (if E u (f 2 j) = true then d j / 2 else 0)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [O.inW 1 (by omega) j (mem_range.mp hj) u huW,
          O.inW 2 (by omega) j (mem_range.mp hj) u huW]
        split_ifs <;> ring
    rw [hzero]; ring
  · intro t ht ht3 i hi
    rw [hrow_add (f t i), hge3 t ht ht3 i hi, hout_sum (f t i)]
    have hzero : ∑ j ∈ range m, (-(if E (f t i) (f 0 j) = true then d j else 0) +
        (if E (f t i) (f 1 j) = true then d j / 2 else 0) +
        (if E (f t i) (f 2 j) = true then d j / 2 else 0)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [O.cross_sym t ht 0 (by omega) (by omega) i hi j (mem_range.mp hj),
          O.cross_sym t ht 1 (by omega) (by omega) i hi j (mem_range.mp hj),
          O.cross_sym t ht 2 (by omega) (by omega) i hi j (mem_range.mp hj)]
        split_ifs <;> ring
    rw [hzero]; ring
  · intro i hi
    rw [hrow_add (f 0 i), h0 i hi, hout_sum (f 0 i)]
    have hcombine : ∑ j ∈ range m, (-(if E (f 0 i) (f 0 j) = true then d j else 0) +
        (if E (f 0 i) (f 1 j) = true then d j / 2 else 0) +
        (if E (f 0 i) (f 2 j) = true then d j / 2 else 0)) =
        (∑ j ∈ range m, if E (f 0 i) (f 1 j) = true then d j else 0) -
        (∑ j ∈ range m, if E (f 0 i) (f 0 j) = true then d j else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [O.cross_sym 0 (by omega) 2 (by omega) (by omega) i hi j (mem_range.mp hj)]
      split_ifs <;> ring
    rw [hcombine, hsame_sum 0 (by omega) i hi, hcross_sum 0 (by omega) 1 (by omega) (by omega) i hi]
    unfold shiftL; split_ifs <;> ring
  · intro i hi
    rw [hrow_add (f 1 i), h1 i hi, hout_sum (f 1 i)]
    have hcombine : ∑ j ∈ range m, (-(if E (f 1 i) (f 0 j) = true then d j else 0) +
        (if E (f 1 i) (f 1 j) = true then d j / 2 else 0) +
        (if E (f 1 i) (f 2 j) = true then d j / 2 else 0)) =
        ((∑ j ∈ range m, if E (f 1 i) (f 1 j) = true then d j else 0) -
         (∑ j ∈ range m, if E (f 1 i) (f 0 j) = true then d j else 0)) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [O.cross_sym 1 (by omega) 2 (by omega) (by omega) i hi j (mem_range.mp hj),
        O.cross_sym 1 (by omega) 0 (by omega) (by omega) i hi j (mem_range.mp hj)]
      split_ifs <;> ring
    rw [hcombine, hsame_sum 1 (by omega) i hi, hcross_sum 1 (by omega) 0 (by omega) (by omega) i hi]
    unfold shiftL; split_ifs <;> ring
  · intro i hi
    rw [hrow_add (f 2 i), h2 i hi, hout_sum (f 2 i)]
    have hcombine : ∑ j ∈ range m, (-(if E (f 2 i) (f 0 j) = true then d j else 0) +
        (if E (f 2 i) (f 1 j) = true then d j / 2 else 0) +
        (if E (f 2 i) (f 2 j) = true then d j / 2 else 0)) =
        ((∑ j ∈ range m, if E (f 2 i) (f 2 j) = true then d j else 0) -
         (∑ j ∈ range m, if E (f 2 i) (f 0 j) = true then d j else 0)) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [O.cross_sym 2 (by omega) 1 (by omega) (by omega) i hi j (mem_range.mp hj),
        O.cross_sym 2 (by omega) 0 (by omega) (by omega) i hi j (mem_range.mp hj)]
      split_ifs <;> ring
    rw [hcombine, hsame_sum 2 (by omega) i hi, hcross_sum 2 (by omega) 0 (by omega) (by omega) i hi]
    unfold shiftL; split_ifs <;> ring

/-- **Universal Asymmetric Box-LCP Contradiction on `[-2 x, +x]^m`**:
Any vector `d` satisfying the asymmetric box-LCP conditions against an `S_P`-symmetric strict
witness `w` on `BalancedOffsetOrbit q P m k r₀` (`1 ≤ r₀`, `NoExtraCross O`) zeros out at least
one vertex while preserving strict `SmallRow`-violation on the surviving nonempty proper support,
contradicting `SmallerSmallRow q V.card`! -/
theorem contra_of_threeBlockShift_box {q P m k r₀ : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit q P m k r₀ E V W B f) (hr0 : 1 ≤ r₀) (hno : NoExtraCross O)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    {w : ℕ → ℚ} (hw_pos : ∀ v ∈ V, 0 < w v)
    (hw_sym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v)
    (d : ℕ → ℚ)
    (hbox : ∀ i < m, -2 * w (f 0 i) ≤ d i ∧ d i ≤ w (f 0 i))
    (htight : ∃ c < m, d c = w (f 0 c) ∨ d c = -2 * w (f 0 c))
    (hle : ∀ i < m, d i < w (f 0 i) → shiftL q m k r₀ d i ≤ 0)
    (hge : ∀ i < m, -2 * w (f 0 i) < d i → 0 ≤ shiftL q m k r₀ d i) : False := by
  have hP := O.hP
  have hm2 := O.hm_ge_two
  let w' : ℕ → ℚ := fun v => w v + threeBlockShift m f d v
  obtain ⟨h0, h1, h2, hge3, hW⟩ := threeBlockShift_eval O d
  obtain ⟨hmass, hrowW, hrowGe3, hrow0, hrow1, hrow2⟩ := threeBlockShift_row_diff O hr0 hno w d
  have hw'_nn : ∀ v ∈ V, 0 ≤ w' v := by
    intro v hv
    dsimp only [w']
    rcases O.mem_V_cases hv with ⟨t, ht, i, hi, rfl⟩ | hvW
    · by_cases ht0 : t = 0
      · subst t; rw [h0 i hi]; linarith only [(hbox i hi).2]
      · by_cases ht1 : t = 1
        · subst t; rw [h1 i hi, hw_sym 1 (by omega) i hi]; linarith only [(hbox i hi).1]
        · by_cases ht2 : t = 2
          · subst t; rw [h2 i hi, hw_sym 2 (by omega) i hi]; linarith only [(hbox i hi).1]
          · rw [hge3 t ht (by omega) i hi, add_zero]; exact (hw_pos _ hv).le
    · rw [hW v hvW, add_zero]; exact (hw_pos _ hv).le
  let S : Finset ℕ := V.filter (fun v => w' v ≠ 0)
  have hSV : S ⊆ V := filter_subset _ V
  have hSneV : S ≠ V := by
    obtain ⟨c, hc, hce⟩ := htight
    intro hEq
    rcases hce with hhi | hlo
    · have hmem : f 0 c ∈ S := by rw [hEq]; exact O.f_mem_V (show 0 < P by omega) hc
      have hne := (mem_filter.mp hmem).2
      apply hne; dsimp only [w']; rw [h0 c hc, hhi]; ring
    · have hmem : f 1 c ∈ S := by rw [hEq]; exact O.f_mem_V (show 1 < P by omega) hc
      have hne := (mem_filter.mp hmem).2
      apply hne; dsimp only [w']; rw [h1 c hc, hw_sym 1 (by omega) c hc, hlo]; ring
  have hSne : S.Nonempty := by
    have hp0 : 0 < w (f 0 0) := hw_pos _ (O.f_mem_V (show 0 < P by omega) (by omega))
    by_cases hdz : d 0 = w (f 0 0)
    · refine ⟨f 1 0, mem_filter.mpr ⟨O.f_mem_V (show 1 < P by omega) (by omega), ?_⟩⟩
      dsimp only [w']; rw [h1 0 (by omega), hw_sym 1 (by omega) 0 (by omega), hdz]; linarith only [hp0]
    · refine ⟨f 0 0, mem_filter.mpr ⟨O.f_mem_V (show 0 < P by omega) (by omega), ?_⟩⟩
      dsimp only [w']; rw [h0 0 (by omega)]; intro hz; exact hdz (by linarith only [hz])
  have hmass_S : mass S w' = mass V w := by
    rw [← hmass]
    unfold mass
    refine Finset.sum_subset hSV fun v hvV hvS => ?_
    by_contra hne
    exact hvS (mem_filter.mpr ⟨hvV, hne⟩)
  have hout_S : ∀ u ∈ S, outW E S w' u = outW E V w' u := by
    intro u _
    unfold outW
    refine Finset.sum_subset hSV fun v hvV hvS => ?_
    have hz : w' v = 0 := by by_contra hne; exact hvS (mem_filter.mpr ⟨hvV, hne⟩)
    rw [hz]; split_ifs <;> rfl
  have hsr : SmallRow q E S := small.induced free S hSV hSneV
  refine hsr.no_strict hSne w' (fun v hv => hw'_nn v (hSV hv)) fun u huS => ?_
  have huV : u ∈ V := hSV huS
  have hune : w' u ≠ 0 := (mem_filter.mp huS).2
  rw [hmass_S, WeightedSD.row, hout_S u huS]
  change mass V w < WeightedSD.row q E V w' u
  rcases O.mem_V_cases huV with ⟨t, ht, i, hi, rfl⟩ | huW
  · by_cases ht0 : t = 0
    · subst t
      have hlt : d i < w (f 0 i) := by
        have hle' := (hbox i hi).2
        have hne' : d i ≠ w (f 0 i) := fun heq => hune (by dsimp only [w']; rw [h0 i hi, heq]; ring)
        exact lt_of_le_of_ne hle' hne'
      rw [hrow0 i hi]
      linarith only [hw_strict _ huV, hle i hi hlt]
    · by_cases ht1 : t = 1
      · subst t
        have hgt : -2 * w (f 0 i) < d i := by
          have hge' := (hbox i hi).1
          have hne' : d i ≠ -2 * w (f 0 i) := fun heq =>
            hune (by dsimp only [w']; rw [h1 i hi, hw_sym 1 (by omega) i hi, heq]; ring)
          exact lt_of_le_of_ne hge' hne'.symm
        rw [hrow1 i hi]
        linarith only [hw_strict _ huV, hge i hi hgt]
      · by_cases ht2 : t = 2
        · subst t
          have hgt : -2 * w (f 0 i) < d i := by
            have hge' := (hbox i hi).1
            have hne' : d i ≠ -2 * w (f 0 i) := fun heq =>
              hune (by dsimp only [w']; rw [h2 i hi, hw_sym 2 (by omega) i hi, heq]; ring)
            exact lt_of_le_of_ne hge' hne'.symm
          rw [hrow2 i hi]
          linarith only [hw_strict _ huV, hge i hi hgt]
        · rw [hrowGe3 t ht (by omega) i hi]; exact hw_strict _ huV
  · rw [hrowW u huW]; exact hw_strict _ huV

/-! ### Section 2: Crown Jewel Theorem C-1 (`q = 5, m = 5, k = 1, r₀ = 2, NoExtraCross`) -/

private def vec5 (v0 v1 v2 v3 v4 : ℚ) (i : ℕ) : ℚ :=
  match i with
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | 4 => v4
  | _ => 0

private lemma shiftL_q5_r2_eval (v0 v1 v2 v3 v4 : ℚ) :
    shiftL 5 5 1 2 (vec5 v0 v1 v2 v3 v4) 0 = v0 + 5 * v1 ∧
    shiftL 5 5 1 2 (vec5 v0 v1 v2 v3 v4) 1 = v1 + 5 * v2 ∧
    shiftL 5 5 1 2 (vec5 v0 v1 v2 v3 v4) 2 = v2 + 5 * v3 - 5 * v0 ∧
    shiftL 5 5 1 2 (vec5 v0 v1 v2 v3 v4) 3 = v3 + 5 * v4 ∧
    shiftL 5 5 1 2 (vec5 v0 v1 v2 v3 v4) 4 = v4 - 5 * v2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold shiftL vec5; norm_num)

private lemma nat_lt_five_cases {i : ℕ} (hi : i < 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

/-- **CROWN JEWEL THEOREM C-1 (`q5_r2_noExtraCross_smallRow`)**:
For EVERY `3 ≤ P`, EVERY exterior `W` (ZERO `Sat`!), and EVERY
`O : BalancedOffsetOrbit 5 P 5 1 2 E V W B f` satisfying `NoExtraCross O`,
**`WeightedSD.SmallRow 5 E V`** holds unconditionally via the 9-vector asymmetric 3-block shift! -/
theorem q5_r2_noExtraCross_smallRow {P : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 5 P 5 1 2 E V W B f)
    (free : QFree E V 5) (small : SmallerSmallRow 5 V.card)
    (hno : NoExtraCross O) :
    WeightedSD.SmallRow 5 E V := by
  by_contra hbad
  have hP := O.hP
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  have hz_pos := strict_positive_of_proper_smallRow (small.induced free) z hz_nn hz_strict
  let w := BalancedOffsetOrbit.symWeight 5 P W f z
  have hw_pos : ∀ v ∈ V, 0 < w v := O.symWeight_pos hz_pos
  have hw_sym : ∀ t < P, ∀ i < 5, w (f t i) = w (f 0 i) := fun t ht i hi => O.symWeight_petal_eq z ht hi
  have hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row 5 E V w v := O.symWeight_strict hz_strict
  set x0 : ℚ := w (f 0 0)
  set x1 : ℚ := w (f 0 1)
  set x2 : ℚ := w (f 0 2)
  set x3 : ℚ := w (f 0 3)
  set x4 : ℚ := w (f 0 4)
  have hx0 : 0 < x0 := hw_pos _ (O.f_mem_V (show 0 < P by omega) (by omega))
  have hx1 : 0 < x1 := hw_pos _ (O.f_mem_V (show 0 < P by omega) (by omega))
  have hx2 : 0 < x2 := hw_pos _ (O.f_mem_V (show 0 < P by omega) (by omega))
  have hx3 : 0 < x3 := hw_pos _ (O.f_mem_V (show 0 < P by omega) (by omega))
  have hx4 : 0 < x4 := hw_pos _ (O.f_mem_V (show 0 < P by omega) (by omega))
  have tryVec : ∀ v0 v1 v2 v3 v4 : ℚ,
      (-2 * x0 ≤ v0 ∧ v0 ≤ x0) → (-2 * x1 ≤ v1 ∧ v1 ≤ x1) → (-2 * x2 ≤ v2 ∧ v2 ≤ x2) →
      (-2 * x3 ≤ v3 ∧ v3 ≤ x3) → (-2 * x4 ≤ v4 ∧ v4 ≤ x4) →
      ((v0 = x0 ∨ v0 = -2 * x0) ∨ (v1 = x1 ∨ v1 = -2 * x1) ∨ (v2 = x2 ∨ v2 = -2 * x2) ∨
       (v3 = x3 ∨ v3 = -2 * x3) ∨ (v4 = x4 ∨ v4 = -2 * x4)) →
      (v0 < x0 → v0 + 5 * v1 ≤ 0) → (-2 * x0 < v0 → 0 ≤ v0 + 5 * v1) →
      (v1 < x1 → v1 + 5 * v2 ≤ 0) → (-2 * x1 < v1 → 0 ≤ v1 + 5 * v2) →
      (v2 < x2 → v2 + 5 * v3 - 5 * v0 ≤ 0) → (-2 * x2 < v2 → 0 ≤ v2 + 5 * v3 - 5 * v0) →
      (v3 < x3 → v3 + 5 * v4 ≤ 0) → (-2 * x3 < v3 → 0 ≤ v3 + 5 * v4) →
      (v4 < x4 → v4 - 5 * v2 ≤ 0) → (-2 * x4 < v4 → 0 ≤ v4 - 5 * v2) → False := by
    intro v0 v1 v2 v3 v4 b0 b1 b2 b3 b4 hti l0 g0 l1 g1 l2 g2 l3 g3 l4 g4
    obtain ⟨s0, s1, s2, s3, s4⟩ := shiftL_q5_r2_eval v0 v1 v2 v3 v4
    refine contra_of_threeBlockShift_box O (by omega) hno free small hw_pos hw_sym hw_strict
      (vec5 v0 v1 v2 v3 v4) ?_ ?_ ?_ ?_
    · intro i hi
      rcases nat_lt_five_cases hi with rfl | rfl | rfl | rfl | rfl
      · change -2 * x0 ≤ v0 ∧ v0 ≤ x0; exact b0
      · change -2 * x1 ≤ v1 ∧ v1 ≤ x1; exact b1
      · change -2 * x2 ≤ v2 ∧ v2 ≤ x2; exact b2
      · change -2 * x3 ≤ v3 ∧ v3 ≤ x3; exact b3
      · change -2 * x4 ≤ v4 ∧ v4 ≤ x4; exact b4
    · rcases hti with h | h | h | h | h
      · exact ⟨0, by omega, h⟩
      · exact ⟨1, by omega, h⟩
      · exact ⟨2, by omega, h⟩
      · exact ⟨3, by omega, h⟩
      · exact ⟨4, by omega, h⟩
    · intro i hi hlt
      rcases nat_lt_five_cases hi with rfl | rfl | rfl | rfl | rfl
      · rw [s0]; exact l0 hlt
      · rw [s1]; exact l1 hlt
      · rw [s2]; exact l2 hlt
      · rw [s3]; exact l3 hlt
      · rw [s4]; exact l4 hlt
    · intro i hi hgt
      rcases nat_lt_five_cases hi with rfl | rfl | rfl | rfl | rfl
      · rw [s0]; exact g0 hgt
      · rw [s1]; exact g1 hgt
      · rw [s2]; exact g2 hgt
      · rw [s3]; exact g3 hgt
      · rw [s4]; exact g4 hgt
  -- Feasibility kills for all 9 explicit vectors:
  have hV1 : ¬(25 * x0 ≤ 124 * x1 ∧ 5 * x0 ≤ 248 * x2 ∧ 125 * x0 ≤ 124 * x3 ∧ 25 * x0 ≤ 248 * x4) := by
    rintro ⟨c1, c2, c3, c4⟩
    exact tryVec x0 ((25 / 124 : ℚ) * x0) (-(5 / 124 : ℚ) * x0) ((125 / 124 : ℚ) * x0) (-(25 / 124 : ℚ) * x0)
      (by constructor <;> linarith) (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (Or.inl (Or.inl rfl))
      (fun h => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun _ => by linarith)
  have hV2 : ¬(5 * x1 ≤ 2 * x0 ∧ 25 * x1 ≤ 124 * x2 ∧ 625 * x1 ≤ 248 * x3 ∧ 125 * x1 ≤ 124 * x4) := by
    rintro ⟨c0, c2, c3, c4⟩
    exact tryVec (-5 * x1) x1 ((25 / 124 : ℚ) * x1) (-(625 / 124 : ℚ) * x1) ((125 / 124 : ℚ) * x1)
      (by constructor <;> linarith) (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (Or.inr (Or.inl (Or.inl rfl)))
      (fun _ => by linarith) (fun _ => by linarith)
      (fun h => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun _ => by linarith)
  have hV3 : ¬(125 * x3 ≤ 124 * x0 ∧ 25 * x3 ≤ 248 * x1 ∧ 5 * x3 ≤ 124 * x2 ∧ 25 * x3 ≤ 124 * x4) := by
    rintro ⟨c0, c1, c2, c4⟩
    exact tryVec ((125 / 124 : ℚ) * x3) (-(25 / 124 : ℚ) * x3) ((5 / 124 : ℚ) * x3) x3 ((25 / 124 : ℚ) * x3)
      (by constructor <;> linarith) (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl rfl)))))
      (fun _ => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun _ => by linarith)
      (fun h => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun _ => by linarith)
  have hV4 : ¬(625 * x4 ≤ 248 * x0 ∧ 125 * x4 ≤ 124 * x1 ∧ 25 * x4 ≤ 248 * x2 ∧ 5 * x4 ≤ 2 * x3) := by
    rintro ⟨c0, c1, c2, c3⟩
    exact tryVec (-(625 / 124 : ℚ) * x4) ((125 / 124 : ℚ) * x4) (-(25 / 124 : ℚ) * x4) (-5 * x4) x4
      (by constructor <;> linarith) (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (fun _ => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun _ => by linarith)
      (fun h => by linarith) (fun _ => by linarith)
  have hV5 : ¬(5 * x2 ≤ 2 * x1 ∧ 10 * (x3 - x0) ≤ x2) := by
    rintro ⟨c1, c2⟩
    exact tryVec (-2 * x0) (-2 * x1) x2 (-2 * x3) (-2 * x4)
      (by constructor <;> linarith) (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (Or.inl (Or.inr rfl))
      (fun _ => by linarith) (fun h => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
      (fun h => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
  have hV6 : ¬(5 * (x0 - x3) ≤ x2 ∧ 5 * x2 ≤ x4) := by
    rintro ⟨c2, c4⟩
    exact tryVec (-2 * x0) (-2 * x1) (-2 * x2) (-2 * x3) (-2 * x4)
      (by constructor <;> linarith) (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (Or.inl (Or.inr rfl))
      (fun _ => by linarith) (fun h => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
  have hV7 : ¬(5 * (x0 - x3) ≤ x2 ∧ 5 * x4 ≤ 2 * x3) := by
    rintro ⟨c2, c3⟩
    exact tryVec (-2 * x0) (-2 * x1) (-2 * x2) (-2 * x3) x4
      (by constructor <;> linarith) (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (Or.inl (Or.inr rfl))
      (fun _ => by linarith) (fun h => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
      (fun h => by linarith) (fun _ => by linarith)
  have hV8 : ¬(5 * x1 ≤ 2 * x0 ∧ 10 * (x3 - x0) ≤ x2) := by
    rintro ⟨c0, c2⟩
    exact tryVec (-2 * x0) x1 x2 (-2 * x3) (-2 * x4)
      (by constructor <;> linarith) (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (Or.inl (Or.inr rfl))
      (fun _ => by linarith) (fun h => by linarith)
      (fun h => by linarith) (fun _ => by linarith)
      (fun h => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
  have hV9 : ¬(25 * (x3 - x0) ≤ x1 ∧ 25 * (x0 - x3) ≤ x4 ∧ 10 * (x3 - x0) ≤ x2 ∧ 5 * (x0 - x3) ≤ x2) := by
    rintro ⟨c1, c4, c2a, c2b⟩
    exact tryVec (-2 * x0) (-2 * x1) (10 * (x3 - x0)) (-2 * x3) (-2 * x4)
      (by constructor <;> linarith) (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (Or.inl (Or.inr rfl))
      (fun _ => by linarith) (fun h => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
      (fun _ => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
      (fun _ => by linarith) (fun h => by linarith)
  -- The 18-line pure `linarith` closure of all cases!
  by_cases hA : 10 * (x3 - x0) ≤ x2
  · by_cases hB : 5 * (x0 - x3) ≤ x2
    · -- Case A: both `10(x3 - x0) ≤ x2` and `5(x0 - x3) ≤ x2`
      have h5 : 2 * x1 < 5 * x2 := by by_contra h; exact hV5 ⟨by linarith, hA⟩
      have h8 : 2 * x0 < 5 * x1 := by by_contra h; exact hV8 ⟨by linarith, hA⟩
      have h6 : x4 < 5 * x2 := by by_contra h; exact hV6 ⟨hB, by linarith⟩
      have h7 : 2 * x3 < 5 * x4 := by by_contra h; exact hV7 ⟨hB, by linarith⟩
      by_cases h9a : 25 * (x3 - x0) ≤ x1
      · have h9b : x4 < 25 * (x0 - x3) := by by_contra h; exact hV9 ⟨h9a, by linarith, hA, hB⟩
        exact hV3 ⟨by linarith, by linarith, by linarith, by linarith⟩
      · exact hV1 ⟨by linarith, by linarith, by linarith, by linarith⟩
    · -- Case C: `x2 < 5(x0 - x3)`
      have h5 : 2 * x1 < 5 * x2 := by by_contra h; exact hV5 ⟨by linarith, by linarith⟩
      have h8 : 2 * x0 < 5 * x1 := by by_contra h; exact hV8 ⟨by linarith, by linarith⟩
      have hc4 : 124 * x4 < 25 * x3 := by
        by_contra h
        exact hV3 ⟨by linarith, by linarith, by linarith, by linarith⟩
      exact hV4 ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- Case B: `x2 < 10(x3 - x0)`
    have h6 : x4 < 5 * x2 := by by_contra h; exact hV6 ⟨by linarith, by linarith⟩
    have h7 : 2 * x3 < 5 * x4 := by by_contra h; exact hV7 ⟨by linarith, by linarith⟩
    have hc1 : 124 * x1 < 25 * x0 := by
      by_contra h
      exact hV1 ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact hV2 ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Section 3: Tight-Regular Exterior `k`-Fold Cover & `C_4^k`-Stability Cut Contradiction -/

/-- **General-Gap Exterior `k`-Fold Cover Lemma**:
On every `QFree q`, `s`-out-regular carrier with `V.card ≤ q * (s - 1) + g` (`2 ≤ q`, `2 ≤ s`,
`g ≤ q`, `∀ t < s, NoHost q t`), every subset `X ⊆ V` with `g ≤ X.card < V.card` has an
**EXTERIOR** vertex `v ∈ V \ X` satisfying `X.card + (q + 1 - g) ≤ q * (outN D X v).card`!
Covers BOTH Factor 3a (`g = 2`, `X.card + q - 1 ≤ q * |N^+(v) ∩ X|`) AND Factor 2
`MissedParent` (`3 ≤ g ≤ q`, e.g., `|V| = 3 * s` at `q = 3` giving `X.card + 1 ≤ 3 * |N^+(v) ∩ X|`)! -/
theorem exterior_k_fold_cover_of_gap {q s g : ℕ} {D : CH.Digraph} {V X : Finset ℕ}
    (_hq : 2 ≤ q) (hs : 2 ≤ s) (_hg : g ≤ q) (free : QFree D V q) (reg : OutEq s D V)
    (hcard : V.card ≤ q * (s - 1) + g) (lower : ∀ t, t < s → NoHost q t)
    (hXV : X ⊆ V) (hXg : g ≤ X.card) (hXlt : X.card < V.card) :
    ∃ v ∈ V \ X, X.card + q + 1 - g ≤ q * (outN D X v).card := by
  set Y := V \ X
  have hYcard : Y.card + X.card = V.card := card_sdiff_add_card_eq_card hXV
  have hYne : Y.Nonempty := card_pos.mp (by omega)
  obtain ⟨v, hvY, hv_max⟩ := Finset.exists_max_image Y (fun u => (outN D X u).card) hYne
  set c := (outN D X v).card
  refine ⟨v, hvY, ?_⟩
  change X.card + q + 1 - g ≤ q * c
  by_cases hcs : s ≤ c
  · have hqs : q * (s - 1) + q = q * s := by
      cases s with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    have hqc : q * s ≤ q * c := Nat.mul_le_mul_left q hcs
    omega
  · have hout_Y : ∀ u ∈ Y, s - c ≤ (outN D Y u).card := by
      intro u huY
      have huV : u ∈ V := (mem_sdiff.mp huY).1
      have hdisj : Disjoint (outN D Y u) (outN D X u) := by
        rw [disjoint_left]
        intro w hwY hwX
        exact (mem_sdiff.mp (mem_outN.mp hwY).1).2 (mem_outN.mp hwX).1
      have hunion : outN D Y u ∪ outN D X u = outN D V u := by
        ext w
        simp only [mem_union, mem_outN, Y, mem_sdiff]
        constructor
        · rintro (⟨⟨hwV, _⟩, huw⟩ | ⟨hwX, huw⟩)
          · exact ⟨hwV, huw⟩
          · exact ⟨hXV hwX, huw⟩
        · rintro ⟨hwV, huw⟩
          by_cases hwX : w ∈ X
          · exact Or.inr ⟨hwX, huw⟩
          · exact Or.inl ⟨⟨hwV, hwX⟩, huw⟩
      have hsum : (outN D Y u).card + (outN D X u).card = s := by
        rw [← card_union_of_disjoint hdisj, hunion, reg u huV]
      have hle : (outN D X u).card ≤ c := hv_max u huY
      omega
    have hfreeY : QFree D Y q := free.mono_set sdiff_subset
    by_cases hc0 : c = 0
    · exfalso
      have hge : ∀ u ∈ Y, s - 1 ≤ (outN D Y u).card := fun u huY => by
        have h := hout_Y u huY; omega
      exact lower (s - 1) (by omega) D Y hYne (by omega : Y.card ≤ q * (s - 1)) hfreeY hge
    · by_contra hnot
      have hsplit : q * (s - 1) = q * (s - c) + q * (c - 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      have hq1 : q * (c - 1) + q = q * c := by
        cases hc : c with
        | zero => exact absurd hc hc0
        | succ m => simp [Nat.mul_succ]
      have htot : q * (s - 1) + q = q * (s - c) + q * c := by linarith only [hsplit, hq1]
      have hnot_lt : q * c < X.card + q + 1 - g := Nat.lt_of_not_le hnot
      have hnot' : q * c + g < X.card + q + 1 := by omega
      have hsum_le : Y.card + X.card + q ≤ q * (s - c) + q * c + g := by
        linarith only [hYcard, hcard, htot]
      have hYle : Y.card ≤ q * (s - c) := by omega
      exact lower (s - c) (by omega) D Y hYne hYle hfreeY hout_Y

/-- **Exterior `k`-Fold Cover Lemma**:
Tight-regular (`g = 2`) specialization of `exterior_k_fold_cover_of_gap`:
every subset `X ⊆ V` with `2 ≤ X.card < V.card` has an **EXTERIOR** vertex `v ∈ V \ X`
satisfying `X.card + q - 1 ≤ q * (outN D X v).card`! -/
theorem exterior_k_fold_cover {q s : ℕ} {D : CH.Digraph} {V X : Finset ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (hcard : V.card = q * (s - 1) + 2) (lower : ∀ t, t < s → NoHost q t)
    (hXV : X ⊆ V) (hX2 : 2 ≤ X.card) (hXlt : X.card < V.card) :
    ∃ v ∈ V \ X, X.card + q - 1 ≤ q * (outN D X v).card := by
  obtain ⟨v, hv, hbound⟩ :=
    exterior_k_fold_cover_of_gap hq hs hq free reg hcard.le lower hXV hX2 hXlt
  exact ⟨v, hv, by omega⟩

/-- **`q = 3` `C_4^k`-Stability Cut Floor**:
On any tight-regular `q = 3` host (`V.card = 3 * (s - 1) + 2`) partitioned as `V = Y ∪ X`
(`Y = V \ X`) with `3 * e(Y, Y) ≤ |Y|^2`, necessarily `(X.card + 1) * Y.card ≤ 3 * e(Y, X)`! -/
theorem c4_stability_exterior_cut_lower {s : ℕ} {D : CH.Digraph} {V X : Finset ℕ}
    (hs : 1 ≤ s) (reg : OutEq s D V) (hcard : V.card = 3 * (s - 1) + 2) (hXV : X ⊆ V)
    (hYY : 3 * ∑ u ∈ V \ X, (outN D (V \ X) u).card ≤ (V \ X).card * (V \ X).card) :
    (X.card + 1) * (V \ X).card ≤ 3 * ∑ u ∈ V \ X, (outN D X u).card := by
  set Y := V \ X
  have hYcard : Y.card + X.card = V.card := card_sdiff_add_card_eq_card hXV
  have hsum : (∑ u ∈ Y, (outN D Y u).card) + (∑ u ∈ Y, (outN D X u).card) = Y.card * s := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ u ∈ Y, (outN D Y u).card + (outN D X u).card = s := by
      intro u huY
      have huV : u ∈ V := (mem_sdiff.mp huY).1
      have hdisj : Disjoint (outN D Y u) (outN D X u) := by
        rw [disjoint_left]
        intro w hwY hwX
        exact (mem_sdiff.mp (mem_outN.mp hwY).1).2 (mem_outN.mp hwX).1
      have hunion : outN D Y u ∪ outN D X u = outN D V u := by
        ext w
        simp only [mem_union, mem_outN, Y, mem_sdiff]
        constructor
        · rintro (⟨⟨hwV, _⟩, huw⟩ | ⟨hwX, huw⟩)
          · exact ⟨hwV, huw⟩
          · exact ⟨hXV hwX, huw⟩
        · rintro ⟨hwV, huw⟩
          by_cases hwX : w ∈ X
          · exact Or.inr ⟨hwX, huw⟩
          · exact Or.inl ⟨⟨hwV, hwX⟩, huw⟩
      rw [← card_union_of_disjoint hdisj, hunion, reg u huV]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
  have h3s : 3 * s = Y.card + X.card + 1 := by omega
  have hmul : 3 * (Y.card * s) = Y.card * Y.card + (X.card + 1) * Y.card := by
    have h1 : 3 * (Y.card * s) = Y.card * (3 * s) := by ring
    rw [h1, h3s]; ring
  omega

/-- **`q = 3` `C_4^k`-Stability Cut Contradiction**:
No tight-regular `q = 3` host (`V.card = 3 * (s - 1) + 2`) partitioned as `V = Y ∪ X`
(`Y.Nonempty`) can simultaneously satisfy `3 * e(Y, Y) ≤ |Y|^2` and `4 * e(Y, X) ≤ |X| * |Y|`! -/
theorem c4_stability_exterior_cut_contra {s : ℕ} {D : CH.Digraph} {V X : Finset ℕ}
    (hs : 1 ≤ s) (reg : OutEq s D V) (hcard : V.card = 3 * (s - 1) + 2) (hXV : X ⊆ V)
    (hYne : (V \ X).Nonempty)
    (hYY : 3 * ∑ u ∈ V \ X, (outN D (V \ X) u).card ≤ (V \ X).card * (V \ X).card)
    (hYX : 4 * ∑ u ∈ V \ X, (outN D X u).card ≤ X.card * (V \ X).card) : False := by
  have hlo := c4_stability_exterior_cut_lower hs reg hcard hXV hYY
  have hYpos : 0 < (V \ X).card := card_pos.mpr hYne
  nlinarith only [hlo, hYX, hYpos]

/-! ### Axiom Audits -/

ch_catalog_axioms threeBlockShift_row_diff
ch_catalog_axioms contra_of_threeBlockShift_box
ch_catalog_axioms q5_r2_noExtraCross_smallRow
ch_catalog_axioms exterior_k_fold_cover_of_gap
ch_catalog_axioms exterior_k_fold_cover
ch_catalog_axioms c4_stability_exterior_cut_lower
ch_catalog_axioms c4_stability_exterior_cut_contra

end LeanCH.BR.Closure.ThreeBlockShiftAndExteriorCoverClosure
