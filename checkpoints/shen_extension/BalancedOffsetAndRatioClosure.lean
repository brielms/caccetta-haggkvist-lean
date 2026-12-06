import checkpoints.shen_extension.AllOddQPetalAndOffsetOrbitClosure
import checkpoints.shen_extension.CatalogRuleRegistration

/-!
# Balanced Offset Orbit Book Proof (`q ≡ 3 (mod 4)`) & Universal `m = 2` Ratio/Annihilation Laws
# (`BalancedOffsetAndRatioClosure.lean`, Module #36)

Zero-`sorry`, zero-`native_decide`, zero-matrix-inversion, `autoImplicit = false` Lean 4.35.0
formalization of two algebraic closure theorems for balanced offset orbits and two-layer flowers:

1. **Theorem 1A ("Proof From The Book", `all_q3mod4_k1_noExtraCross_smallRow`)**:
   For EVERY `q ≡ 3 (mod 4)` (`3 ≤ q`), `k = 1`, `m = q`, `r₀ = (q - 1) / 2`, EVERY `3 ≤ P`,
   and EVERY `O : BalancedOffsetOrbit q P q 1 r₀ E V W B f` satisfying `NoExtraCross O`
   (ALL `W`, ZERO `Sat`!), an explicit 3-case rational shift vector `v` anchored at
   `c* = argmin (w (f 0 c) / u c)` gives a 2-block zero-sum primal shift deleting the single
   vertex `f 0 c*`, unconditionally proving **`WeightedSD.SmallRow q E V`**!
   Directly generalizes Module #24's `q3_offset_no_shortcut_smallRow` to the infinite family
   `q = 4t + 3, k = 1, r₀ = 2t + 1`!
2. **Theorem 2 (Universal All-`2 ≤ q`, All-`2 ≤ P`, All-`W` `m = 2` Single-Vertex Ratio Law &
   `q^2 + 1 ≤ P` Annihilation)**:
   On EVERY `TwoLayerFlower q P E V W a b` (`2 ≤ q, 2 ≤ P`, arbitrary `W`, ZERO `Sat`):
   - `all_q_m2_single_vertex_ratio_bounds`: `((P : ℚ) - 1) * w (a 0) < (q : ℚ) * w (b 0)` and
     `w (b 0) < (q : ℚ) * w (a 0)` on every `S_P`-symmetric strict witness (`6`-line deletions
     on `V.erase (a (P - 1))` and `V.erase (b (P - 1))`).
   - `all_q_m2_period_le_q_sq`: whenever **`q ^ 2 + 1 ≤ P`**, **`WeightedSD.SmallRow q E V`**
     holds unconditionally for ALL `2 ≤ q`, ALL `W`!
   - `all_q_m2_dual_ratio_bounds`: exact transpose via graph reversal (`F.reverse`).
   - `q3_m2_reverse_reach_disjoint`: at `q = 3`, `inN E W (a 0)` is disjoint from the 2-ball
     of layer `L_0 = {a t | t < P}` (and symmetrically `inN E W (b 0)` from the 2-ball of `L_1`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.BalancedOffsetAndRatioClosure

open Finset BRq2 BRq3 BR45 WeightedSD AllOddQPetalAndOffsetOrbitClosure
open scoped Classical

private lemma ite_eq_left {α : Type*} {p : Prop} [Decidable p] (hp : p) {a b : α} :
    (if p then a else b) = a := by simp only [hp, ↓reduceIte]

private lemma ite_eq_right {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) {a b : α} :
    (if p then a else b) = b := by simp only [hp, ↓reduceIte]

/-! ### Section 0: Shared Single-Vertex Erasure Helper -/

private theorem smallRow_erase_zero_contra {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    {x₀ : ℕ} (hx₀V : x₀ ∈ V) (hV2 : 2 ≤ V.card)
    {w' : ℕ → ℚ} (hzero : w' x₀ = 0)
    (hnn : ∀ v ∈ V.erase x₀, 0 ≤ w' v)
    (hstrict : ∀ v ∈ V.erase x₀, mass V w' < WeightedSD.row q E V w' v) : False := by
  let S := V.erase x₀
  have hSV : S ⊆ V := erase_subset x₀ V
  have hSneV : S ≠ V := erase_ne_self.mpr hx₀V
  have hScard : S.card = V.card - 1 := card_erase_of_mem hx₀V
  have hSne : S.Nonempty := card_pos.mp (by omega)
  have hmass : mass S w' = mass V w' := by
    have h := add_sum_erase V w' hx₀V
    rw [hzero, zero_add] at h
    exact h
  have hout : ∀ u ∈ S, outW E S w' u = outW E V w' u := by
    intro u _
    have h := add_sum_erase V (fun v => if E u v = true then w' v else 0) hx₀V
    have hx0 : (if E u x₀ = true then w' x₀ else 0) = 0 := by rw [hzero]; split_ifs <;> rfl
    rw [hx0, zero_add] at h
    exact h
  have hsr : SmallRow q E S := small.induced free S hSV hSneV
  refine hsr.no_strict hSne w' hnn fun u hu => ?_
  rw [hmass, WeightedSD.row, hout u hu]
  exact hstrict u hu

/-! ### Section 1: Theorem 1A — "Proof From The Book" for ALL `q ≡ 3 (mod 4)`, `k = 1`, `r₀ = (q - 1) / 2` -/

/-- No extra cross-petal arcs beyond the two structural bridge arcs `(r₀ + k - 1) → 0` and
`(m - 1) → r₀`. (When `r₀ = 1`, this is equivalent to `E (f 0 (m - 1)) (f 1 0) = false`!) -/
def NoExtraCross {q P m k r₀ : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (_ : BalancedOffsetOrbit q P m k r₀ E V W B f) : Prop :=
  ∀ i < m, ∀ j < m, E (f 0 i) (f 1 j) = true →
    (i = r₀ + k - 1 ∧ j = 0) ∨ (i = m - 1 ∧ j = r₀)

/-- General 2-block zero-sum primal shift `-d` on `B 0`, `+d` on `B 1`, `0` elsewhere. -/
noncomputable def twoBlockShift (m : ℕ) (f : ℕ → ℕ → ℕ) (d : ℕ → ℚ) (v : ℕ) : ℚ :=
  (∑ c ∈ range m, if v = f 1 c then d c else 0) -
  (∑ c ∈ range m, if v = f 0 c then d c else 0)

/-- The `P`-independent linear shift operator `(L d)_i` on `0 ≤ i < m`. -/
def shiftL (q m k r₀ : ℕ) (d : ℕ → ℚ) (i : ℕ) : ℚ :=
  d i + (if i + 1 < m then (q : ℚ) * d (i + 1) else 0) -
    (if i = r₀ + k - 1 then (q : ℚ) * d 0 else 0) -
    (if i = m - 1 then (q : ℚ) * d r₀ else 0)

private theorem twoBlockShift_eval {q P m k r₀ : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit q P m k r₀ E V W B f) (d : ℕ → ℚ) :
    (∀ i < m, twoBlockShift m f d (f 0 i) = -d i) ∧
    (∀ i < m, twoBlockShift m f d (f 1 i) = d i) ∧
    (∀ t < P, 2 ≤ t → ∀ i < m, twoBlockShift m f d (f t i) = 0) ∧
    (∀ u ∈ W, twoBlockShift m f d u = 0) := by
  have hP := O.hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold twoBlockShift
    have h1 : ∑ c ∈ range m, (if f 0 i = f 1 c then d c else 0) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have hne : f 0 i ≠ f 1 c := fun h => by
          have := (O.f_inj (by omega) (by omega) hi (mem_range.mp hc) h).1; omega
        simp [hne]
    have h0 : ∑ c ∈ range m, (if f 0 i = f 0 c then d c else 0) = d i := by
      have hcongr : ∑ c ∈ range m, (if f 0 i = f 0 c then d c else 0) =
          ∑ c ∈ range m, (if i = c then d c else 0) :=
        Finset.sum_congr rfl fun c hc => by
          by_cases hic : i = c
          · subst hic; simp
          · have hne : f 0 i ≠ f 0 c := fun h => hic (O.f_inj (by omega) (by omega) hi (mem_range.mp hc) h).2
            simp [hic, hne]
      rw [hcongr, Finset.sum_ite_eq]; simp [hi]
    rw [h1, h0, zero_sub]
  · intro i hi
    unfold twoBlockShift
    have h1 : ∑ c ∈ range m, (if f 1 i = f 1 c then d c else 0) = d i := by
      have hcongr : ∑ c ∈ range m, (if f 1 i = f 1 c then d c else 0) =
          ∑ c ∈ range m, (if i = c then d c else 0) :=
        Finset.sum_congr rfl fun c hc => by
          by_cases hic : i = c
          · subst hic; simp
          · have hne : f 1 i ≠ f 1 c := fun h => hic (O.f_inj (by omega) (by omega) hi (mem_range.mp hc) h).2
            simp [hic, hne]
      rw [hcongr, Finset.sum_ite_eq]; simp [hi]
    have h0 : ∑ c ∈ range m, (if f 1 i = f 0 c then d c else 0) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have hne : f 1 i ≠ f 0 c := fun h => by
          have := (O.f_inj (by omega) (by omega) hi (mem_range.mp hc) h).1; omega
        simp [hne]
    rw [h1, h0, sub_zero]
  · intro t ht ht2 i hi
    unfold twoBlockShift
    have h1 : ∑ c ∈ range m, (if f t i = f 1 c then d c else 0) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have hne : f t i ≠ f 1 c := fun h => by
          have := (O.f_inj ht (by omega) hi (mem_range.mp hc) h).1; omega
        simp [hne]
    have h0 : ∑ c ∈ range m, (if f t i = f 0 c then d c else 0) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have hne : f t i ≠ f 0 c := fun h => by
          have := (O.f_inj ht (by omega) hi (mem_range.mp hc) h).1; omega
        simp [hne]
    rw [h1, h0, sub_self]
  · intro u huW
    unfold twoBlockShift
    have h1 : ∑ c ∈ range m, (if u = f 1 c then d c else 0) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have hne : u ≠ f 1 c := fun h => O.f_not_W (by omega) (mem_range.mp hc) (h ▸ huW)
        simp [hne]
    have h0 : ∑ c ∈ range m, (if u = f 0 c then d c else 0) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have hne : u ≠ f 0 c := fun h => O.f_not_W (by omega) (mem_range.mp hc) (h ▸ huW)
        simp [hne]
    rw [h1, h0, sub_self]

private theorem sum_V_twoBlockShift {q P m k r₀ : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit q P m k r₀ E V W B f) (d : ℕ → ℚ)
    (g : ℕ → ℚ → ℚ) (hg0 : ∀ v, g v 0 = 0) :
    ∑ v ∈ V, g v (twoBlockShift m f d v) =
      ∑ i ∈ range m, (g (f 1 i) (d i) + g (f 0 i) (-d i)) := by
  have hP := O.hP
  obtain ⟨h0, h1, hge2, hW⟩ := twoBlockShift_eval O d
  rw [O.sum_V_split]
  have hsumW : ∑ w ∈ W, g w (twoBlockShift m f d w) = 0 :=
    Finset.sum_eq_zero fun w hw => by rw [hW w hw, hg0]
  rw [hsumW, add_zero]
  have h0mem : 0 ∈ range P := mem_range.mpr (by omega)
  have h1mem : 1 ∈ (range P).erase 0 := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  rw [← add_sum_erase _ _ h0mem, ← add_sum_erase _ _ h1mem]
  have hrest : ∑ t ∈ ((range P).erase 0).erase 1,
      ∑ i ∈ range m, g (f t i) (twoBlockShift m f d (f t i)) = 0 := by
    refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun i hi => ?_
    have ht1 : t ≠ 1 := (mem_erase.mp ht).1
    have ht0 : t ≠ 0 := (mem_erase.mp (mem_erase.mp ht).2).1
    have htP : t < P := mem_range.mp (mem_erase.mp (mem_erase.mp ht).2).2
    rw [hge2 t htP (by omega) i (mem_range.mp hi), hg0]
  rw [hrest, add_zero, Finset.sum_add_distrib]
  have hS0 : ∑ i ∈ range m, g (f 0 i) (twoBlockShift m f d (f 0 i)) =
      ∑ i ∈ range m, g (f 0 i) (-d i) :=
    Finset.sum_congr rfl fun i hi => by rw [h0 i (mem_range.mp hi)]
  have hS1 : ∑ i ∈ range m, g (f 1 i) (twoBlockShift m f d (f 1 i)) =
      ∑ i ∈ range m, g (f 1 i) (d i) :=
    Finset.sum_congr rfl fun i hi => by rw [h1 i (mem_range.mp hi)]
  rw [hS0, hS1, add_comm]

/-- Exact row-sum shift identity for `twoBlockShift` under `NoExtraCross O` (ALL `q, P, m, k, r₀`, ALL `W`!). -/
theorem twoBlockShift_row_diff {q P m k r₀ : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit q P m k r₀ E V W B f) (hr0 : 1 ≤ r₀) (hno : NoExtraCross O)
    (w d : ℕ → ℚ) :
    let w' : ℕ → ℚ := fun v => w v + twoBlockShift m f d v
    mass V w' = mass V w ∧
    (∀ u ∈ W, WeightedSD.row q E V w' u = WeightedSD.row q E V w u) ∧
    (∀ t < P, 2 ≤ t → ∀ i < m, WeightedSD.row q E V w' (f t i) = WeightedSD.row q E V w (f t i)) ∧
    (∀ i < m, WeightedSD.row q E V w' (f 1 i) = WeightedSD.row q E V w (f 1 i) + shiftL q m k r₀ d i) ∧
    (∀ i < m, WeightedSD.row q E V w' (f 0 i) = WeightedSD.row q E V w (f 0 i) - shiftL q m k r₀ d i) := by
  intro w'
  have hP := O.hP
  have hm2 := O.hm_ge_two
  have hr0m := O.hr0_lt_m
  have hLm := O.hL_lt_m
  obtain ⟨h0, h1, hge2, hW⟩ := twoBlockShift_eval O d
  have hrow_add : ∀ u, WeightedSD.row q E V w' u =
      WeightedSD.row q E V w u + twoBlockShift m f d u +
        (q : ℚ) * ∑ v ∈ V, if E u v = true then twoBlockShift m f d v else 0 := by
    intro u
    unfold WeightedSD.row outW
    dsimp only [w']
    have hsplit : ∑ v ∈ V, (if E u v = true then w v + twoBlockShift m f d v else 0) =
        (∑ v ∈ V, if E u v = true then w v else 0) +
        (∑ v ∈ V, if E u v = true then twoBlockShift m f d v else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hsplit]; ring
  have hout_sum : ∀ u, ∑ v ∈ V, (if E u v = true then twoBlockShift m f d v else 0) =
      ∑ j ∈ range m, ((if E u (f 1 j) = true then d j else 0) -
        (if E u (f 0 j) = true then d j else 0)) := by
    intro u
    have hs := sum_V_twoBlockShift O d (fun v x => if E u v = true then x else 0) (fun v => by split_ifs <;> rfl)
    rw [hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1e : E u (f 1 j) = true <;> by_cases h0e : E u (f 0 j) = true <;> simp [h1e, h0e]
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
    have h0r : (0 : ℕ) ≠ r₀ := by omega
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold mass
    dsimp only [w']
    rw [Finset.sum_add_distrib]
    have hzero : ∑ v ∈ V, twoBlockShift m f d v = 0 := by
      have hs := sum_V_twoBlockShift O d (fun _ x => x) (fun _ => rfl)
      rw [hs]; exact Finset.sum_eq_zero fun i _ => by ring
    rw [hzero, add_zero]
  · intro u huW
    rw [hrow_add u, hW u huW, hout_sum u]
    have hzero : ∑ j ∈ range m, ((if E u (f 1 j) = true then d j else 0) -
        (if E u (f 0 j) = true then d j else 0)) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [O.inW 1 (by omega) j (mem_range.mp hj) u huW]; ring
    rw [hzero]; ring
  · intro t ht ht2 i hi
    rw [hrow_add (f t i), hge2 t ht ht2 i hi, hout_sum (f t i)]
    have hzero : ∑ j ∈ range m, ((if E (f t i) (f 1 j) = true then d j else 0) -
        (if E (f t i) (f 0 j) = true then d j else 0)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [O.cross_sym t ht 1 (by omega) (by omega) i hi j (mem_range.mp hj),
          O.cross_sym t ht 0 (by omega) (by omega) i hi j (mem_range.mp hj)]; ring
    rw [hzero]; ring
  · intro i hi
    rw [hrow_add (f 1 i), h1 i hi, hout_sum (f 1 i), Finset.sum_sub_distrib,
      hsame_sum 1 (by omega) i hi, hcross_sum 1 (by omega) 0 (by omega) (by omega) i hi]
    unfold shiftL
    split_ifs <;> ring
  · intro i hi
    rw [hrow_add (f 0 i), h0 i hi, hout_sum (f 0 i), Finset.sum_sub_distrib,
      hcross_sum 0 (by omega) 1 (by omega) (by omega) i hi, hsame_sum 0 (by omega) i hi]
    unfold shiftL
    split_ifs <;> ring

private def uScale (q r₀ i : ℕ) : ℚ :=
  if i ≤ r₀ then (q : ℚ) ^ (r₀ - i) else (q : ℚ) ^ (q - i)

private def bookVec (q r₀ c : ℕ) (i : ℕ) : ℚ :=
  if c = r₀ then
    if i ≤ r₀ then (-1 : ℚ) ^ (r₀ - i) * (q : ℚ) ^ (r₀ - i)
    else (-1 : ℚ) ^ (2 * r₀ - i) * (q : ℚ) ^ (q - i)
  else if c < r₀ then
    let vr : ℚ := (-1 : ℚ) ^ c * (q : ℚ) ^ (c + 1)
    if i ≤ c then (-1 : ℚ) ^ (c - i) * (q : ℚ) ^ (c - i) * (1 + (q : ℚ) ^ (r₀ + 1))
    else if i ≤ r₀ then (-1 : ℚ) ^ (r₀ - i) * (q : ℚ) ^ (r₀ - i) * vr
    else (-1 : ℚ) ^ (2 * r₀ - i) * (q : ℚ) ^ (q - i) * vr
  else
    let b := c - (r₀ + 1)
    let vr : ℚ := (-1 : ℚ) ^ (b + 1) * (q : ℚ) ^ (b + 1)
    if i ≤ r₀ then (-1 : ℚ) ^ (r₀ - i) * (q : ℚ) ^ (r₀ - i) * vr
    else if i ≤ c then (-1 : ℚ) ^ (c - i) * (q : ℚ) ^ (c - i) * (1 + (q : ℚ) ^ (r₀ + 1))
    else (-1 : ℚ) ^ (2 * r₀ - i) * (q : ℚ) ^ (q - i) * vr

private theorem bookVec_props {q r₀ c : ℕ} (hq : 3 ≤ q) (hodd : Odd r₀)
    (hm : 2 * r₀ + 1 = q) (hc : c < q) :
    0 < bookVec q r₀ c c ∧
    0 < shiftL q q 1 r₀ (bookVec q r₀ c) c ∧
    (∀ i < q, i ≠ c → shiftL q q 1 r₀ (bookVec q r₀ c) i = 0) ∧
    (∀ i < q, |bookVec q r₀ c i| * uScale q r₀ c ≤ bookVec q r₀ c c * uScale q r₀ i) := by
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have h1q : (0 : ℚ) < 1 + (q : ℚ) ^ (r₀ + 1) := by positivity
  have hneg1_r0 : (-1 : ℚ) ^ r₀ = -1 := Odd.neg_one_pow hodd
  have hneg1_r0m1 : (-1 : ℚ) ^ (r₀ - 1) = 1 := by
    obtain ⟨t, rfl⟩ := hodd
    simp [show 2 * t + 1 - 1 = 2 * t by omega, pow_mul]
  have hr0_pos : 1 ≤ r₀ := by obtain ⟨t, rfl⟩ := hodd; omega
  have hL_eq : r₀ + 1 - 1 = r₀ := by omega
  have hm1_eq : q - 1 = 2 * r₀ := by omega
  have habs_m1 : ∀ n : ℕ, |(-1 : ℚ) ^ n| = 1 := fun n => by rw [abs_pow, abs_neg, abs_one, one_pow]
  have habs_m1q : ∀ n : ℕ, |(-1 : ℚ) ^ n * (q : ℚ) ^ n| = (q : ℚ) ^ n := fun n => by
    rw [abs_mul, habs_m1, one_mul, abs_of_pos (pow_pos hqpos n)]
  have hcancel : ∀ a b : ℕ, a = b + 1 →
      (-1 : ℚ) ^ a * (q : ℚ) ^ a + (q : ℚ) * ((-1 : ℚ) ^ b * (q : ℚ) ^ b) = 0 := by
    intro a b hab; subst hab; rw [pow_succ', pow_succ']; ring
  by_cases hcr : c = r₀
  · subst c
    have hvc : bookVec q r₀ r₀ r₀ = 1 := by simp [bookVec]
    have hshift : ∀ i < q, shiftL q q 1 r₀ (bookVec q r₀ r₀) i =
        if i = r₀ then 1 + 2 * (q : ℚ) ^ (r₀ + 1) else 0 := by
      intro i hi
      unfold shiftL; rw [hL_eq, hm1_eq]
      by_cases hi_lt : i < r₀
      · simp only [bookVec, ↓reduceIte, show i + 1 < q by omega, show i ≠ r₀ by omega,
          show i ≠ 2 * r₀ by omega, show i ≤ r₀ by omega, show i + 1 ≤ r₀ by omega, sub_zero]
        exact hcancel (r₀ - i) (r₀ - (i + 1)) (by omega)
      · by_cases hi_eq : i = r₀
        · subst i
          simp only [bookVec, ↓reduceIte, show r₀ + 1 < q by omega, show r₀ ≠ 2 * r₀ by omega,
            le_rfl, show ¬(r₀ + 1 ≤ r₀) by omega, Nat.zero_le, sub_zero, Nat.sub_self, pow_zero,
            show 2 * r₀ - (r₀ + 1) = r₀ - 1 by omega, show q - (r₀ + 1) = r₀ by omega, hneg1_r0m1,
            hneg1_r0, one_mul, Nat.sub_zero]
          rw [pow_succ']; ring
        · by_cases hi_top : i = 2 * r₀
          · subst i
            simp only [bookVec, ↓reduceIte, show ¬(2 * r₀ + 1 < q) by omega,
              show 2 * r₀ ≠ r₀ by omega, show ¬(2 * r₀ ≤ r₀) by omega, le_rfl,
              Nat.sub_self, pow_zero, one_mul, show q - 2 * r₀ = 1 by omega, pow_one, add_zero, sub_zero]
            ring
          · simp only [bookVec, ↓reduceIte, show i + 1 < q by omega, show i ≠ r₀ by omega,
              show i ≠ 2 * r₀ by omega, show ¬(i ≤ r₀) by omega, show ¬(i + 1 ≤ r₀) by omega, sub_zero]
            rw [show 2 * r₀ - i = (2 * r₀ - (i + 1)) + 1 by omega,
              show q - i = (q - (i + 1)) + 1 by omega, pow_succ', pow_succ']; ring
    refine ⟨by rw [hvc]; norm_num, by rw [hshift r₀ (by omega)]; simp; positivity,
      fun i hi hne => by rw [hshift i hi]; simp only [hne, ↓reduceIte], fun i _ => ?_⟩
    rw [hvc, one_mul]
    unfold bookVec uScale
    simp only [↓reduceIte, le_rfl, Nat.sub_self, pow_zero, mul_one]
    split_ifs with h
    · rw [habs_m1q]
    · rw [abs_mul, habs_m1, one_mul, abs_of_pos (pow_pos hqpos _)]
  · by_cases hclt : c < r₀
    · set vr : ℚ := (-1 : ℚ) ^ c * (q : ℚ) ^ (c + 1)
      have hvc : bookVec q r₀ c c = 1 + (q : ℚ) ^ (r₀ + 1) := by simp [bookVec, hcr, hclt]
      have hv_eval : ∀ i, bookVec q r₀ c i =
          if i ≤ c then (-1 : ℚ) ^ (c - i) * (q : ℚ) ^ (c - i) * (1 + (q : ℚ) ^ (r₀ + 1))
          else if i ≤ r₀ then (-1 : ℚ) ^ (r₀ - i) * (q : ℚ) ^ (r₀ - i) * vr
          else (-1 : ℚ) ^ (2 * r₀ - i) * (q : ℚ) ^ (q - i) * vr := fun i => by
        simp [bookVec, hcr, hclt, vr]
      have hshift : ∀ i < q, shiftL q q 1 r₀ (bookVec q r₀ c) i =
          if i = c then 1 + 2 * (q : ℚ) ^ (r₀ + 1) else 0 := by
        intro i hi
        unfold shiftL; rw [hL_eq, hm1_eq]
        by_cases h1 : i < c
        · simp only [show i + 1 < q by omega, show i ≠ r₀ by omega, show i ≠ 2 * r₀ by omega,
            show i ≠ c by omega, ↓reduceIte, hv_eval i, hv_eval (i + 1),
            show i ≤ c by omega, show i + 1 ≤ c by omega, sub_zero]
          have hc0 := hcancel (c - i) (c - (i + 1)) (by omega)
          linear_combination (1 + (q : ℚ) ^ (r₀ + 1)) * hc0
        · by_cases h2 : i = c
          · subst i
            simp only [show c + 1 < q by omega, hcr, show c ≠ 2 * r₀ by omega, ↓reduceIte,
              hv_eval c, hv_eval (c + 1), le_rfl, show ¬(c + 1 ≤ c) by omega, show c + 1 ≤ r₀ by omega,
              Nat.sub_self, pow_zero, one_mul, sub_zero]
            have hsign : (-1 : ℚ) ^ (r₀ - (c + 1)) * (-1 : ℚ) ^ c = 1 := by
              rw [← pow_add, show r₀ - (c + 1) + c = r₀ - 1 by omega, hneg1_r0m1]
            have hqpow : (q : ℚ) * ((q : ℚ) ^ (r₀ - (c + 1)) * (q : ℚ) ^ (c + 1)) = (q : ℚ) ^ (r₀ + 1) := by
              rw [← pow_add, show r₀ - (c + 1) + (c + 1) = r₀ by omega, ← pow_succ']
            calc (1 + (q : ℚ) ^ (r₀ + 1)) + (q : ℚ) * ((-1 : ℚ) ^ (r₀ - (c + 1)) * (q : ℚ) ^ (r₀ - (c + 1)) * vr)
                = (1 + (q : ℚ) ^ (r₀ + 1)) + ((-1 : ℚ) ^ (r₀ - (c + 1)) * (-1 : ℚ) ^ c) *
                    ((q : ℚ) * ((q : ℚ) ^ (r₀ - (c + 1)) * (q : ℚ) ^ (c + 1))) := by dsimp [vr]; ring
              _ = 1 + 2 * (q : ℚ) ^ (r₀ + 1) := by rw [hsign, hqpow]; ring
          · by_cases h3 : i < r₀
            · simp only [show i + 1 < q by omega, show i ≠ r₀ by omega, show i ≠ 2 * r₀ by omega,
                show i ≠ c by omega, ↓reduceIte, hv_eval i, hv_eval (i + 1),
                show ¬(i ≤ c) by omega, show ¬(i + 1 ≤ c) by omega, show i ≤ r₀ by omega,
                show i + 1 ≤ r₀ by omega, sub_zero]
              have hc0 := hcancel (r₀ - i) (r₀ - (i + 1)) (by omega)
              linear_combination vr * hc0
            · by_cases h4 : i = r₀
              · subst i
                simp only [show r₀ + 1 < q by omega, show r₀ ≠ 2 * r₀ by omega, show r₀ ≠ c by omega,
                  ↓reduceIte, hv_eval r₀, hv_eval (r₀ + 1), hv_eval 0,
                  show ¬(r₀ ≤ c) by omega, show ¬(r₀ + 1 ≤ c) by omega, le_rfl,
                  show ¬(r₀ + 1 ≤ r₀) by omega, Nat.zero_le, Nat.sub_self, Nat.sub_zero,
                  pow_zero, one_mul, sub_zero, show 2 * r₀ - (r₀ + 1) = r₀ - 1 by omega,
                  show q - (r₀ + 1) = r₀ by omega, hneg1_r0m1]
                dsimp only [vr]
                rw [pow_succ' (q : ℚ) r₀, pow_succ' (q : ℚ) c]; ring
              · by_cases h5 : i = 2 * r₀
                · subst i
                  simp only [show ¬(2 * r₀ + 1 < q) by omega, show 2 * r₀ ≠ r₀ by omega,
                    show 2 * r₀ ≠ c by omega, ↓reduceIte, hv_eval (2 * r₀), hv_eval r₀,
                    show ¬(2 * r₀ ≤ c) by omega, show ¬(2 * r₀ ≤ r₀) by omega,
                    show ¬(r₀ ≤ c) by omega, le_rfl, Nat.sub_self, pow_zero, one_mul,
                    show q - 2 * r₀ = 1 by omega, pow_one, add_zero, sub_zero]; ring
                · simp only [show i + 1 < q by omega, show i ≠ r₀ by omega, show i ≠ 2 * r₀ by omega,
                    show i ≠ c by omega, ↓reduceIte, hv_eval i, hv_eval (i + 1),
                    show ¬(i ≤ c) by omega, show ¬(i + 1 ≤ c) by omega,
                    show ¬(i ≤ r₀) by omega, show ¬(i + 1 ≤ r₀) by omega, sub_zero]
                  rw [show 2 * r₀ - i = (2 * r₀ - (i + 1)) + 1 by omega,
                    show q - i = (q - (i + 1)) + 1 by omega, pow_succ', pow_succ']; ring
      refine ⟨by rw [hvc]; exact h1q, by rw [hshift c hc]; simp; positivity,
        fun i hi hne => by rw [hshift i hi]; simp only [hne, ↓reduceIte], fun i hi => ?_⟩
      rw [hvc, hv_eval i]
      have huc : uScale q r₀ c = (q : ℚ) ^ (r₀ - c) := by simp [uScale, hclt.le]
      have habs_vr : |vr| = (q : ℚ) ^ (c + 1) := by
        dsimp [vr]; rw [abs_mul, habs_m1, one_mul, abs_of_pos (pow_pos hqpos _)]
      rw [huc]
      by_cases hic : i ≤ c
      · have hui : uScale q r₀ i = (q : ℚ) ^ (r₀ - i) := by simp [uScale, show i ≤ r₀ by omega]
        simp only [hic, ↓reduceIte, hui]
        rw [abs_mul, habs_m1q, abs_of_pos h1q]
        have hpow : (q : ℚ) ^ (c - i) * (q : ℚ) ^ (r₀ - c) = (q : ℚ) ^ (r₀ - i) := by
          rw [← pow_add, show c - i + (r₀ - c) = r₀ - i by omega]
        exact le_of_eq (by linear_combination (1 + (q : ℚ) ^ (r₀ + 1)) * hpow)
      · by_cases hir : i ≤ r₀
        · have hui : uScale q r₀ i = (q : ℚ) ^ (r₀ - i) := by simp [uScale, hir]
          simp only [hic, hir, ↓reduceIte, hui]
          rw [abs_mul, habs_m1q, habs_vr]
          have hpow : (q : ℚ) ^ (c + 1) * (q : ℚ) ^ (r₀ - c) = (q : ℚ) ^ (r₀ + 1) := by
            rw [← pow_add, show c + 1 + (r₀ - c) = r₀ + 1 by omega]
          have hnn : (0 : ℚ) ≤ (q : ℚ) ^ (r₀ - i) := pow_nonneg hqpos.le _
          nlinarith only [hpow, hnn]
        · have hui : uScale q r₀ i = (q : ℚ) ^ (q - i) := by simp [uScale, hir]
          simp only [hic, hir, ↓reduceIte, hui]
          rw [abs_mul, abs_mul, habs_m1, one_mul, abs_of_pos (pow_pos hqpos _), habs_vr]
          have hpow : (q : ℚ) ^ (c + 1) * (q : ℚ) ^ (r₀ - c) = (q : ℚ) ^ (r₀ + 1) := by
            rw [← pow_add, show c + 1 + (r₀ - c) = r₀ + 1 by omega]
          have hnn : (0 : ℚ) ≤ (q : ℚ) ^ (q - i) := pow_nonneg hqpos.le _
          nlinarith only [hpow, hnn]
    · -- Case 3: `r₀ < c < q`
      have hrc : r₀ < c := by omega
      set b := c - (r₀ + 1)
      set vr : ℚ := (-1 : ℚ) ^ (b + 1) * (q : ℚ) ^ (b + 1)
      have hvc : bookVec q r₀ c c = 1 + (q : ℚ) ^ (r₀ + 1) := by
        simp [bookVec, hcr, hclt, show ¬(c ≤ r₀) by omega]
      have hv_eval : ∀ i, bookVec q r₀ c i =
          if i ≤ r₀ then (-1 : ℚ) ^ (r₀ - i) * (q : ℚ) ^ (r₀ - i) * vr
          else if i ≤ c then (-1 : ℚ) ^ (c - i) * (q : ℚ) ^ (c - i) * (1 + (q : ℚ) ^ (r₀ + 1))
          else (-1 : ℚ) ^ (2 * r₀ - i) * (q : ℚ) ^ (q - i) * vr := fun i => by
        simp [bookVec, hcr, hclt, b, vr]
      have hshift : ∀ i < q, shiftL q q 1 r₀ (bookVec q r₀ c) i =
          if i = c then 1 + 2 * (q : ℚ) ^ (r₀ + 1) else 0 := by
        intro i hi
        unfold shiftL; rw [hL_eq, hm1_eq]
        by_cases h1 : i < r₀
        · simp only [show i + 1 < q by omega, show i ≠ r₀ by omega, show i ≠ 2 * r₀ by omega,
            show i ≠ c by omega, ↓reduceIte, hv_eval i, hv_eval (i + 1),
            show i ≤ r₀ by omega, show i + 1 ≤ r₀ by omega, sub_zero]
          have hc0 := hcancel (r₀ - i) (r₀ - (i + 1)) (by omega)
          linear_combination vr * hc0
        · by_cases h2 : i = r₀
          · subst i
            simp only [show r₀ + 1 < q by omega, show r₀ ≠ 2 * r₀ by omega, show r₀ ≠ c by omega,
              ↓reduceIte, hv_eval r₀, hv_eval (r₀ + 1), hv_eval 0,
              le_rfl, show ¬(r₀ + 1 ≤ r₀) by omega, show r₀ + 1 ≤ c by omega, Nat.zero_le,
              Nat.sub_self, Nat.sub_zero, pow_zero, one_mul, sub_zero, hneg1_r0]
            have hcb : c - (r₀ + 1) = b := rfl
            rw [hcb]
            dsimp only [vr]
            rw [pow_succ' (-1 : ℚ) b, pow_succ' (q : ℚ) b, pow_succ' (q : ℚ) r₀]; ring
          · by_cases h3 : i < c
            · simp only [show i + 1 < q by omega, show i ≠ r₀ by omega, show i ≠ 2 * r₀ by omega,
                show i ≠ c by omega, ↓reduceIte, hv_eval i, hv_eval (i + 1),
                show ¬(i ≤ r₀) by omega, show ¬(i + 1 ≤ r₀) by omega, show i ≤ c by omega,
                show i + 1 ≤ c by omega, sub_zero]
              have hc0 := hcancel (c - i) (c - (i + 1)) (by omega)
              linear_combination (1 + (q : ℚ) ^ (r₀ + 1)) * hc0
            · by_cases h4 : i = c
              · subst i
                by_cases htop : c = 2 * r₀
                · subst c
                  simp only [show ¬(2 * r₀ + 1 < q) by omega, show 2 * r₀ ≠ r₀ by omega,
                    ↓reduceIte, hv_eval (2 * r₀), hv_eval r₀,
                    show ¬(2 * r₀ ≤ r₀) by omega, le_rfl, Nat.sub_self, pow_zero,
                    one_mul, add_zero, sub_zero]
                  have hb1 : b + 1 = r₀ := by omega
                  dsimp only [vr]
                  rw [hb1, hneg1_r0, pow_succ' (q : ℚ) r₀]; ring
                · simp only [show c + 1 < q by omega, hcr, htop, ↓reduceIte,
                    hv_eval c, hv_eval (c + 1), show ¬(c ≤ r₀) by omega, show ¬(c + 1 ≤ r₀) by omega,
                    le_rfl, show ¬(c + 1 ≤ c) by omega, Nat.sub_self, pow_zero, one_mul, sub_zero]
                  have hsign : (-1 : ℚ) ^ (2 * r₀ - (c + 1)) * (-1 : ℚ) ^ (b + 1) = 1 := by
                    rw [← pow_add, show 2 * r₀ - (c + 1) + (b + 1) = r₀ - 1 by omega, hneg1_r0m1]
                  have hqpow : (q : ℚ) * ((q : ℚ) ^ (q - (c + 1)) * (q : ℚ) ^ (b + 1)) = (q : ℚ) ^ (r₀ + 1) := by
                    rw [← pow_add, show q - (c + 1) + (b + 1) = r₀ by omega, ← pow_succ']
                  calc (1 + (q : ℚ) ^ (r₀ + 1)) + (q : ℚ) * ((-1 : ℚ) ^ (2 * r₀ - (c + 1)) * (q : ℚ) ^ (q - (c + 1)) * vr)
                      = (1 + (q : ℚ) ^ (r₀ + 1)) + ((-1 : ℚ) ^ (2 * r₀ - (c + 1)) * (-1 : ℚ) ^ (b + 1)) *
                          ((q : ℚ) * ((q : ℚ) ^ (q - (c + 1)) * (q : ℚ) ^ (b + 1))) := by dsimp [vr]; ring
                    _ = 1 + 2 * (q : ℚ) ^ (r₀ + 1) := by rw [hsign, hqpow]; ring
              · by_cases h5 : i = 2 * r₀
                · subst i
                  simp only [show ¬(2 * r₀ + 1 < q) by omega, show 2 * r₀ ≠ r₀ by omega,
                    show 2 * r₀ ≠ c by omega, ↓reduceIte, hv_eval (2 * r₀), hv_eval r₀,
                    show ¬(2 * r₀ ≤ r₀) by omega, show ¬(2 * r₀ ≤ c) by omega, le_rfl,
                    Nat.sub_self, pow_zero, one_mul, show q - 2 * r₀ = 1 by omega,
                    pow_one, add_zero, sub_zero]; ring
                · simp only [show i + 1 < q by omega, show i ≠ r₀ by omega, show i ≠ 2 * r₀ by omega,
                    show i ≠ c by omega, ↓reduceIte, hv_eval i, hv_eval (i + 1),
                    show ¬(i ≤ r₀) by omega, show ¬(i + 1 ≤ r₀) by omega,
                    show ¬(i ≤ c) by omega, show ¬(i + 1 ≤ c) by omega, sub_zero]
                  rw [show 2 * r₀ - i = (2 * r₀ - (i + 1)) + 1 by omega,
                    show q - i = (q - (i + 1)) + 1 by omega, pow_succ', pow_succ']; ring
      refine ⟨by rw [hvc]; exact h1q, by rw [hshift c hc]; simp; positivity,
        fun i hi hne => by rw [hshift i hi]; simp only [hne, ↓reduceIte], fun i hi => ?_⟩
      rw [hvc, hv_eval i]
      have huc : uScale q r₀ c = (q : ℚ) ^ (q - c) := by simp [uScale, show ¬(c ≤ r₀) by omega]
      have habs_vr : |vr| = (q : ℚ) ^ (b + 1) := by
        dsimp [vr]; rw [abs_mul, habs_m1, one_mul, abs_of_pos (pow_pos hqpos _)]
      rw [huc]
      by_cases hir : i ≤ r₀
      · have hui : uScale q r₀ i = (q : ℚ) ^ (r₀ - i) := by simp [uScale, hir]
        simp only [hir, ↓reduceIte, hui]
        rw [abs_mul, habs_m1q, habs_vr]
        have hpow : (q : ℚ) ^ (b + 1) * (q : ℚ) ^ (q - c) = (q : ℚ) ^ (r₀ + 1) := by
          rw [← pow_add, show b + 1 + (q - c) = r₀ + 1 by omega]
        have hnn : (0 : ℚ) ≤ (q : ℚ) ^ (r₀ - i) := pow_nonneg hqpos.le _
        nlinarith only [hpow, hnn]
      · by_cases hic : i ≤ c
        · have hui : uScale q r₀ i = (q : ℚ) ^ (q - i) := by simp [uScale, hir]
          simp only [hir, hic, ↓reduceIte, hui]
          rw [abs_mul, habs_m1q, abs_of_pos h1q]
          have hpow : (q : ℚ) ^ (c - i) * (q : ℚ) ^ (q - c) = (q : ℚ) ^ (q - i) := by
            rw [← pow_add, show c - i + (q - c) = q - i by omega]
          exact le_of_eq (by linear_combination (1 + (q : ℚ) ^ (r₀ + 1)) * hpow)
        · have hui : uScale q r₀ i = (q : ℚ) ^ (q - i) := by simp [uScale, hir]
          simp only [hir, hic, ↓reduceIte, hui]
          rw [abs_mul, abs_mul, habs_m1, one_mul, abs_of_pos (pow_pos hqpos _), habs_vr]
          have hpow : (q : ℚ) ^ (b + 1) * (q : ℚ) ^ (q - c) = (q : ℚ) ^ (r₀ + 1) := by
            rw [← pow_add, show b + 1 + (q - c) = r₀ + 1 by omega]
          have hnn : (0 : ℚ) ≤ (q : ℚ) ^ (q - i) := pow_nonneg hqpos.le _
          nlinarith only [hpow, hnn]

/-- **CROWN JEWEL THEOREM 1A ("Proof From The Book" — Infinite Family `q ≡ 3 (mod 4)`):**
For EVERY `q ≡ 3 (mod 4)` (`3 ≤ q`), `k = 1`, `m = q`, `r₀ = (q - 1) / 2`, EVERY `3 ≤ P`,
EVERY exterior `W` (ZERO `Sat`!), and EVERY `O : BalancedOffsetOrbit q P q 1 r₀ E V W B f`
satisfying `NoExtraCross O`, **`WeightedSD.SmallRow q E V`** holds unconditionally! -/
theorem all_q3mod4_k1_noExtraCross_smallRow {q P r₀ : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit q P q 1 r₀ E V W B f)
    (hmod : q % 4 = 3) (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (hno : NoExtraCross O) :
    WeightedSD.SmallRow q E V := by
  by_contra hbad
  have hq := O.hq
  have hP := O.hP
  have h2r : 2 * r₀ + 1 = q := O.hrk
  have hodd : Odd r₀ := ⟨r₀ / 2, by omega⟩
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  have hz_pos := strict_positive_of_proper_smallRow (small.induced free) z hz_nn hz_strict
  let w := BalancedOffsetOrbit.symWeight q P W f z
  have hw_pos : ∀ v ∈ V, 0 < w v := O.symWeight_pos hz_pos
  have hw_sym : ∀ t < P, ∀ i < q, w (f t i) = w (f 0 i) := fun t ht i hi => O.symWeight_petal_eq z ht hi
  have hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v := O.symWeight_strict hz_strict
  have hV2 : 2 ≤ V.card := by
    have hcard := O.card_V
    have hPq : 9 ≤ P * q := Nat.mul_le_mul hP hq
    omega
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have hu_pos : ∀ i, 0 < uScale q r₀ i := fun i => by unfold uScale; split_ifs <;> positivity
  obtain ⟨c, hc_mem, hc_min⟩ :=
    Finset.exists_min_image (range q) (fun i => w (f 0 i) / uScale q r₀ i) ⟨0, mem_range.mpr (by omega)⟩
  have hc : c < q := mem_range.mp hc_mem
  obtain ⟨hvc_pos, hLc_pos, hLi_zero, hdom⟩ := bookVec_props hq hodd h2r hc
  let lam : ℚ := w (f 0 c) / bookVec q r₀ c c
  have hlam_pos : 0 < lam := div_pos (hw_pos (f 0 c) (O.f_mem_V (by omega) hc)) hvc_pos
  let d : ℕ → ℚ := fun i => lam * bookVec q r₀ c i
  let w' : ℕ → ℚ := fun v => w v + twoBlockShift q f d v
  have hdc : d c = w (f 0 c) := by dsimp [d, lam]; field_simp [hvc_pos.ne']
  have hd_abs : ∀ i < q, |d i| ≤ w (f 0 i) := by
    intro i hi
    have hmin_i : w (f 0 c) / uScale q r₀ c ≤ w (f 0 i) / uScale q r₀ i := hc_min i (mem_range.mpr hi)
    have h1 : w (f 0 c) * uScale q r₀ i ≤ w (f 0 i) * uScale q r₀ c :=
      (div_le_div_iff₀ (hu_pos c) (hu_pos i)).mp hmin_i
    have h2 := hdom i hi
    have h3 : |d i| * (bookVec q r₀ c c * uScale q r₀ c) ≤ w (f 0 i) * (bookVec q r₀ c c * uScale q r₀ c) := by
      have habs : |d i| = lam * |bookVec q r₀ c i| := by dsimp [d]; rw [abs_mul, abs_of_pos hlam_pos]
      have hmul : |d i| * bookVec q r₀ c c = w (f 0 c) * |bookVec q r₀ c i| := by
        rw [habs]; dsimp [lam]; field_simp [hvc_pos.ne']
      calc |d i| * (bookVec q r₀ c c * uScale q r₀ c)
          = w (f 0 c) * (|bookVec q r₀ c i| * uScale q r₀ c) := by linear_combination uScale q r₀ c * hmul
        _ ≤ w (f 0 c) * (bookVec q r₀ c c * uScale q r₀ i) :=
            mul_le_mul_of_nonneg_left h2 (hw_pos _ (O.f_mem_V (by omega) hc)).le
        _ = bookVec q r₀ c c * (w (f 0 c) * uScale q r₀ i) := by ring
        _ ≤ bookVec q r₀ c c * (w (f 0 i) * uScale q r₀ c) := mul_le_mul_of_nonneg_left h1 hvc_pos.le
        _ = w (f 0 i) * (bookVec q r₀ c c * uScale q r₀ c) := by ring
    exact le_of_mul_le_mul_right h3 (mul_pos hvc_pos (hu_pos c))
  have hshiftL_lin : ∀ i, shiftL q q 1 r₀ d i = lam * shiftL q q 1 r₀ (bookVec q r₀ c) i := fun i => by
    unfold shiftL; dsimp [d]; split_ifs <;> ring
  obtain ⟨hmass, hrowW, hrowGe2, hrow1, hrow0⟩ := twoBlockShift_row_diff O (by omega) hno w d
  obtain ⟨hev0, hev1, hevGe2, hevW⟩ := twoBlockShift_eval O d
  refine smallRow_erase_zero_contra free small (O.f_mem_V (show 0 < P by omega) hc) hV2 (w' := w') ?_ ?_ ?_
  · dsimp only [w']; rw [hev0 c hc, hdc]; ring
  · intro v hv
    have hvV := (mem_erase.mp hv).2
    rcases O.mem_V_cases hvV with ⟨t, ht, i, hi, rfl⟩ | hvW
    · dsimp only [w']
      by_cases ht0 : t = 0
      · subst ht0; rw [hev0 i hi]
        have hle := (abs_le.mp (hd_abs i hi)).2; linarith only [hle]
      · by_cases ht1 : t = 1
        · subst ht1; rw [hev1 i hi, hw_sym 1 (by omega) i hi]
          have hle := (abs_le.mp (hd_abs i hi)).1; linarith only [hle]
        · rw [hevGe2 t ht (by omega) i hi, add_zero]; exact (hw_pos _ hvV).le
    · dsimp only [w']; rw [hevW v hvW, add_zero]; exact (hw_pos _ hvV).le
  · intro v hv
    have hne := (mem_erase.mp hv).1
    have hvV := (mem_erase.mp hv).2
    rw [hmass]
    rcases O.mem_V_cases hvV with ⟨t, ht, i, hi, rfl⟩ | hvW
    · by_cases ht0 : t = 0
      · subst ht0
        have hic : i ≠ c := fun h => hne (by rw [h])
        rw [hrow0 i hi, hshiftL_lin i, hLi_zero i hi hic, mul_zero, sub_zero]
        exact hw_strict _ hvV
      · by_cases ht1 : t = 1
        · subst ht1
          rw [hrow1 i hi, hshiftL_lin i]
          by_cases hic : i = c
          · subst hic
            have hpos : 0 < lam * shiftL q q 1 r₀ (bookVec q r₀ i) i := mul_pos hlam_pos hLc_pos
            linarith only [hw_strict _ hvV, hpos]
          · rw [hLi_zero i hi hic, mul_zero, add_zero]; exact hw_strict _ hvV
        · rw [hrowGe2 t ht (by omega) i hi]; exact hw_strict _ hvV
    · rw [hrowW v hvW]; exact hw_strict _ hvV

/-! ### Section 2: Theorem 2 — Universal All-`2 ≤ q`, All-`2 ≤ P`, All-`W` `m = 2` Ratio Law & `q^2 + 1 ≤ P` Annihilation -/

/-- A `2`-layer periodic petal flower (`m = 2`, blocks `{a t, b t}` for `t < P`, arbitrary `W`,
ALL `2 ≤ q`, ALL `2 ≤ P`, ZERO `Sat`). -/
structure TwoLayerFlower (q P : ℕ) (E : CH.Digraph) (V W : Finset ℕ) (a b : ℕ → ℕ) : Prop where
  hq : 2 ≤ q
  hP : 2 ≤ P
  a_inj : ∀ s < P, ∀ t < P, a s = a t → s = t
  b_inj : ∀ s < P, ∀ t < P, b s = b t → s = t
  disj_ab : ∀ s < P, ∀ t < P, a s ≠ b t
  a_not_W : ∀ t < P, a t ∉ W
  b_not_W : ∀ t < P, b t ∉ W
  cover : (range P).image a ∪ (range P).image b ∪ W = V
  edge_ab : ∀ t < P, E (a t) (b t) = true
  no_a_a : ∀ s < P, ∀ t < P, E (a s) (a t) = false
  no_a_b_ne : ∀ s < P, ∀ t < P, s ≠ t → E (a s) (b t) = false
  edge_ba : ∀ s < P, ∀ t < P, s ≠ t → E (b s) (a t) = true
  no_b_a_same : ∀ t < P, E (b t) (a t) = false
  no_b_b : ∀ s < P, ∀ t < P, E (b s) (b t) = false
  outW_a : ∀ t < P, ∀ u ∈ W, E (a t) u = E (a 0) u
  outW_b : ∀ t < P, ∀ u ∈ W, E (b t) u = E (b 0) u
  inW_a : ∀ t < P, ∀ u ∈ W, E u (a t) = E u (a 0)
  inW_b : ∀ t < P, ∀ u ∈ W, E u (b t) = E u (b 0)

namespace TwoLayerFlower

variable {q P : ℕ} {E : CH.Digraph} {V W : Finset ℕ} {a b : ℕ → ℕ}

lemma a_mem_V (F : TwoLayerFlower q P E V W a b) {t : ℕ} (ht : t < P) : a t ∈ V := by
  rw [← F.cover]; exact mem_union_left W (mem_union_left _ (mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩))

lemma b_mem_V (F : TwoLayerFlower q P E V W a b) {t : ℕ} (ht : t < P) : b t ∈ V := by
  rw [← F.cover]; exact mem_union_left W (mem_union_right _ (mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩))

lemma W_sub_V (F : TwoLayerFlower q P E V W a b) : W ⊆ V := by
  rw [← F.cover]; exact subset_union_right

lemma card_V (F : TwoLayerFlower q P E V W a b) : V.card = 2 * P + W.card := by
  have hd_ab : Disjoint ((range P).image a) ((range P).image b) := by
    rw [disjoint_left]; intro x hx1 hx2
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx1
    obtain ⟨t, ht, hst⟩ := mem_image.mp hx2
    exact F.disj_ab s (mem_range.mp hs) t (mem_range.mp ht) hst.symm
  have hd_W : Disjoint ((range P).image a ∪ (range P).image b) W := by
    rw [disjoint_left]; intro x hx hxW
    rcases mem_union.mp hx with hxa | hxb
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hxa; exact F.a_not_W t (mem_range.mp ht) hxW
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hxb; exact F.b_not_W t (mem_range.mp ht) hxW
  rw [← F.cover, card_union_of_disjoint hd_W, card_union_of_disjoint hd_ab,
    card_image_of_injOn (fun s hs t ht h => F.a_inj s (mem_range.mp hs) t (mem_range.mp ht) h),
    card_image_of_injOn (fun s hs t ht h => F.b_inj s (mem_range.mp hs) t (mem_range.mp ht) h),
    card_range]; omega

lemma sum_V_split (F : TwoLayerFlower q P E V W a b) {α : Type*} [AddCommMonoid α] (φ : ℕ → α) :
    ∑ v ∈ V, φ v = (∑ t ∈ range P, φ (a t)) + (∑ t ∈ range P, φ (b t)) + ∑ u ∈ W, φ u := by
  have hd_ab : Disjoint ((range P).image a) ((range P).image b) := by
    rw [disjoint_left]; intro x hx1 hx2
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx1
    obtain ⟨t, ht, hst⟩ := mem_image.mp hx2
    exact F.disj_ab s (mem_range.mp hs) t (mem_range.mp ht) hst.symm
  have hd_W : Disjoint ((range P).image a ∪ (range P).image b) W := by
    rw [disjoint_left]; intro x hx hxW
    rcases mem_union.mp hx with hxa | hxb
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hxa; exact F.a_not_W t (mem_range.mp ht) hxW
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hxb; exact F.b_not_W t (mem_range.mp ht) hxW
  rw [← F.cover, Finset.sum_union hd_W, Finset.sum_union hd_ab,
    Finset.sum_image (fun s hs t ht h => F.a_inj s (mem_range.mp hs) t (mem_range.mp ht) h),
    Finset.sum_image (fun s hs t ht h => F.b_inj s (mem_range.mp hs) t (mem_range.mp ht) h)]

lemma mem_V_cases (F : TwoLayerFlower q P E V W a b) {v : ℕ} (hv : v ∈ V) :
    (∃ t < P, v = a t) ∨ (∃ t < P, v = b t) ∨ v ∈ W := by
  rw [← F.cover] at hv
  rcases mem_union.mp hv with hab | hW
  · rcases mem_union.mp hab with ha | hb
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp ha; exact Or.inl ⟨t, mem_range.mp ht, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hb; exact Or.inr (Or.inl ⟨t, mem_range.mp ht, rfl⟩)
  · exact Or.inr (Or.inr hW)

/-- Exact graph-reversal duality (`E ↦ E^rev`, `a ↔ b`). -/
theorem reverse (F : TwoLayerFlower q P E V W a b) :
    TwoLayerFlower q P (fun u v => E v u) V W b a where
  hq := F.hq
  hP := F.hP
  a_inj := F.b_inj
  b_inj := F.a_inj
  disj_ab := fun s hs t ht h => F.disj_ab t ht s hs h.symm
  a_not_W := F.b_not_W
  b_not_W := F.a_not_W
  cover := by rw [union_comm ((range P).image b) ((range P).image a)]; exact F.cover
  edge_ab := fun t ht => F.edge_ab t ht
  no_a_a := fun s hs t ht => F.no_b_b t ht s hs
  no_a_b_ne := fun s hs t ht hne => F.no_a_b_ne t ht s hs hne.symm
  edge_ba := fun s hs t ht hne => F.edge_ba t ht s hs hne.symm
  no_b_a_same := fun t ht => F.no_b_a_same t ht
  no_b_b := fun s hs t ht => F.no_a_a t ht s hs
  outW_a := F.inW_b
  outW_b := F.inW_a
  inW_a := F.outW_b
  inW_b := F.outW_a

/-- Average any witness `z` over the `P` petals to produce a petal-symmetric witness. -/
noncomputable def symWeight (P : ℕ) (a b : ℕ → ℕ) (z : ℕ → ℚ) (v : ℕ) : ℚ :=
  if ∃ t < P, v = a t then (∑ t ∈ range P, z (a t)) / (P : ℚ)
  else if ∃ t < P, v = b t then (∑ t ∈ range P, z (b t)) / (P : ℚ)
  else z v

lemma symWeight_eval (F : TwoLayerFlower q P E V W a b) (z : ℕ → ℚ) :
    (∀ t < P, symWeight P a b z (a t) = (∑ s ∈ range P, z (a s)) / (P : ℚ)) ∧
    (∀ t < P, symWeight P a b z (b t) = (∑ s ∈ range P, z (b s)) / (P : ℚ)) ∧
    (∀ u ∈ W, symWeight P a b z u = z u) := by
  refine ⟨fun t ht => by simp [symWeight, show ∃ s < P, a t = a s from ⟨t, ht, rfl⟩],
    fun t ht => ?_, fun u huW => ?_⟩
  · have hno : ¬(∃ s < P, b t = a s) := by rintro ⟨s, hs, h⟩; exact F.disj_ab s hs t ht h.symm
    simp [symWeight, hno, show ∃ s < P, b t = b s from ⟨t, ht, rfl⟩]
  · have hnoA : ¬(∃ s < P, u = a s) := by rintro ⟨s, hs, rfl⟩; exact F.a_not_W s hs huW
    have hnoB : ¬(∃ s < P, u = b s) := by rintro ⟨s, hs, rfl⟩; exact F.b_not_W s hs huW
    simp [symWeight, hnoA, hnoB]

lemma symWeight_pos (F : TwoLayerFlower q P E V W a b) {z : ℕ → ℚ}
    (hz : ∀ v ∈ V, 0 < z v) : ∀ v ∈ V, 0 < symWeight P a b z v := by
  have hP := F.hP
  have hPpos : (0 : ℚ) < (P : ℚ) := by exact_mod_cast (by omega : 0 < P)
  obtain ⟨ha, hb, hW⟩ := F.symWeight_eval z
  intro v hv
  rcases F.mem_V_cases hv with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hvW
  · rw [ha t ht]
    exact div_pos (Finset.sum_pos (fun s hs => hz _ (F.a_mem_V (mem_range.mp hs))) ⟨0, mem_range.mpr (by omega)⟩) hPpos
  · rw [hb t ht]
    exact div_pos (Finset.sum_pos (fun s hs => hz _ (F.b_mem_V (mem_range.mp hs))) ⟨0, mem_range.mpr (by omega)⟩) hPpos
  · rw [hW v hvW]; exact hz v hv

lemma symWeight_strict (F : TwoLayerFlower q P E V W a b) {z : ℕ → ℚ}
    (hz : ∀ v ∈ V, mass V z < WeightedSD.row q E V z v) :
    ∀ v ∈ V, mass V (symWeight P a b z) < WeightedSD.row q E V (symWeight P a b z) v := by
  have hP := F.hP
  have hPpos : (0 : ℚ) < (P : ℚ) := by exact_mod_cast (by omega : 0 < P)
  obtain ⟨ha, hb, hW⟩ := F.symWeight_eval z
  set w := symWeight P a b z
  have hsumA : ∑ t ∈ range P, w (a t) = ∑ t ∈ range P, z (a t) := by
    rw [Finset.sum_congr rfl fun t ht => ha t (mem_range.mp ht), Finset.sum_const, card_range, nsmul_eq_mul]
    field_simp [hPpos.ne']
  have hsumB : ∑ t ∈ range P, w (b t) = ∑ t ∈ range P, z (b t) := by
    rw [Finset.sum_congr rfl fun t ht => hb t (mem_range.mp ht), Finset.sum_const, card_range, nsmul_eq_mul]
    field_simp [hPpos.ne']
  have hmass : mass V w = mass V z := by
    unfold mass; rw [F.sum_V_split w, F.sum_V_split z, hsumA, hsumB]
    congr 1; exact Finset.sum_congr rfl fun u hu => hW u hu
  have hrow_a : ∀ t < P, WeightedSD.row q E V w (a t) = (∑ s ∈ range P, WeightedSD.row q E V z (a s)) / (P : ℚ) := by
    intro t ht
    have hrow_any : ∀ φ : ℕ → ℚ, ∀ s < P, WeightedSD.row q E V φ (a s) =
        φ (a s) + (q : ℚ) * (φ (b s) + ∑ u ∈ W, if E (a 0) u = true then φ u else 0) := by
      intro φ s hs
      unfold WeightedSD.row outW; rw [F.sum_V_split]
      have h1 : ∑ r ∈ range P, (if E (a s) (a r) = true then φ (a r) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by simp [F.no_a_a s hs r (mem_range.mp hr)]
      have h2 : ∑ r ∈ range P, (if E (a s) (b r) = true then φ (b r) else 0) = φ (b s) := by
        have hc : ∑ r ∈ range P, (if E (a s) (b r) = true then φ (b r) else 0) =
            ∑ r ∈ range P, (if r = s then φ (b r) else 0) :=
          Finset.sum_congr rfl fun r hr => by
            by_cases hrs : r = s
            · subst hrs; simp [F.edge_ab r (mem_range.mp hr)]
            · simp [hrs, F.no_a_b_ne s hs r (mem_range.mp hr) (Ne.symm hrs)]
        rw [hc, Finset.sum_ite_eq']; simp [hs]
      have h3 : ∑ u ∈ W, (if E (a s) u = true then φ u else 0) = ∑ u ∈ W, (if E (a 0) u = true then φ u else 0) :=
        Finset.sum_congr rfl fun u hu => by rw [F.outW_a s hs u hu]
      rw [h1, zero_add, h2, h3]
    rw [hrow_any w t ht, ha t ht, hb t ht]
    have hW_eq : ∑ u ∈ W, (if E (a 0) u = true then w u else 0) = ∑ u ∈ W, (if E (a 0) u = true then z u else 0) :=
      Finset.sum_congr rfl fun u hu => by rw [hW u hu]
    rw [hW_eq]
    have hsum_rows : ∑ s ∈ range P, WeightedSD.row q E V z (a s) =
        (∑ s ∈ range P, z (a s)) + (q : ℚ) * ((∑ s ∈ range P, z (b s)) +
          (P : ℚ) * ∑ u ∈ W, if E (a 0) u = true then z u else 0) := by
      rw [Finset.sum_congr rfl fun s hs => hrow_any z s (mem_range.mp hs),
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
    rw [hsum_rows]; field_simp [hPpos.ne']
  have hrow_b : ∀ t < P, WeightedSD.row q E V w (b t) = (∑ s ∈ range P, WeightedSD.row q E V z (b s)) / (P : ℚ) := by
    intro t ht
    have hrow_any : ∀ φ : ℕ → ℚ, ∀ s < P, WeightedSD.row q E V φ (b s) =
        φ (b s) + (q : ℚ) * (((∑ r ∈ range P, φ (a r)) - φ (a s)) + ∑ u ∈ W, if E (b 0) u = true then φ u else 0) := by
      intro φ s hs
      unfold WeightedSD.row outW; rw [F.sum_V_split]
      have h1 : ∑ r ∈ range P, (if E (b s) (a r) = true then φ (a r) else 0) = (∑ r ∈ range P, φ (a r)) - φ (a s) := by
        have hc : ∑ r ∈ range P, (if E (b s) (a r) = true then φ (a r) else 0) =
            ∑ r ∈ range P, (φ (a r) - if r = s then φ (a r) else 0) :=
          Finset.sum_congr rfl fun r hr => by
            by_cases hrs : r = s
            · subst hrs; simp [F.no_b_a_same r (mem_range.mp hr)]
            · simp [hrs, F.edge_ba s hs r (mem_range.mp hr) (Ne.symm hrs)]
        rw [hc, Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp [hs]
      have h2 : ∑ r ∈ range P, (if E (b s) (b r) = true then φ (b r) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by simp [F.no_b_b s hs r (mem_range.mp hr)]
      have h3 : ∑ u ∈ W, (if E (b s) u = true then φ u else 0) = ∑ u ∈ W, (if E (b 0) u = true then φ u else 0) :=
        Finset.sum_congr rfl fun u hu => by rw [F.outW_b s hs u hu]
      rw [h1, h2, add_zero, h3]
    rw [hrow_any w t ht, hb t ht, hsumA, ha t ht]
    have hW_eq : ∑ u ∈ W, (if E (b 0) u = true then w u else 0) = ∑ u ∈ W, (if E (b 0) u = true then z u else 0) :=
      Finset.sum_congr rfl fun u hu => by rw [hW u hu]
    rw [hW_eq]
    have hsum_rows : ∑ s ∈ range P, WeightedSD.row q E V z (b s) =
        (∑ s ∈ range P, z (b s)) + (q : ℚ) * (((P : ℚ) - 1) * (∑ r ∈ range P, z (a r)) +
          (P : ℚ) * ∑ u ∈ W, if E (b 0) u = true then z u else 0) := by
      rw [Finset.sum_congr rfl fun s hs => hrow_any z s (mem_range.mp hs),
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]; ring
    rw [hsum_rows]; field_simp [hPpos.ne']
  intro v hv
  rw [hmass]
  rcases F.mem_V_cases hv with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hvW
  · rw [hrow_a t ht, lt_div_iff₀ hPpos]
    have hsum : (P : ℚ) * mass V z < ∑ s ∈ range P, WeightedSD.row q E V z (a s) := by
      have hc : (P : ℚ) * mass V z = ∑ _s ∈ range P, mass V z := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
      rw [hc]
      exact Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (by omega)⟩ fun s hs => hz _ (F.a_mem_V (mem_range.mp hs))
    linarith only [hsum]
  · rw [hrow_b t ht, lt_div_iff₀ hPpos]
    have hsum : (P : ℚ) * mass V z < ∑ s ∈ range P, WeightedSD.row q E V z (b s) := by
      have hc : (P : ℚ) * mass V z = ∑ _s ∈ range P, mass V z := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
      rw [hc]
      exact Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (by omega)⟩ fun s hs => hz _ (F.b_mem_V (mem_range.mp hs))
    linarith only [hsum]
  · have hrowW : WeightedSD.row q E V w v = WeightedSD.row q E V z v := by
      unfold WeightedSD.row outW; rw [hW v hvW, F.sum_V_split, F.sum_V_split]
      have hA_eq : ∑ t ∈ range P, (if E v (a t) = true then w (a t) else 0) =
          ∑ t ∈ range P, (if E v (a t) = true then z (a t) else 0) := by
        by_cases he : E v (a 0) = true
        · have h1 : ∑ t ∈ range P, (if E v (a t) = true then w (a t) else 0) = ∑ t ∈ range P, w (a t) :=
            Finset.sum_congr rfl fun t ht => by rw [F.inW_a t (mem_range.mp ht) v hvW, ite_eq_left he]
          have h2 : ∑ t ∈ range P, (if E v (a t) = true then z (a t) else 0) = ∑ t ∈ range P, z (a t) :=
            Finset.sum_congr rfl fun t ht => by rw [F.inW_a t (mem_range.mp ht) v hvW, ite_eq_left he]
          rw [h1, h2, hsumA]
        · rw [Finset.sum_eq_zero fun t ht => by rw [F.inW_a t (mem_range.mp ht) v hvW, ite_eq_right he],
            Finset.sum_eq_zero fun t ht => by rw [F.inW_a t (mem_range.mp ht) v hvW, ite_eq_right he]]
      have hB_eq : ∑ t ∈ range P, (if E v (b t) = true then w (b t) else 0) =
          ∑ t ∈ range P, (if E v (b t) = true then z (b t) else 0) := by
        by_cases he : E v (b 0) = true
        · have h1 : ∑ t ∈ range P, (if E v (b t) = true then w (b t) else 0) = ∑ t ∈ range P, w (b t) :=
            Finset.sum_congr rfl fun t ht => by rw [F.inW_b t (mem_range.mp ht) v hvW, ite_eq_left he]
          have h2 : ∑ t ∈ range P, (if E v (b t) = true then z (b t) else 0) = ∑ t ∈ range P, z (b t) :=
            Finset.sum_congr rfl fun t ht => by rw [F.inW_b t (mem_range.mp ht) v hvW, ite_eq_left he]
          rw [h1, h2, hsumB]
        · rw [Finset.sum_eq_zero fun t ht => by rw [F.inW_b t (mem_range.mp ht) v hvW, ite_eq_right he],
            Finset.sum_eq_zero fun t ht => by rw [F.inW_b t (mem_range.mp ht) v hvW, ite_eq_right he]]
      have hW_eq : ∑ u ∈ W, (if E v u = true then w u else 0) =
          ∑ u ∈ W, (if E v u = true then z u else 0) :=
        Finset.sum_congr rfl fun u hu => by split_ifs <;> simp [hW u hu]
      rw [hA_eq, hB_eq, hW_eq]
    rw [hrowW]; exact hz v hv

/-- **CROWN JEWEL THEOREM 2A (`all_q_m2_single_vertex_ratio_bounds`)**:
On EVERY `TwoLayerFlower q P E V W a b` (`2 ≤ q, 2 ≤ P`, ALL `W`, ZERO `Sat`), any `S_P`-symmetric
positive strict `SmallRow`-violating witness `w` satisfies:
`((P : ℚ) - 1) * w (a 0) < (q : ℚ) * w (b 0)` AND `w (b 0) < (q : ℚ) * w (a 0)`
(equivalently `(P - 1) * P_0 < q * P_1 < q^2 * P_0`)! -/
theorem all_q_m2_single_vertex_ratio_bounds (F : TwoLayerFlower q P E V W a b)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    {w : ℕ → ℚ} (hw_pos : ∀ v ∈ V, 0 < w v)
    (hw_a : ∀ t < P, w (a t) = w (a 0)) (hw_b : ∀ t < P, w (b t) = w (b 0))
    (hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    ((P : ℚ) - 1) * w (a 0) < (q : ℚ) * w (b 0) ∧ w (b 0) < (q : ℚ) * w (a 0) := by
  have hq := F.hq
  have hP := F.hP
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have hPm1pos : (0 : ℚ) < (P : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
    linarith
  have hV2 : 2 ≤ V.card := by have := F.card_V; omega
  set a0 : ℚ := w (a 0)
  set b0 : ℚ := w (b 0)
  have ha0_pos : 0 < a0 := hw_pos (a 0) (F.a_mem_V (by omega))
  have hb0_pos : 0 < b0 := hw_pos (b 0) (F.b_mem_V (by omega))
  constructor
  · -- Part 1: Delete `b (P - 1)` when `q * b0 ≤ (P - 1) * a0`!
    by_contra hge
    push Not at hge
    let w' : ℕ → ℚ := fun v =>
      if v = b (P - 1) then 0
      else if ∃ t < P - 1, v = b t then b0 + b0 / ((P : ℚ) - 1)
      else if v = a (P - 1) then a0 + (q : ℚ) * b0
      else if ∃ t < P - 1, v = a t then a0 - (q : ℚ) * b0 / ((P : ℚ) - 1)
      else w v
    have hwb_last : w' (b (P - 1)) = 0 := by simp [w']
    have hwb_lt : ∀ t < P - 1, w' (b t) = b0 + b0 / ((P : ℚ) - 1) := fun t ht => by
      have hne : b t ≠ b (P - 1) := fun h => by have := F.b_inj t (by omega) (P - 1) (by omega) h; omega
      simp [w', hne, show ∃ s < P - 1, b t = b s from ⟨t, ht, rfl⟩]
    have hwa_last : w' (a (P - 1)) = a0 + (q : ℚ) * b0 := by
      have h1 : a (P - 1) ≠ b (P - 1) := F.disj_ab (P - 1) (by omega) (P - 1) (by omega)
      have h2 : ¬(∃ t < P - 1, a (P - 1) = b t) := by rintro ⟨t, ht, h⟩; exact F.disj_ab (P - 1) (by omega) t (by omega) h
      simp [w', h1, h2]
    have hwa_lt : ∀ t < P - 1, w' (a t) = a0 - (q : ℚ) * b0 / ((P : ℚ) - 1) := fun t ht => by
      have h1 : a t ≠ b (P - 1) := F.disj_ab t (by omega) (P - 1) (by omega)
      have h2 : ¬(∃ s < P - 1, a t = b s) := by rintro ⟨s, hs, h⟩; exact F.disj_ab t (by omega) s (by omega) h
      have h3 : a t ≠ a (P - 1) := fun h => by have := F.a_inj t (by omega) (P - 1) (by omega) h; omega
      simp [w', h1, h2, h3, show ∃ s < P - 1, a t = a s from ⟨t, ht, rfl⟩]
    have hwW : ∀ u ∈ W, w' u = w u := fun u huW => by
      have h1 : u ≠ b (P - 1) := fun h => F.b_not_W (P - 1) (by omega) (h ▸ huW)
      have h2 : ¬(∃ t < P - 1, u = b t) := by rintro ⟨t, ht, rfl⟩; exact F.b_not_W t (by omega) huW
      have h3 : u ≠ a (P - 1) := fun h => F.a_not_W (P - 1) (by omega) (h ▸ huW)
      have h4 : ¬(∃ t < P - 1, u = a t) := by rintro ⟨t, ht, rfl⟩; exact F.a_not_W t (by omega) huW
      simp [w', h1, h2, h3, h4]
    have hsumA : ∑ t ∈ range P, w' (a t) = ∑ t ∈ range P, w (a t) := by
      rw [show P = (P - 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_congr rfl (fun t ht => hwa_lt t (mem_range.mp ht)),
        Finset.sum_congr rfl (fun t ht => hw_a t (by have := mem_range.mp ht; omega)),
        hwa_last, hw_a (P - 1) (by omega), Finset.sum_const, Finset.sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
      dsimp [a0]; field_simp [hPm1pos.ne']; ring
    have hsumB : ∑ t ∈ range P, w' (b t) = ∑ t ∈ range P, w (b t) := by
      rw [show P = (P - 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_congr rfl (fun t ht => hwb_lt t (mem_range.mp ht)),
        Finset.sum_congr rfl (fun t ht => hw_b t (by have := mem_range.mp ht; omega)),
        hwb_last, hw_b (P - 1) (by omega), Finset.sum_const, Finset.sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
      dsimp [b0]; field_simp [hPm1pos.ne']; ring
    have hmass : mass V w' = mass V w := by
      unfold mass; rw [F.sum_V_split w', F.sum_V_split w, hsumA, hsumB]
      congr 1; exact Finset.sum_congr rfl fun u hu => hwW u hu
    refine smallRow_erase_zero_contra free small (F.b_mem_V (by omega : P - 1 < P)) hV2 hwb_last ?_ ?_
    · intro v hv
      rcases F.mem_V_cases (mem_erase.mp hv).2 with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hvW
      · by_cases hlast : t = P - 1
        · subst hlast; rw [hwa_last]; positivity
        · rw [hwa_lt t (by omega), sub_nonneg, div_le_iff₀ hPm1pos]; linarith only [hge]
      · by_cases hlast : t = P - 1
        · subst hlast; rw [hwb_last]
        · rw [hwb_lt t (by omega)]; positivity
      · rw [hwW v hvW]; exact (hw_pos v (F.W_sub_V hvW)).le
    · intro v hv
      have hne := (mem_erase.mp hv).1
      have hvV := (mem_erase.mp hv).2
      rw [hmass]
      have houtW_eq : ∀ u, ∑ x ∈ W, (if E u x = true then w' x else 0) = ∑ x ∈ W, (if E u x = true then w x else 0) :=
        fun u => Finset.sum_congr rfl fun x hx => by split_ifs <;> simp [hwW x hx]
      rcases F.mem_V_cases hvV with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hvW
      · have hrow_any : ∀ φ : ℕ → ℚ, WeightedSD.row q E V φ (a t) =
            φ (a t) + (q : ℚ) * (φ (b t) + ∑ u ∈ W, if E (a t) u = true then φ u else 0) := by
          intro φ; unfold WeightedSD.row outW; rw [F.sum_V_split]
          have h1 : ∑ r ∈ range P, (if E (a t) (a r) = true then φ (a r) else 0) = 0 :=
            Finset.sum_eq_zero fun r hr => by simp [F.no_a_a t ht r (mem_range.mp hr)]
          have h2 : ∑ r ∈ range P, (if E (a t) (b r) = true then φ (b r) else 0) = φ (b t) := by
            have hc : ∑ r ∈ range P, (if E (a t) (b r) = true then φ (b r) else 0) =
                ∑ r ∈ range P, (if r = t then φ (b r) else 0) :=
              Finset.sum_congr rfl fun r hr => by
                by_cases hrt : r = t
                · subst hrt; simp [F.edge_ab r (mem_range.mp hr)]
                · simp [hrt, F.no_a_b_ne t ht r (mem_range.mp hr) (Ne.symm hrt)]
            rw [hc, Finset.sum_ite_eq']; simp [ht]
          rw [h1, zero_add, h2]
        have hreq : WeightedSD.row q E V w' (a t) = WeightedSD.row q E V w (a t) := by
          rw [hrow_any w', hrow_any w, houtW_eq, hw_a t ht, hw_b t ht]
          by_cases hlast : t = P - 1
          · subst hlast; rw [hwa_last, hwb_last]; dsimp [a0, b0]; ring
          · rw [hwa_lt t (by omega), hwb_lt t (by omega)]; dsimp [a0, b0]; field_simp [hPm1pos.ne']; ring
        rw [hreq]; exact hw_strict _ hvV
      · have hne_last : t ≠ P - 1 := fun h => hne (by rw [h])
        have hrow_any : ∀ φ : ℕ → ℚ, WeightedSD.row q E V φ (b t) =
            φ (b t) + (q : ℚ) * (((∑ r ∈ range P, φ (a r)) - φ (a t)) + ∑ u ∈ W, if E (b t) u = true then φ u else 0) := by
          intro φ; unfold WeightedSD.row outW; rw [F.sum_V_split]
          have h1 : ∑ r ∈ range P, (if E (b t) (a r) = true then φ (a r) else 0) = (∑ r ∈ range P, φ (a r)) - φ (a t) := by
            have hc : ∑ r ∈ range P, (if E (b t) (a r) = true then φ (a r) else 0) =
                ∑ r ∈ range P, (φ (a r) - if r = t then φ (a r) else 0) :=
              Finset.sum_congr rfl fun r hr => by
                by_cases hrt : r = t
                · subst hrt; simp [F.no_b_a_same r (mem_range.mp hr)]
                · simp [hrt, F.edge_ba t ht r (mem_range.mp hr) (Ne.symm hrt)]
            rw [hc, Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp [ht]
          have h2 : ∑ r ∈ range P, (if E (b t) (b r) = true then φ (b r) else 0) = 0 :=
            Finset.sum_eq_zero fun r hr => by simp [F.no_b_b t ht r (mem_range.mp hr)]
          rw [h1, h2, add_zero]
        have hinc : WeightedSD.row q E V w (b t) < WeightedSD.row q E V w' (b t) := by
          rw [hrow_any w', hrow_any w, hsumA, houtW_eq, hwb_lt t (by omega), hwa_lt t (by omega),
            hw_a t ht, hw_b t ht]
          have hpos : (0 : ℚ) < (1 + (q : ℚ) ^ 2) * b0 / ((P : ℚ) - 1) := by positivity
          have heq : (b0 + b0 / ((P : ℚ) - 1) + (q : ℚ) * ((∑ r ∈ range P, w (a r)) -
              (a0 - (q : ℚ) * b0 / ((P : ℚ) - 1)) + ∑ u ∈ W, if E (b t) u = true then w u else 0)) -
              (b0 + (q : ℚ) * ((∑ r ∈ range P, w (a r)) - a0 + ∑ u ∈ W, if E (b t) u = true then w u else 0)) =
              (1 + (q : ℚ) ^ 2) * b0 / ((P : ℚ) - 1) := by ring
          linarith only [hpos, heq]
        exact (hw_strict _ hvV).trans hinc
      · have hrowW : WeightedSD.row q E V w' v = WeightedSD.row q E V w v := by
          unfold WeightedSD.row outW; rw [hwW v hvW, F.sum_V_split, F.sum_V_split, houtW_eq]
          have hA_eq : ∑ t ∈ range P, (if E v (a t) = true then w' (a t) else 0) =
              ∑ t ∈ range P, (if E v (a t) = true then w (a t) else 0) := by
            by_cases he : E v (a 0) = true
            · have h1 : ∑ t ∈ range P, (if E v (a t) = true then w' (a t) else 0) = ∑ t ∈ range P, w' (a t) :=
                Finset.sum_congr rfl fun t ht => by rw [F.inW_a t (mem_range.mp ht) v hvW, ite_eq_left he]
              have h2 : ∑ t ∈ range P, (if E v (a t) = true then w (a t) else 0) = ∑ t ∈ range P, w (a t) :=
                Finset.sum_congr rfl fun t ht => by rw [F.inW_a t (mem_range.mp ht) v hvW, ite_eq_left he]
              rw [h1, h2, hsumA]
            · rw [Finset.sum_eq_zero fun t ht => by rw [F.inW_a t (mem_range.mp ht) v hvW, ite_eq_right he],
                Finset.sum_eq_zero fun t ht => by rw [F.inW_a t (mem_range.mp ht) v hvW, ite_eq_right he]]
          have hB_eq : ∑ t ∈ range P, (if E v (b t) = true then w' (b t) else 0) =
              ∑ t ∈ range P, (if E v (b t) = true then w (b t) else 0) := by
            by_cases he : E v (b 0) = true
            · have h1 : ∑ t ∈ range P, (if E v (b t) = true then w' (b t) else 0) = ∑ t ∈ range P, w' (b t) :=
                Finset.sum_congr rfl fun t ht => by rw [F.inW_b t (mem_range.mp ht) v hvW, ite_eq_left he]
              have h2 : ∑ t ∈ range P, (if E v (b t) = true then w (b t) else 0) = ∑ t ∈ range P, w (b t) :=
                Finset.sum_congr rfl fun t ht => by rw [F.inW_b t (mem_range.mp ht) v hvW, ite_eq_left he]
              rw [h1, h2, hsumB]
            · rw [Finset.sum_eq_zero fun t ht => by rw [F.inW_b t (mem_range.mp ht) v hvW, ite_eq_right he],
                Finset.sum_eq_zero fun t ht => by rw [F.inW_b t (mem_range.mp ht) v hvW, ite_eq_right he]]
          rw [hA_eq, hB_eq]
        rw [hrowW]; exact hw_strict _ hvV
  · -- Part 2: Delete `a (P - 1)` when `q * a0 ≤ b0`!
    by_contra hge
    push Not at hge
    let w' : ℕ → ℚ := fun v =>
      if v = a (P - 1) then 0
      else if ∃ t < P - 1, v = a t then a0 + a0 / ((P : ℚ) - 1)
      else if v = b (P - 1) then b0 - (q : ℚ) * a0
      else if ∃ t < P - 1, v = b t then b0 + (q : ℚ) * a0 / ((P : ℚ) - 1)
      else w v
    have hwa_last : w' (a (P - 1)) = 0 := by simp [w']
    have hwa_lt : ∀ t < P - 1, w' (a t) = a0 + a0 / ((P : ℚ) - 1) := fun t ht => by
      have hne : a t ≠ a (P - 1) := fun h => by have := F.a_inj t (by omega) (P - 1) (by omega) h; omega
      simp [w', hne, show ∃ s < P - 1, a t = a s from ⟨t, ht, rfl⟩]
    have hwb_last : w' (b (P - 1)) = b0 - (q : ℚ) * a0 := by
      have h1 : b (P - 1) ≠ a (P - 1) := fun h => F.disj_ab (P - 1) (by omega) (P - 1) (by omega) h.symm
      have h2 : ¬(∃ t < P - 1, b (P - 1) = a t) := by rintro ⟨t, ht, h⟩; exact F.disj_ab t (by omega) (P - 1) (by omega) h.symm
      simp [w', h1, h2]
    have hwb_lt : ∀ t < P - 1, w' (b t) = b0 + (q : ℚ) * a0 / ((P : ℚ) - 1) := fun t ht => by
      have h1 : b t ≠ a (P - 1) := fun h => F.disj_ab (P - 1) (by omega) t (by omega) h.symm
      have h2 : ¬(∃ s < P - 1, b t = a s) := by rintro ⟨s, hs, h⟩; exact F.disj_ab s (by omega) t (by omega) h.symm
      have h3 : b t ≠ b (P - 1) := fun h => by have := F.b_inj t (by omega) (P - 1) (by omega) h; omega
      simp [w', h1, h2, h3, show ∃ s < P - 1, b t = b s from ⟨t, ht, rfl⟩]
    have hwW : ∀ u ∈ W, w' u = w u := fun u huW => by
      have h1 : u ≠ a (P - 1) := fun h => F.a_not_W (P - 1) (by omega) (h ▸ huW)
      have h2 : ¬(∃ t < P - 1, u = a t) := by rintro ⟨t, ht, rfl⟩; exact F.a_not_W t (by omega) huW
      have h3 : u ≠ b (P - 1) := fun h => F.b_not_W (P - 1) (by omega) (h ▸ huW)
      have h4 : ¬(∃ t < P - 1, u = b t) := by rintro ⟨t, ht, rfl⟩; exact F.b_not_W t (by omega) huW
      simp [w', h1, h2, h3, h4]
    have hsumA : ∑ t ∈ range P, w' (a t) = ∑ t ∈ range P, w (a t) := by
      rw [show P = (P - 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_congr rfl (fun t ht => hwa_lt t (mem_range.mp ht)),
        Finset.sum_congr rfl (fun t ht => hw_a t (by have := mem_range.mp ht; omega)),
        hwa_last, hw_a (P - 1) (by omega), Finset.sum_const, Finset.sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
      dsimp [a0]; field_simp [hPm1pos.ne']; ring
    have hsumB : ∑ t ∈ range P, w' (b t) = ∑ t ∈ range P, w (b t) := by
      rw [show P = (P - 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_congr rfl (fun t ht => hwb_lt t (mem_range.mp ht)),
        Finset.sum_congr rfl (fun t ht => hw_b t (by have := mem_range.mp ht; omega)),
        hwb_last, hw_b (P - 1) (by omega), Finset.sum_const, Finset.sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
      dsimp [b0]; field_simp [hPm1pos.ne']; ring
    have hmass : mass V w' = mass V w := by
      unfold mass; rw [F.sum_V_split w', F.sum_V_split w, hsumA, hsumB]
      congr 1; exact Finset.sum_congr rfl fun u hu => hwW u hu
    refine smallRow_erase_zero_contra free small (F.a_mem_V (by omega : P - 1 < P)) hV2 hwa_last ?_ ?_
    · intro v hv
      rcases F.mem_V_cases (mem_erase.mp hv).2 with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hvW
      · by_cases hlast : t = P - 1
        · subst hlast; rw [hwa_last]
        · rw [hwa_lt t (by omega)]; positivity
      · by_cases hlast : t = P - 1
        · subst hlast; rw [hwb_last]; linarith only [hge]
        · rw [hwb_lt t (by omega)]; positivity
      · rw [hwW v hvW]; exact (hw_pos v (F.W_sub_V hvW)).le
    · intro v hv
      have hne := (mem_erase.mp hv).1
      have hvV := (mem_erase.mp hv).2
      rw [hmass]
      have houtW_eq : ∀ u, ∑ x ∈ W, (if E u x = true then w' x else 0) = ∑ x ∈ W, (if E u x = true then w x else 0) :=
        fun u => Finset.sum_congr rfl fun x hx => by split_ifs <;> simp [hwW x hx]
      rcases F.mem_V_cases hvV with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hvW
      · have hne_last : t ≠ P - 1 := fun h => hne (by rw [h])
        have hrow_any : ∀ φ : ℕ → ℚ, WeightedSD.row q E V φ (a t) =
            φ (a t) + (q : ℚ) * (φ (b t) + ∑ u ∈ W, if E (a t) u = true then φ u else 0) := by
          intro φ; unfold WeightedSD.row outW; rw [F.sum_V_split]
          have h1 : ∑ r ∈ range P, (if E (a t) (a r) = true then φ (a r) else 0) = 0 :=
            Finset.sum_eq_zero fun r hr => by simp [F.no_a_a t ht r (mem_range.mp hr)]
          have h2 : ∑ r ∈ range P, (if E (a t) (b r) = true then φ (b r) else 0) = φ (b t) := by
            have hc : ∑ r ∈ range P, (if E (a t) (b r) = true then φ (b r) else 0) =
                ∑ r ∈ range P, (if r = t then φ (b r) else 0) :=
              Finset.sum_congr rfl fun r hr => by
                by_cases hrt : r = t
                · subst hrt; simp [F.edge_ab r (mem_range.mp hr)]
                · simp [hrt, F.no_a_b_ne t ht r (mem_range.mp hr) (Ne.symm hrt)]
            rw [hc, Finset.sum_ite_eq']; simp [ht]
          rw [h1, zero_add, h2]
        have hinc : WeightedSD.row q E V w (a t) < WeightedSD.row q E V w' (a t) := by
          rw [hrow_any w', hrow_any w, houtW_eq, hwa_lt t (by omega), hwb_lt t (by omega), hw_a t ht, hw_b t ht]
          have hpos : (0 : ℚ) < (1 + (q : ℚ) ^ 2) * a0 / ((P : ℚ) - 1) := by positivity
          have heq : (a0 + a0 / ((P : ℚ) - 1) + (q : ℚ) * (b0 + (q : ℚ) * a0 / ((P : ℚ) - 1) +
              ∑ u ∈ W, if E (a t) u = true then w u else 0)) -
              (a0 + (q : ℚ) * (b0 + ∑ u ∈ W, if E (a t) u = true then w u else 0)) =
              (1 + (q : ℚ) ^ 2) * a0 / ((P : ℚ) - 1) := by ring
          linarith only [hpos, heq]
        exact (hw_strict _ hvV).trans hinc
      · have hrow_any : ∀ φ : ℕ → ℚ, WeightedSD.row q E V φ (b t) =
            φ (b t) + (q : ℚ) * (((∑ r ∈ range P, φ (a r)) - φ (a t)) + ∑ u ∈ W, if E (b t) u = true then φ u else 0) := by
          intro φ; unfold WeightedSD.row outW; rw [F.sum_V_split]
          have h1 : ∑ r ∈ range P, (if E (b t) (a r) = true then φ (a r) else 0) = (∑ r ∈ range P, φ (a r)) - φ (a t) := by
            have hc : ∑ r ∈ range P, (if E (b t) (a r) = true then φ (a r) else 0) =
                ∑ r ∈ range P, (φ (a r) - if r = t then φ (a r) else 0) :=
              Finset.sum_congr rfl fun r hr => by
                by_cases hrt : r = t
                · subst hrt; simp [F.no_b_a_same r (mem_range.mp hr)]
                · simp [hrt, F.edge_ba t ht r (mem_range.mp hr) (Ne.symm hrt)]
            rw [hc, Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp [ht]
          have h2 : ∑ r ∈ range P, (if E (b t) (b r) = true then φ (b r) else 0) = 0 :=
            Finset.sum_eq_zero fun r hr => by simp [F.no_b_b t ht r (mem_range.mp hr)]
          rw [h1, h2, add_zero]
        have hreq : WeightedSD.row q E V w' (b t) = WeightedSD.row q E V w (b t) := by
          rw [hrow_any w', hrow_any w, hsumA, houtW_eq, hw_a t ht, hw_b t ht]
          by_cases hlast : t = P - 1
          · subst hlast; rw [hwb_last, hwa_last]; dsimp [a0, b0]; ring
          · rw [hwb_lt t (by omega), hwa_lt t (by omega)]; dsimp [a0, b0]; field_simp [hPm1pos.ne']; ring
        rw [hreq]; exact hw_strict _ hvV
      · have hrowW : WeightedSD.row q E V w' v = WeightedSD.row q E V w v := by
          unfold WeightedSD.row outW; rw [hwW v hvW, F.sum_V_split, F.sum_V_split, houtW_eq]
          have hA_eq : ∑ t ∈ range P, (if E v (a t) = true then w' (a t) else 0) =
              ∑ t ∈ range P, (if E v (a t) = true then w (a t) else 0) := by
            by_cases he : E v (a 0) = true
            · have h1 : ∑ t ∈ range P, (if E v (a t) = true then w' (a t) else 0) = ∑ t ∈ range P, w' (a t) :=
                Finset.sum_congr rfl fun t ht => by rw [F.inW_a t (mem_range.mp ht) v hvW, ite_eq_left he]
              have h2 : ∑ t ∈ range P, (if E v (a t) = true then w (a t) else 0) = ∑ t ∈ range P, w (a t) :=
                Finset.sum_congr rfl fun t ht => by rw [F.inW_a t (mem_range.mp ht) v hvW, ite_eq_left he]
              rw [h1, h2, hsumA]
            · rw [Finset.sum_eq_zero fun t ht => by rw [F.inW_a t (mem_range.mp ht) v hvW, ite_eq_right he],
                Finset.sum_eq_zero fun t ht => by rw [F.inW_a t (mem_range.mp ht) v hvW, ite_eq_right he]]
          have hB_eq : ∑ t ∈ range P, (if E v (b t) = true then w' (b t) else 0) =
              ∑ t ∈ range P, (if E v (b t) = true then w (b t) else 0) := by
            by_cases he : E v (b 0) = true
            · have h1 : ∑ t ∈ range P, (if E v (b t) = true then w' (b t) else 0) = ∑ t ∈ range P, w' (b t) :=
                Finset.sum_congr rfl fun t ht => by rw [F.inW_b t (mem_range.mp ht) v hvW, ite_eq_left he]
              have h2 : ∑ t ∈ range P, (if E v (b t) = true then w (b t) else 0) = ∑ t ∈ range P, w (b t) :=
                Finset.sum_congr rfl fun t ht => by rw [F.inW_b t (mem_range.mp ht) v hvW, ite_eq_left he]
              rw [h1, h2, hsumB]
            · rw [Finset.sum_eq_zero fun t ht => by rw [F.inW_b t (mem_range.mp ht) v hvW, ite_eq_right he],
                Finset.sum_eq_zero fun t ht => by rw [F.inW_b t (mem_range.mp ht) v hvW, ite_eq_right he]]
          rw [hA_eq, hB_eq]
        rw [hrowW]; exact hw_strict _ hvV

/-- **CROWN JEWEL THEOREM 2B (`all_q_m2_period_le_q_sq`)**:
On EVERY `TwoLayerFlower q P E V W a b` (`2 ≤ q`, arbitrary `W`, ZERO `Sat`),
whenever **`q ^ 2 + 1 ≤ P`**, **`WeightedSD.SmallRow q E V`** holds unconditionally! -/
theorem all_q_m2_period_le_q_sq (F : TwoLayerFlower q P E V W a b)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (hbig : q ^ 2 + 1 ≤ P) :
    WeightedSD.SmallRow q E V := by
  by_contra hbad
  have hP := F.hP
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  have hz_pos := strict_positive_of_proper_smallRow (small.induced free) z hz_nn hz_strict
  let w := symWeight P a b z
  obtain ⟨ha, hb, _⟩ := F.symWeight_eval z
  have hwa : ∀ t < P, w (a t) = w (a 0) := fun t ht => by dsimp only [w]; rw [ha t ht, ha 0 (by omega)]
  have hwb : ∀ t < P, w (b t) = w (b 0) := fun t ht => by dsimp only [w]; rw [hb t ht, hb 0 (by omega)]
  have ⟨h1, h2⟩ := F.all_q_m2_single_vertex_ratio_bounds free small (F.symWeight_pos hz_pos)
    hwa hwb (F.symWeight_strict hz_strict)
  have ha_pos : 0 < w (a 0) := F.symWeight_pos hz_pos (a 0) (F.a_mem_V (by omega))
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by have := F.hq; omega)
  have hPge : (q : ℚ) ^ 2 ≤ (P : ℚ) - 1 := by
    have hcast : ((q ^ 2 + 1 : ℕ) : ℚ) ≤ (P : ℚ) := by exact_mod_cast hbig
    push_cast at hcast; linarith only [hcast]
  nlinarith only [h1, h2, ha_pos, hq_pos, hPge]

/-- **CROWN JEWEL THEOREM 2C (`all_q_m2_dual_ratio_bounds`)**:
Exact transpose ratio law via `F.reverse`: for any `S_P`-symmetric positive strict column witness `p`,
`((P : ℚ) - 1) * p (b 0) < (q : ℚ) * p (a 0)` AND `p (a 0) < (q : ℚ) * p (b 0)`! -/
theorem all_q_m2_dual_ratio_bounds (F : TwoLayerFlower q P E V W a b)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    {p : ℕ → ℚ} (hp_pos : ∀ v ∈ V, 0 < p v)
    (hp_a : ∀ t < P, p (a t) = p (a 0)) (hp_b : ∀ t < P, p (b t) = p (b 0))
    (hp_strict : ∀ v ∈ V, mass V p < WeightedSD.col q E V p v) :
    ((P : ℚ) - 1) * p (b 0) < (q : ℚ) * p (a 0) ∧ p (a 0) < (q : ℚ) * p (b 0) :=
  F.reverse.all_q_m2_single_vertex_ratio_bounds free.reverse small hp_pos hp_b hp_a hp_strict

/-- **THEOREM 2D (`q3_m2_reverse_reach_disjoint`)**:
At `q = 3`, for every `TwoLayerFlower 3 P E V W a b` with `QFree E V 3`, no vertex `v ∈ inN E W (a 0)`
is reachable in `≤ 2` steps from layer `L_0 = {a t | t < P}` (and symmetrically for `inN E W (b 0)`
and `L_1 = {b t | t < P}`)! -/
theorem q3_m2_reverse_reach_disjoint {P : ℕ} {E : CH.Digraph} {V W : Finset ℕ} {a b : ℕ → ℕ}
    (F : TwoLayerFlower 3 P E V W a b) (free : QFree E V 3) :
    (∀ v ∈ inN E W (a 0), ∀ t < P, ∀ j ≤ 2, ¬Walk E V (a t) v j) ∧
    (∀ v ∈ inN E W (b 0), ∀ t < P, ∀ j ≤ 2, ¬Walk E V (b t) v j) := by
  have hP := F.hP
  constructor
  · intro v hv t ht j hj wav
    obtain ⟨hvW, hva0⟩ := mem_inN.mp hv
    have hvat : E v (a t) = true := (F.inW_a t ht v hvW).trans hva0
    exact free (a t) (j + 1) (by omega) (by omega) (wav.snoc (F.a_mem_V ht) hvat)
  · intro v hv t ht j hj wbv
    obtain ⟨hvW, hvb0⟩ := mem_inN.mp hv
    have hvbt : E v (b t) = true := (F.inW_b t ht v hvW).trans hvb0
    exact free (b t) (j + 1) (by omega) (by omega) (wbv.snoc (F.b_mem_V ht) hvbt)

end TwoLayerFlower

/-- Direct bridge from any `q = 3, m = 2` `BalancedOffsetOrbit 3 P 2 2 0` to `TwoLayerFlower 3 P`! -/
theorem balancedOffset_q3_m2_to_twoLayerFlower {P : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 P 2 2 0 E V W B f) (free : QFree E V 3) :
    TwoLayerFlower 3 P E V W (fun t => f t 0) (fun t => f t 1) where
  hq := by omega
  hP := by have := O.hP; omega
  a_inj := fun s hs t ht h => (O.f_inj hs ht (by omega) (by omega) h).1
  b_inj := fun s hs t ht h => (O.f_inj hs ht (by omega) (by omega) h).1
  disj_ab := fun s hs t ht h => by have := (O.f_inj hs ht (by omega) (by omega) h).2; omega
  a_not_W := fun t ht => O.f_not_W ht (by omega)
  b_not_W := fun t ht => O.f_not_W ht (by omega)
  cover := by
    rw [← O.cover]
    ext x
    simp only [mem_union, mem_biUnion, mem_image, mem_range]
    constructor
    · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hxW)
      · exact Or.inl ⟨t, ht, O.f_mem ht (by omega)⟩
      · exact Or.inl ⟨t, ht, O.f_mem ht (by omega)⟩
      · exact Or.inr hxW
    · rintro (⟨t, ht, hxt⟩ | hxW)
      · obtain ⟨i, hi, rfl⟩ := (O.chain t ht).index hxt
        rw [O.card t ht] at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact Or.inl (Or.inl ⟨t, ht, rfl⟩)
        · exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
      · exact Or.inr hxW
  edge_ab := fun t ht => ((O.chain t ht).edge 0 (by rw [O.card t ht]; omega) 1 (by rw [O.card t ht]; omega)).mpr rfl
  no_a_a := fun s hs t ht => by
    cases h : E (f s 0) (f t 0)
    · rfl
    · exfalso
      by_cases hst : s = t
      · subst hst; exact loopfree free (by omega) (O.f_mem_V hs (by omega)) h
      · have := O.offset_cross_arc_bound free hs ht hst (by omega) (by omega) h; omega
  no_a_b_ne := fun s hs t ht hst => by
    cases h : E (f s 0) (f t 1)
    · rfl
    · exfalso; have := O.offset_cross_arc_bound free hs ht hst (by omega) (by omega) h; omega
  edge_ba := fun s hs t ht hst => O.bridge_out s hs t ht hst
  no_b_a_same := fun t ht => by
    cases h : E (f t 1) (f t 0)
    · rfl
    · exfalso
      have := ((O.chain t ht).edge 1 (by rw [O.card t ht]; omega) 0 (by rw [O.card t ht]; omega)).mp h
      omega
  no_b_b := fun s hs t ht => by
    cases h : E (f s 1) (f t 1)
    · rfl
    · exfalso
      by_cases hst : s = t
      · subst hst; exact loopfree free (by omega) (O.f_mem_V hs (by omega)) h
      · have := O.offset_cross_arc_bound free hs ht hst (by omega) (by omega) h; omega
  outW_a := fun t ht u hu => O.outW t ht 0 (by omega) u hu
  outW_b := fun t ht u hu => O.outW t ht 1 (by omega) u hu
  inW_a := fun t ht u hu => O.inW t ht 0 (by omega) u hu
  inW_b := fun t ht u hu => O.inW t ht 1 (by omega) u hu

/-! ### Axiom Audits -/

ch_catalog_axioms twoBlockShift_row_diff
ch_catalog_axioms all_q3mod4_k1_noExtraCross_smallRow
ch_catalog_axioms TwoLayerFlower.all_q_m2_single_vertex_ratio_bounds
ch_catalog_axioms TwoLayerFlower.all_q_m2_period_le_q_sq
ch_catalog_axioms TwoLayerFlower.all_q_m2_dual_ratio_bounds
ch_catalog_axioms TwoLayerFlower.q3_m2_reverse_reach_disjoint
ch_catalog_axioms balancedOffset_q3_m2_to_twoLayerFlower

end LeanCH.BR.Closure.BalancedOffsetAndRatioClosure
