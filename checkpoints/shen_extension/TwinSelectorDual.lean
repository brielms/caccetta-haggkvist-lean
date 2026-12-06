import checkpoints.shen_extension.FlatExchangeTriangle

/-!
# Saturated Twin Closure & Twin Selector Dual (`TwinSelectorDual.lean`)

Complete, zero-`sorry`, zero-`native_decide`, `autoImplicit=false` Lean 4.35.0 proof draft
targeting Factor 2a (`hEveryChildFlat`, 8/16 open Capstone leaves).

## Main Results
1. `selector_dual_col` / `selector_dual_row`:
   General dominance-selector duality for **any** overlap-fixing bijection `e : ↥S ≃ ↥T`
   (covering BOTH the `Iso` branch and one-sided `Trade` configurations, with **zero**
   `QFree` or `SmallerSmallRow` assumption!). If a selector `φ : ↥S → ℕ` picking `s` on `S ∩ T`
   and either `s` or `e s` on `S \ T` has no excess arcs into `S` or `T`, transporting the flat
   column dual `p` of `S` along `φ` yields a probability dual on `V` with `realCol ≤ 1`
   everywhere, immediately contradicting `1 < realRow q E V x v`.
2. `twin_selector_dual_col` / `twin_selector_dual_row`:
   Specializations to the `Iso` twin branch (`∀ i j : ↥S, E i j = E (e i) (e j)`), where
   dominance decomposes **independently at every twin pair** `u ∈ S \ T`.
3. `forced_twin_clash_on_chain`:
   Combined with `FlatExchangeChain.CrossOrder` (which encapsulates Saturated Twin Closure
   `FlatExchangeCycle.confined`), forces a **single index** `i < m` where BOTH twins send
   non-forward cross-arcs (`(∃ j₁ ≤ i, E (f i) (g j₁) = true) ∧ (∃ j₂ ≤ i, E (g i) (f j₂) = true)`),
   immediately implying `q + 1 ≤ 2 * m` (killing `m = 2` for every `q ≥ 4`!).
4. `exact_half_twin_cycle`:
   In the `FlatExchangeTriangle.period_three` boundary regime `2 * m = q + 1` (`3 ≤ q`), pins down
   **every single one** of the `(2m)²` adjacency entries of `E[(S \ T) ⊔ (T \ S)]`:
   `f 0 → f 1 → … → f (m - 1) → g 0 → g 1 → … → g (m - 1) → f 0` is a **chordless `(q+1)`-cycle**
   with zero other cross-arcs!
5. `half_twin_endpoint_pressure`:
   Plugging `exact_half_twin_cycle` into `FlatChildExchange.on_family`'s parent excess equation
   isolates the entire positive surplus `c - 1 > 0` at the single entry vertex `g 0`, proving
   `p (f 0) < q * p (f (m - 1))` and `c - 1 ≤ x (g 0) * (q * p (f (m - 1)) - p (f 0))`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.TwinSelectorDual

open Finset BRq2 BRq3 BR45 WeightedSD
open FlatChildExchange FlatExchangeChain

/-! ### 1. General Selector Dual (Column & Row Forms — Works Without `Iso` or `QFree`) -/

/-- Under any overlap-fixing bijection `e : ↥S ≃ ↥T`, a selector `φ : ↥S → ℕ` that fixes `S ∩ T`
and maps each `u ∈ S \ T` to either `u` or `e u` cannot be arc-dominated by `E[S]` on both `S`
and `T` whenever `S` has a flat column dual `p` and `V ⊆ S ∪ T` has a strict primal vector `x`. -/
theorem selector_dual_col {q : ℕ} {E : CH.Digraph} {V S T : Finset ℕ}
    {p x : ℕ → ℝ}
    (sv : S ⊆ V) (tv : T ⊆ V) (cover : V ⊆ S ∪ T)
    (e : ↥S ≃ ↥T) (fix : ∀ i : ↥S, (i : ℕ) ∈ T → (e i : ℕ) = i)
    (hp_nn : ∀ i ∈ S, 0 ≤ p i) (hp_mass : realMass S p = 1)
    (hp_col : ∀ i ∈ S, realCol q E S p i ≤ 1)
    (hx_nn : ∀ i ∈ V, 0 ≤ x i) (hx_mass : realMass V x = 1)
    (hx_row : ∀ i ∈ V, 1 < realRow q E V x i)
    (φ : ↥S → ℕ)
    (hφ_choice : ∀ s : ↥S, ((s : ℕ) ∈ T → φ s = s) ∧ ((s : ℕ) ∉ T → φ s = s ∨ φ s = e s))
    (hdom : ∀ s v : ↥S,
      (E (φ s) v = true → E s v = true) ∧ (E (φ s) (e v) = true → E s v = true)) :
    False := by
  classical
  have hdest : ∀ s : ↥S, (s : ℕ) ∉ T → (e s : ℕ) ∉ S := by
    intro s hsT heS
    have hEq : e ⟨(e s : ℕ), heS⟩ = e s := Subtype.ext (fix ⟨(e s : ℕ), heS⟩ (e s).property)
    have hval : (e s : ℕ) = (s : ℕ) := congrArg Subtype.val (e.injective hEq)
    exact hsT (hval ▸ (e s).property)
  have hφ_mem : ∀ s : ↥S, φ s ∈ V := by
    intro s
    by_cases hsT : (s : ℕ) ∈ T
    · rw [(hφ_choice s).1 hsT]; exact sv s.property
    · rcases (hφ_choice s).2 hsT with h | h
      · rw [h]; exact sv s.property
      · rw [h]; exact tv (e s).property
  have huniq_S : ∀ v : ↥S, ∀ s : ↥S, φ s = (v : ℕ) → s = v := by
    intro v s hEq
    by_cases hsT : (s : ℕ) ∈ T
    · rw [(hφ_choice s).1 hsT] at hEq
      exact Subtype.ext hEq
    · rcases (hφ_choice s).2 hsT with h | h
      · rw [h] at hEq; exact Subtype.ext hEq
      · rw [h] at hEq
        exact (hdest s hsT (hEq ▸ v.property)).elim
  have huniq_T : ∀ v : ↥S, (v : ℕ) ∉ T → ∀ s : ↥S, φ s = (e v : ℕ) → s = v := by
    intro v hvT s hEq
    have hev_notS : (e v : ℕ) ∉ S := hdest v hvT
    by_cases hsT : (s : ℕ) ∈ T
    · rw [(hφ_choice s).1 hsT] at hEq
      exact (hev_notS (hEq ▸ s.property)).elim
    · rcases (hφ_choice s).2 hsT with h | h
      · rw [h] at hEq
        exact (hev_notS (hEq ▸ s.property)).elim
      · rw [h] at hEq
        exact e.injective (Subtype.ext hEq)
  let q' : ℕ → ℝ := fun z => ∑ s : ↥S, if φ s = z then p s else 0
  have hq_nn : ∀ z ∈ V, 0 ≤ q' z := fun z _ =>
    sum_nonneg fun s _ => by split_ifs; exacts [hp_nn s s.property, le_rfl]
  have hq_mass : realMass V q' = 1 := by
    calc realMass V q'
        = ∑ z ∈ V, ∑ s : ↥S, if φ s = z then p s else 0 := rfl
      _ = ∑ s : ↥S, ∑ z ∈ V, if φ s = z then p s else 0 := sum_comm
      _ = ∑ s : ↥S, p s := sum_congr rfl fun s _ => by simp [hφ_mem s]
      _ = realMass S p := sum_coe_sort S p
      _ = 1 := hp_mass
  have hin_eq : ∀ z : ℕ, realInW E V q' z = ∑ s : ↥S, if E (φ s) z = true then p s else 0 := by
    intro z
    have hite (y : ℕ) :
        (if E y z = true then (∑ s : ↥S, if φ s = y then p s else 0) else 0) =
          ∑ s : ↥S, if φ s = y then (if E y z = true then p s else 0) else 0 := by
      split_ifs <;> simp
    calc realInW E V q' z
        = ∑ y ∈ V, ∑ s : ↥S, if φ s = y then (if E y z = true then p s else 0) else 0 :=
          sum_congr rfl fun y _ => hite y
      _ = ∑ s : ↥S, ∑ y ∈ V, if φ s = y then (if E y z = true then p s else 0) else 0 := sum_comm
      _ = ∑ s : ↥S, if E (φ s) z = true then p s else 0 :=
          sum_congr rfl fun s _ => by simp [hφ_mem s]
  have hpoint_le : ∀ (v : ↥S) (z : ℕ), (∀ s : ↥S, φ s = z → s = v) → q' z ≤ p v := by
    intro v z huniq
    calc q' z = ∑ s : ↥S, if φ s = z then p s else 0 := rfl
      _ ≤ ∑ s : ↥S, if s = v then p s else 0 := by
          apply sum_le_sum
          intro s _
          by_cases h1 : φ s = z
          · rw [ite_eq_left h1, ite_eq_left (huniq s h1)]
          · rw [ite_eq_right h1]
            split_ifs
            · exact hp_nn s s.property
            · exact le_rfl
      _ = p v := by simp
  have hcol_bound : ∀ z ∈ V, realCol q E V q' z ≤ 1 := by
    intro z hzV
    by_cases hzS : z ∈ S
    · let v : ↥S := ⟨z, hzS⟩
      have hpv : q' z ≤ p v := hpoint_le v z (huniq_S v)
      have hin : realInW E V q' z ≤ realInW E S p v := by
        rw [hin_eq z, realInW, ← sum_coe_sort S (fun y => if E y (v : ℕ) = true then p y else 0)]
        apply sum_le_sum
        intro s _
        by_cases h1 : E (φ s) (v : ℕ) = true
        · rw [ite_eq_left h1, ite_eq_left ((hdom s v).1 h1)]
        · rw [ite_eq_right h1]
          split_ifs
          · exact hp_nn s s.property
          · exact le_rfl
      have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      calc realCol q E V q' z
          = q' z + (q : ℝ) * realInW E V q' z := rfl
        _ ≤ p v + (q : ℝ) * realInW E S p v := by
            linarith [hpv, mul_le_mul_of_nonneg_left hin hqnn]
        _ = realCol q E S p v := rfl
        _ ≤ 1 := hp_col v v.property
    · have hzT : z ∈ T := (mem_union.mp (cover hzV)).resolve_left hzS
      let v : ↥S := e.symm ⟨z, hzT⟩
      have hev : (e v : ℕ) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzT⟩)
      have hvT : (v : ℕ) ∉ T := by
        intro hvt
        have hfx := fix v hvt
        rw [hev] at hfx
        exact hzS (hfx ▸ v.property)
      have hpv : q' z ≤ p v := hpoint_le v z (fun s hs => huniq_T v hvT s (hs.trans hev.symm))
      have hin : realInW E V q' z ≤ realInW E S p v := by
        rw [hin_eq z, realInW, ← sum_coe_sort S (fun y => if E y (v : ℕ) = true then p y else 0)]
        apply sum_le_sum
        intro s _
        by_cases h1 : E (φ s) z = true
        · have h1' : E (φ s) (e v) = true := hev.symm ▸ h1
          rw [ite_eq_left h1, ite_eq_left ((hdom s v).2 h1')]
        · rw [ite_eq_right h1]
          split_ifs
          · exact hp_nn s s.property
          · exact le_rfl
      have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      calc realCol q E V q' z
          = q' z + (q : ℝ) * realInW E V q' z := rfl
        _ ≤ p v + (q : ℝ) * realInW E S p v := by
            linarith [hpv, mul_le_mul_of_nonneg_left hin hqnn]
        _ = realCol q E S p v := rfl
        _ ≤ 1 := hp_col v v.property
  have hpos_exists : ∃ u ∈ V, 0 < q' u := by
    by_contra! hall
    have hle : realMass V q' ≤ 0 := sum_nonpos hall
    linarith [hq_mass]
  obtain ⟨u₀, hu₀V, hu₀pos⟩ := hpos_exists
  have hlhs : 1 < ∑ u ∈ V, q' u * realRow q E V x u := by
    calc (1 : ℝ) = ∑ u ∈ V, q' u * 1 := by simp only [mul_one]; exact hq_mass.symm
      _ < ∑ u ∈ V, q' u * realRow q E V x u :=
        sum_lt_sum
          (fun u hu => mul_le_mul_of_nonneg_left (hx_row u hu).le (hq_nn u hu))
          ⟨u₀, hu₀V, mul_lt_mul_of_pos_left (hx_row u₀ hu₀V) hu₀pos⟩
  have hrhs : (∑ u ∈ V, x u * realCol q E V q' u) ≤ 1 := by
    calc (∑ u ∈ V, x u * realCol q E V q' u)
        ≤ ∑ u ∈ V, x u * 1 :=
          sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hcol_bound u hu) (hx_nn u hu)
      _ = 1 := by simp only [mul_one]; exact hx_mass
  have hcross := real_cross_rows q E V x q'
  linarith

/-- Exact dual of `selector_dual_col` on the reverse digraph: transports a flat row dual `z` of
`S` against a strict column vector `t` of `V`. -/
theorem selector_dual_row {q : ℕ} {E : CH.Digraph} {V S T : Finset ℕ}
    {z t : ℕ → ℝ}
    (sv : S ⊆ V) (tv : T ⊆ V) (cover : V ⊆ S ∪ T)
    (e : ↥S ≃ ↥T) (fix : ∀ i : ↥S, (i : ℕ) ∈ T → (e i : ℕ) = i)
    (hz_nn : ∀ i ∈ S, 0 ≤ z i) (hz_mass : realMass S z = 1)
    (hz_row : ∀ i ∈ S, realRow q E S z i ≤ 1)
    (ht_nn : ∀ i ∈ V, 0 ≤ t i) (ht_mass : realMass V t = 1)
    (ht_col : ∀ i ∈ V, 1 < realCol q E V t i)
    (φ : ↥S → ℕ)
    (hφ_choice : ∀ s : ↥S, ((s : ℕ) ∈ T → φ s = s) ∧ ((s : ℕ) ∉ T → φ s = s ∨ φ s = e s))
    (hdom : ∀ s v : ↥S,
      (E v (φ s) = true → E v s = true) ∧ (E (e v) (φ s) = true → E v s = true)) :
    False :=
  selector_dual_col (E := fun a b => E b a) sv tv cover e fix
    hz_nn hz_mass hz_row ht_nn ht_mass ht_col φ hφ_choice hdom

/-! ### 2. Twin Selector Dual in the `Iso` Branch (Independent Choice per Twin Pair!) -/

/-- In the `Iso` branch (`E[S] ≃ E[T]` fixing `S ∩ T`), arc dominance holds automatically on all
contacts with `S ∩ T`. Thus the selector choice decomposes **independently** across every
`u ∈ S \ T`: if every twin pair `{u, e u}` has at least one member with no excess outgoing arcs
into `(S \ T) ∪ (T \ S)`, `False` follows immediately. -/
theorem twin_selector_dual_col {q : ℕ} {E : CH.Digraph} {V S T : Finset ℕ}
    {p x : ℕ → ℝ}
    (sv : S ⊆ V) (tv : T ⊆ V) (cover : V ⊆ S ∪ T)
    (e : ↥S ≃ ↥T) (fix : ∀ i : ↥S, (i : ℕ) ∈ T → (e i : ℕ) = i)
    (iso : ∀ i j : ↥S, E i j = E (e i) (e j))
    (hp_nn : ∀ i ∈ S, 0 ≤ p i) (hp_mass : realMass S p = 1)
    (hp_col : ∀ i ∈ S, realCol q E S p i ≤ 1)
    (hx_nn : ∀ i ∈ V, 0 ≤ x i) (hx_mass : realMass V x = 1)
    (hx_row : ∀ i ∈ V, 1 < realRow q E V x i)
    (hgood : ∀ u : ↥S, (u : ℕ) ∉ T →
      (∀ v : ↥S, (v : ℕ) ∉ T → E u (e v) = true → E u v = true) ∨
      (∀ v : ↥S, (v : ℕ) ∉ T → E (e u) v = true → E u v = true)) :
    False := by
  classical
  let φ : ↥S → ℕ := fun s =>
    if hsT : (s : ℕ) ∈ T then (s : ℕ)
    else if ∀ v : ↥S, (v : ℕ) ∉ T → E s (e v) = true → E s v = true then (s : ℕ)
    else (e s : ℕ)
  apply selector_dual_col sv tv cover e fix hp_nn hp_mass hp_col hx_nn hx_mass hx_row φ
  · intro s
    constructor
    · intro hsT; simp [φ, hsT]
    · intro hsT; simp only [φ, dite_eq_right hsT]; split_ifs <;> simp
  · intro s v
    by_cases hsT : (s : ℕ) ∈ T
    · have hφs : φ s = s := by simp [φ, hsT]
      rw [hφs]
      constructor
      · exact id
      · intro h
        have hEq := iso s v
        rw [fix s hsT] at hEq
        exact hEq.trans h
    · by_cases hvT : (v : ℕ) ∈ T
      · have hev : (e v : ℕ) = v := fix v hvT
        rw [hev]
        have hsame : E (φ s) v = true → E s v = true := by
          simp only [φ, dite_eq_right hsT]
          split_ifs
          · exact id
          · intro h
            have hEq := iso s v
            rw [hev] at hEq
            exact hEq.trans h
        exact ⟨hsame, hsame⟩
      · simp only [φ, dite_eq_right hsT]
        split_ifs with h1
        · exact ⟨id, h1 v hvT⟩
        · have h2 := (hgood s hsT).resolve_left h1
          refine ⟨h2 v hvT, fun h => (iso s v).trans h⟩

/-- Incoming / row-law twin selector dual in the `Iso` branch. -/
theorem twin_selector_dual_row {q : ℕ} {E : CH.Digraph} {V S T : Finset ℕ}
    {z t : ℕ → ℝ}
    (sv : S ⊆ V) (tv : T ⊆ V) (cover : V ⊆ S ∪ T)
    (e : ↥S ≃ ↥T) (fix : ∀ i : ↥S, (i : ℕ) ∈ T → (e i : ℕ) = i)
    (iso : ∀ i j : ↥S, E i j = E (e i) (e j))
    (hz_nn : ∀ i ∈ S, 0 ≤ z i) (hz_mass : realMass S z = 1)
    (hz_row : ∀ i ∈ S, realRow q E S z i ≤ 1)
    (ht_nn : ∀ i ∈ V, 0 ≤ t i) (ht_mass : realMass V t = 1)
    (ht_col : ∀ i ∈ V, 1 < realCol q E V t i)
    (hgood : ∀ v : ↥S, (v : ℕ) ∉ T →
      (∀ u : ↥S, (u : ℕ) ∉ T → E (e u) v = true → E u v = true) ∨
      (∀ u : ↥S, (u : ℕ) ∉ T → E u (e v) = true → E u v = true)) :
    False :=
  twin_selector_dual_col (E := fun a b => E b a) sv tv cover e fix
    (fun i j => iso j i) hz_nn hz_mass hz_row ht_nn ht_mass ht_col hgood

/-! ### 3. Application to `FlatExchangeChain.CrossOrder` (All `q ≥ 2`, All `m ≥ 1`) -/

/-- Along an ordered twin chain `CrossOrder q E S T f g`, `c > 1` forces a **single index** `i < m`
where BOTH `f i` and `g i` send non-forward cross-arcs (`j₁ ≤ i` and `j₂ ≤ i`). As an immediate
corollary (via `CrossOrder.roundTrip`), `q + 1 ≤ 2 * m` holds unconditionally. -/
theorem forced_twin_clash_on_chain {q : ℕ} {E : CH.Digraph} {V S T : Finset ℕ}
    {f g : ℕ → ℕ} {p x : ℕ → ℝ}
    (sv : S ⊆ V) (tv : T ⊆ V) (cover : V ⊆ S ∪ T)
    (e : ↥S ≃ ↥T) (fix : ∀ i : ↥S, (i : ℕ) ∈ T → (e i : ℕ) = i)
    (iso : ∀ i j : ↥S, E i j = E (e i) (e j))
    (hp_nn : ∀ i ∈ S, 0 ≤ p i) (hp_mass : realMass S p = 1)
    (hp_col : ∀ i ∈ S, realCol q E S p i ≤ 1)
    (hx_nn : ∀ i ∈ V, 0 ≤ x i) (hx_mass : realMass V x = 1)
    (hx_row : ∀ i ∈ V, 1 < realRow q E V x i)
    (order : CrossOrder q E S T f g)
    (map : ∀ i, i < (S \ T).card → ∃ hs : f i ∈ S, g i = (e ⟨f i, hs⟩ : ℕ)) :
    (∃ i < (S \ T).card,
      (∃ j₁ ≤ i, E (f i) (g j₁) = true) ∧ (∃ j₂ ≤ i, E (g i) (f j₂) = true)) ∧
      q + 1 ≤ 2 * (S \ T).card := by
  classical
  have hclash : ∃ i < (S \ T).card,
      (∃ j₁ ≤ i, E (f i) (g j₁) = true) ∧ (∃ j₂ ≤ i, E (g i) (f j₂) = true) := by
    by_contra! hno
    apply twin_selector_dual_col sv tv cover e fix iso hp_nn hp_mass hp_col hx_nn hx_mass hx_row
    intro u huT
    have huST : (u : ℕ) ∈ S \ T := mem_sdiff.mpr ⟨u.property, huT⟩
    obtain ⟨i, hi, hfi⟩ := order.leftPath.index huST
    have heu : (e u : ℕ) = g i := by
      obtain ⟨hs, hgi⟩ := map i hi
      have hsub : (⟨f i, hs⟩ : ↥S) = u := Subtype.ext hfi
      rw [hgi, hsub]
    by_cases hleft : ∀ j₁ ≤ i, E (f i) (g j₁) ≠ true
    · left
      intro v hvT hcross
      obtain ⟨j, hj, hfj⟩ := order.leftPath.index (mem_sdiff.mpr ⟨v.property, hvT⟩)
      have hev : (e v : ℕ) = g j := by
        obtain ⟨hs, hgj⟩ := map j hj
        have hsub : (⟨f j, hs⟩ : ↥S) = v := Subtype.ext hfj
        rw [hgj, hsub]
      have hfg : E (f i) (g j) = true := by rwa [hfi, ← hev]
      have hle : j ≤ i + 1 := order.nextBound i hi j hj (Or.inl hfg)
      have hgt : i < j := by
        by_contra hji
        exact hleft j (Nat.le_of_not_lt hji) hfg
      have hEq : j = i + 1 := by omega
      rw [← hfi, ← hfj]
      exact (order.leftPath.edge i hi j hj).mpr hEq
    · push Not at hleft
      obtain ⟨j₁, hj₁, hfg₁⟩ := hleft
      have hright : ∀ j₂ ≤ i, E (g i) (f j₂) ≠ true := hno i hi ⟨j₁, hj₁, hfg₁⟩
      right
      intro v hvT hcross
      obtain ⟨j, hj, hfj⟩ := order.leftPath.index (mem_sdiff.mpr ⟨v.property, hvT⟩)
      have hgf : E (g i) (f j) = true := by rwa [← heu, hfj]
      have hle : j ≤ i + 1 := order.nextBound i hi j hj (Or.inr hgf)
      have hgt : i < j := by
        by_contra hji
        exact hright j (Nat.le_of_not_lt hji) hgf
      have hEq : j = i + 1 := by omega
      rw [← hfi, ← hfj]
      exact (order.leftPath.edge i hi j hj).mpr hEq
  refine ⟨hclash, ?_⟩
  obtain ⟨i, hi, ⟨j₁, hj₁, hfg⟩, ⟨j₂, hj₂, hgf⟩⟩ := hclash
  have hrt := order.roundTrip i hi j₁ (by omega) i hi j₂ (by omega) hfg hgf hj₁ hj₂
  omega

/-! ### 4. Complete Rigidity at `2 * m = q + 1` (`FlatExchangeTriangle.period_three` Regime) -/

private theorem chain_forward {E : CH.Digraph} {L : Finset ℕ} {f : ℕ → ℕ}
    (P : Chain E L f) {i : ℕ} : ∀ d : ℕ, i + d < L.card → Walk E L (f i) (f (i + d)) d
  | 0, _ => .refl _
  | d + 1, hd =>
    have hstep : E (f i) (f (i + 1)) = true := (P.edge i (by omega) (i + 1) (by omega)).mpr rfl
    have hrest : Walk E L (f (i + 1)) (f (i + 1 + d)) d := chain_forward P d (by omega)
    have hrew : i + 1 + d = i + (d + 1) := by omega
    .step (P.mem (by omega)) hstep (hrew ▸ hrest)

/-- At the boundary `2 * m = q + 1` (`3 ≤ q`), **every single one** of the `(2m)²` adjacency
entries of `E[(S \ T) ⊔ (T \ S)]` is uniquely forced: `f 0 → … → f (m - 1) → g 0 → … → g (m - 1) → f 0`
is a **chordless `(q+1)`-cycle** with zero other cross-arcs! -/
theorem exact_half_twin_cycle {q : ℕ} {E : CH.Digraph} {V S T : Finset ℕ}
    {f g : ℕ → ℕ} {p x : ℕ → ℝ}
    (hq : 3 ≤ q) (free : QFree E V q)
    (sv : S ⊆ V) (tv : T ⊆ V) (cover : V ⊆ S ∪ T)
    (e : ↥S ≃ ↥T) (fix : ∀ i : ↥S, (i : ℕ) ∈ T → (e i : ℕ) = i)
    (iso : ∀ i j : ↥S, E i j = E (e i) (e j))
    (hp_nn : ∀ i ∈ S, 0 ≤ p i) (hp_mass : realMass S p = 1)
    (hp_col : ∀ i ∈ S, realCol q E S p i ≤ 1)
    (hx_nn : ∀ i ∈ V, 0 ≤ x i) (hx_mass : realMass V x = 1)
    (hx_row : ∀ i ∈ V, 1 < realRow q E V x i)
    (order : CrossOrder q E S T f g)
    (map : ∀ i, i < (S \ T).card → ∃ hs : f i ∈ S, g i = (e ⟨f i, hs⟩ : ℕ))
    (half : 2 * (S \ T).card = q + 1) :
    let m := (S \ T).card
    (E (f (m - 1)) (g 0) = true ∧ E (g (m - 1)) (f 0) = true) ∧
      (∀ i < m, ∀ j < m, E (f i) (g j) = true ↔ i = m - 1 ∧ j = 0) ∧
      (∀ i < m, ∀ j < m, E (g i) (f j) = true ↔ i = m - 1 ∧ j = 0) := by
  intro m
  have hm2 : 2 ≤ m := by omega
  obtain ⟨⟨i₀, hi₀, ⟨j₁, hj₁, hfg₀⟩, ⟨j₂, hj₂, hgf₀⟩⟩, _⟩ :=
    forced_twin_clash_on_chain sv tv cover e fix iso hp_nn hp_mass hp_col hx_nn hx_mass hx_row order map
  have hrt₀ := order.roundTrip i₀ hi₀ j₁ (by omega) i₀ hi₀ j₂ (by omega) hfg₀ hgf₀ hj₁ hj₂
  have hi₀_eq : i₀ = m - 1 := by omega
  have hj₁_eq : j₁ = 0 := by omega
  have hj₂_eq : j₂ = 0 := by omega
  have hfg_end : E (f (m - 1)) (g 0) = true := by rwa [hi₀_eq, hj₁_eq] at hfg₀
  have hgf_end : E (g (m - 1)) (f 0) = true := by rwa [hi₀_eq, hj₂_eq] at hgf₀
  have hST_V : S \ T ⊆ V := sdiff_subset.trans sv
  have hTS_V : T \ S ⊆ V := sdiff_subset.trans tv
  have hm_eq : (T \ S).card = m := order.equalSize
  refine ⟨⟨hfg_end, hgf_end⟩, ?_, ?_⟩
  · intro i hi j hj
    constructor
    · intro hfg
      have hle : j ≤ i + 1 := order.nextBound i hi j hj (Or.inl hfg)
      by_cases hji : j ≤ i
      · have hrt := order.roundTrip i hi j hj (m - 1) (by omega) 0 (by omega) hfg hgf_end (by omega) (Nat.zero_le i)
        omega
      · have hEq : j = i + 1 := by omega
        subst hEq
        -- Short cycle of length m < q: f 0 →^i f i → g (i+1) →^(m-2-i) g (m-1) → f 0
        have hw1 : Walk E V (f 0) (f i) i := by
          have w := (chain_forward (i := 0) order.leftPath i (by omega)).mono hST_V
          have hidx : 0 + i = i := Nat.zero_add i
          rwa [hidx] at w
        have hw2 : Walk E V (g (i + 1)) (g (m - 1)) (m - 1 - (i + 1)) := by
          have w := (chain_forward (i := i + 1) order.rightPath (m - 1 - (i + 1)) (by omega)).mono hTS_V
          have hidx : i + 1 + (m - 1 - (i + 1)) = m - 1 := by omega
          rwa [hidx] at w
        have hg_mem : g (i + 1) ∈ V := hTS_V (order.rightPath.mem (by omega))
        have hf0_mem : f 0 ∈ V := hST_V (order.leftPath.mem (by omega))
        have hstep1 : Walk E V (f i) (g (m - 1)) (m - 1 - (i + 1) + 1) :=
          .step hg_mem hfg hw2
        have hcyc : Walk E V (f 0) (f 0) (i + (m - 1 - (i + 1) + 1) + 1) :=
          (hw1.append hstep1).snoc hf0_mem hgf_end
        exact (free (f 0) (i + (m - 1 - (i + 1) + 1) + 1) (by omega) (by omega) hcyc).elim
    · rintro ⟨rfl, rfl⟩
      exact hfg_end
  · intro i hi j hj
    constructor
    · intro hgf
      have hle : j ≤ i + 1 := order.nextBound i hi j hj (Or.inr hgf)
      by_cases hji : j ≤ i
      · have hrt := order.roundTrip (m - 1) (by omega) 0 (by omega) i hi j hj hfg_end hgf (Nat.zero_le i) (by omega)
        omega
      · have hEq : j = i + 1 := by omega
        subst hEq
        -- Short cycle of length m < q: g 0 →^i g i → f (i+1) →^(m-2-i) f (m-1) → g 0
        have hw1 : Walk E V (g 0) (g i) i := by
          have w := (chain_forward (i := 0) order.rightPath i (by omega)).mono hTS_V
          have hidx : 0 + i = i := Nat.zero_add i
          rwa [hidx] at w
        have hw2 : Walk E V (f (i + 1)) (f (m - 1)) (m - 1 - (i + 1)) := by
          have w := (chain_forward (i := i + 1) order.leftPath (m - 1 - (i + 1)) (by omega)).mono hST_V
          have hidx : i + 1 + (m - 1 - (i + 1)) = m - 1 := by omega
          rwa [hidx] at w
        have hf_mem : f (i + 1) ∈ V := hST_V (order.leftPath.mem (by omega))
        have hg0_mem : g 0 ∈ V := hTS_V (order.rightPath.mem (by omega))
        have hstep1 : Walk E V (g i) (f (m - 1)) (m - 1 - (i + 1) + 1) :=
          .step hf_mem hgf hw2
        have hcyc : Walk E V (g 0) (g 0) (i + (m - 1 - (i + 1) + 1) + 1) :=
          (hw1.append hstep1).snoc hg0_mem hfg_end
        exact (free (g 0) (i + (m - 1 - (i + 1) + 1) + 1) (by omega) (by omega) hcyc).elim
    · rintro ⟨rfl, rfl⟩
      exact hgf_end

/-! ### 5. Exact Endpoint Pressure Identity at `2 * m = q + 1` -/

/-- Plugging `exact_half_twin_cycle` into `FlatChildExchange.on_family`'s parent excess equation
isolates the entire positive surplus `c - 1 > 0` at the single entry vertex `g 0`: every other
vertex `g j` (`j ≥ 1`) contributes strictly negatively! In particular, `p (f 0) < q * p (f (m - 1))`
and `c - 1 ≤ x (g 0) * (q * p (f (m - 1)) - p (f 0))`. -/
theorem half_twin_endpoint_pressure {q : ℕ} {E : CH.Digraph} {V S T : Finset ℕ}
    {f g : ℕ → ℕ} {p x : ℕ → ℝ} {c : ℝ}
    (hq : 3 ≤ q) (free : QFree E V q)
    (sv : S ⊆ V) (tv : T ⊆ V) (cover : V ⊆ S ∪ T)
    (e : ↥S ≃ ↥T) (fix : ∀ i : ↥S, (i : ℕ) ∈ T → (e i : ℕ) = i)
    (iso : ∀ i j : ↥S, E i j = E (e i) (e j))
    (high : 1 < c)
    (hp_pos : ∀ i ∈ S, 0 < p i) (hp_mass : realMass S p = 1)
    (hp_col : ∀ i ∈ S, realCol q E S p i = 1)
    (hx_nn : ∀ i ∈ V, 0 ≤ x i) (hx_mass : realMass V x = 1)
    (hx_row : ∀ i ∈ V, realRow q E V x i = c)
    (bill : (∑ y ∈ V \ S, x y * ((q : ℝ) * realInW E S p y - 1)) = c - 1)
    (order : CrossOrder q E S T f g)
    (map : ∀ i, i < (S \ T).card → ∃ hs : f i ∈ S, g i = (e ⟨f i, hs⟩ : ℕ))
    (half : 2 * (S \ T).card = q + 1) :
    let m := (S \ T).card
    c - 1 ≤ x (g 0) * ((q : ℝ) * p (f (m - 1)) - p (f 0)) ∧
      p (f 0) < (q : ℝ) * p (f (m - 1)) := by
  classical
  intro m
  have hm2 : 2 ≤ m := by omega
  have hm_eq : (T \ S).card = m := order.equalSize
  have hx_strict : ∀ i ∈ V, 1 < realRow q E V x i := fun i hi => by rw [hx_row i hi]; exact high
  obtain ⟨⟨hfg_end, _⟩, hfg_iff, _⟩ :=
    exact_half_twin_cycle hq free sv tv cover e fix iso
      (fun i hi => (hp_pos i hi).le) hp_mass (fun i hi => (hp_col i hi).le)
      hx_nn hx_mass hx_strict order map half
  -- V \ S = T \ S since S ⊆ V, T ⊆ V, V ⊆ S ∪ T
  have hVS : V \ S = T \ S := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyV, hyS⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨(mem_union.mp (cover hyV)).resolve_left hyS, hyS⟩
    · intro hy
      obtain ⟨hyT, hyS⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨tv hyT, hyS⟩
  -- For every j < m, compute (q * realInW E S p (g j) - 1) by comparing with realCol q E S p (f j) = 1
  have hcoeff (j : ℕ) (hj : j < m) :
      (q : ℝ) * realInW E S p (g j) - 1 =
        (if j = 0 then (q : ℝ) * p (f (m - 1)) - p (f 0)
         else -((q : ℝ) * p (f (j - 1)) + p (f j))) := by
    have hfjS : f j ∈ S := (mem_sdiff.mp (order.leftPath.mem hj)).1
    have hcol_fj := hp_col (f j) hfjS
    change p (f j) + (q : ℝ) * realInW E S p (f j) = 1 at hcol_fj
    -- Split S = (S \ T) ∪ (S ∩ T): on S ∩ T, E w (g j) = E w (f j) by iso + fix!
    have hsplit (y : ℕ) :
        realInW E S p y = realInW E (S \ T) p y + realInW E (S ∩ T) p y := by
      unfold realInW
      rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
    have hcommon : realInW E (S ∩ T) p (g j) = realInW E (S ∩ T) p (f j) := by
      apply sum_congr rfl
      intro w hw
      obtain ⟨hwS, hwT⟩ := mem_inter.mp hw
      obtain ⟨hs, hgj⟩ := map j hj
      have hEq := iso ⟨w, hwS⟩ ⟨f j, hs⟩
      rw [fix ⟨w, hwS⟩ hwT, ← hgj] at hEq
      simp [hEq]
    -- Compute realInW E (S \ T) p (g j) and realInW E (S \ T) p (f j) over range m via f
    have hsum_ST (y : ℕ) :
        realInW E (S \ T) p y = ∑ i ∈ range m, if E (f i) y = true then p (f i) else 0 := by
      unfold realInW
      rw [← order.leftPath.span, sum_image (fun a ha b hb h => order.leftPath.injective ha hb h)]
    have hin_g : realInW E (S \ T) p (g j) = if j = 0 then p (f (m - 1)) else 0 := by
      rw [hsum_ST (g j)]
      by_cases hj0 : j = 0
      · subst hj0
        rw [ite_eq_left rfl]
        have hsingle : ∀ i ∈ range m,
            (if E (f i) (g 0) = true then p (f i) else 0) =
              if i = m - 1 then p (f i) else 0 := by
          intro i hi
          have him := mem_range.mp hi
          by_cases hEq : i = m - 1
          · rw [hEq, ite_eq_left hfg_end, ite_eq_left rfl]
          · have hno : E (f i) (g 0) ≠ true := fun h => hEq ((hfg_iff i him 0 (by omega)).mp h).1
            simp [hEq, hno]
        rw [sum_congr rfl hsingle]
        simp [show m - 1 ∈ range m from mem_range.mpr (by omega)]
      · rw [ite_eq_right hj0]
        apply sum_eq_zero
        intro i hi
        have him := mem_range.mp hi
        have hno : E (f i) (g j) ≠ true := fun h => hj0 ((hfg_iff i him j hj).mp h).2
        simp [hno]
    have hin_f : realInW E (S \ T) p (f j) = if j = 0 then 0 else p (f (j - 1)) := by
      rw [hsum_ST (f j)]
      by_cases hj0 : j = 0
      · subst hj0
        rw [ite_eq_left rfl]
        apply sum_eq_zero
        intro i hi
        have him := mem_range.mp hi
        have hno : E (f i) (f 0) ≠ true := fun h => by
          have := (order.leftPath.edge i him 0 (by omega)).mp h
          omega
        simp [hno]
      · rw [ite_eq_right hj0]
        have hsingle : ∀ i ∈ range m,
            (if E (f i) (f j) = true then p (f i) else 0) =
              if i = j - 1 then p (f i) else 0 := by
          intro i hi
          have him := mem_range.mp hi
          by_cases hEq : i = j - 1
          · subst hEq
            have hyes : E (f (j - 1)) (f j) = true :=
              (order.leftPath.edge (j - 1) (by omega) j hj).mpr (by omega)
            simp [hyes]
          · have hno : E (f i) (f j) ≠ true := fun h => by
              have := (order.leftPath.edge i him j hj).mp h
              omega
            simp [hEq, hno]
        rw [sum_congr rfl hsingle]
        simp [show j - 1 ∈ range m from mem_range.mpr (by omega)]
    rw [hsplit (g j), hcommon, hin_g]
    rw [hsplit (f j), hin_f] at hcol_fj
    by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte] at hcol_fj ⊢ <;> linarith
  -- Rewrite bill over range m via g
  have hspan_g : (range m).image g = T \ S := hm_eq ▸ order.rightPath.span
  have hinj_g : Set.InjOn g (range m) := hm_eq ▸ order.rightPath.injective
  have hbill_range :
      c - 1 = ∑ j ∈ range m, x (g j) * ((q : ℝ) * realInW E S p (g j) - 1) := by
    rw [← bill, hVS, ← hspan_g, sum_image (fun a ha b hb h => hinj_g ha hb h)]
  have hle_zero :
      c - 1 ≤ x (g 0) * ((q : ℝ) * p (f (m - 1)) - p (f 0)) := by
    rw [hbill_range]
    have hsplit0 : ∑ j ∈ range m, x (g j) * ((q : ℝ) * realInW E S p (g j) - 1) =
        x (g 0) * ((q : ℝ) * realInW E S p (g 0) - 1) +
          ∑ j ∈ (range m).erase 0, x (g j) * ((q : ℝ) * realInW E S p (g j) - 1) :=
      (add_sum_erase _ _ (mem_range.mpr (by omega))).symm
    rw [hsplit0, hcoeff 0 (by omega), ite_eq_left rfl]
    have hrest_nonpos :
        (∑ j ∈ (range m).erase 0, x (g j) * ((q : ℝ) * realInW E S p (g j) - 1)) ≤ 0 := by
      apply sum_nonpos
      intro j hj
      have hj0 : j ≠ 0 := (mem_erase.mp hj).1
      have hjm : j < m := mem_range.mp (mem_erase.mp hj).2
      rw [hcoeff j hjm, ite_eq_right hj0]
      have hxg : 0 ≤ x (g j) := hx_nn (g j) (tv (mem_sdiff.mp (order.rightPath.mem (by omega))).1)
      have hpf1 : 0 < p (f (j - 1)) := hp_pos _ (mem_sdiff.mp (order.leftPath.mem (by omega))).1
      have hpf2 : 0 < p (f j) := hp_pos _ (mem_sdiff.mp (order.leftPath.mem hjm)).1
      have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      exact mul_nonpos_of_nonneg_of_nonpos hxg (by nlinarith)
    linarith
  refine ⟨hle_zero, ?_⟩
  have hpos_prod : 0 < x (g 0) * ((q : ℝ) * p (f (m - 1)) - p (f 0)) := by linarith
  have hxg0 : 0 ≤ x (g 0) := hx_nn (g 0) (tv (mem_sdiff.mp (order.rightPath.mem (by omega))).1)
  have hdiff_pos : 0 < (q : ℝ) * p (f (m - 1)) - p (f 0) := by
    by_contra! hle
    exact hpos_prod.not_ge (mul_nonpos_of_nonneg_of_nonpos hxg0 hle)
  linarith

#print axioms selector_dual_col
#print axioms selector_dual_row
#print axioms twin_selector_dual_col
#print axioms twin_selector_dual_row
#print axioms forced_twin_clash_on_chain
#print axioms exact_half_twin_cycle
#print axioms half_twin_endpoint_pressure

end LeanCH.BR.Closure.TwinSelectorDual
