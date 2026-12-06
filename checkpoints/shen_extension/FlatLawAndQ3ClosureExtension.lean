import checkpoints.shen_extension.SharedArcPacketReturns
import checkpoints.shen_extension.CapstoneQ3AllIsoAndTradeClosure
import checkpoints.shen_extension.CatalogRuleRegistration

/-!
# `SharedArcPacketReturns.FlatLaw` Modularity & Diameter Floors, Single-Step `Marked` Saturation,
# and `q = 3` Exterior-Floor Upgrades (`5 ≤ |W|` on `P`-Petal & `4 ≤ |W|` on `θ = 1`)
# (`FlatLawAndQ3ClosureExtension.lean`)

Complete, zero-`sorry`, zero-`native_decide`, zero-`nlinarith`, `autoImplicit = false` Lean 4.35.0
module delivering Strike 10 Prongs 10A and 10B:

## Headline Results
1. **Prong 10A(i) — `SharedArcPacketReturns.FlatLaw` / `exact_parent` All-`q` Structural Obstructions:**
   - `flat_unit_card_mod_q`: for EVERY `q ≥ 2` (prime or composite) and EVERY `w : ℕ → ℚ` with
     `mass V w = 1` and `∀ i ∈ V, row q E V w i = 1`, **`(V.card : ZMod q) = 1`** (`q ∣ (V.card - 1)`).
   - `flat_unit_weighted_degree_identities`: exact identities
     `∑ j ∈ V, (inN E V j).card * w j = (V.card - 1) / q` and
     `∑ i ∈ V, (outN E V i).card * p i = (V.card - 1) / q`, forcing `1 ≤ d⁺(i)`, `1 ≤ d⁻(j)` (when
     `2 ≤ V.card`), and max/min degree bounds `(V.card - 1) ≤ q * d⁺(i)` and `q * d⁺(i') ≤ V.card - 1`.
   - `diam_addable_induced_q_path_and_card_gt_q_plus_one`: pure graph-theoretic law (zero weights) —
     every `QFree E V q` digraph (`2 ≤ q`) with `diam(E) ≤ q`, `¬BRsub.Sat q E V`, and `min d⁺ ≥ 1`
     contains an exact chordless induced `q`-path `b = f 0 → ... → f q = a` and satisfies **`q + 2 ≤ V.card`**.
   - `exact_parent_card_mod_and_ge_two_q_plus_one`: directly on `SharedArcPacketReturns.exact_parent`,
     forces **`(X.V.card : ZMod q) = 1`** AND **`2 * q + 1 ≤ X.V.card`** for ALL `q ≥ 2`!
   - `q2_diam_addable_card_ge_six` & `exact_parent_q2_card_ge_seven`: pure `q = 2` tournament-forcing
     (`6 ≤ V.card` for `QFree 2 + diam ≤ 2 + ¬Sat 2`), upgrading `exact_parent` at `q = 2` to **`7 ≤ X.V.card`**.
2. **Prong 10A(ii) — Universal Single-Step `Marked` Saturation & `m ≥ 2` `Trade` Locking:**
   - `capstone_single_step_singleton_saturated`: upgrades Module #21 (`capstone_singleton_trade_saturated`) —
     even a **SINGLE** periodic point `a` with `(RawRepairAlternative.gone a.val).card = 1` anywhere on
     a periodic `Marked` orbit forces global **`BRsub.Sat q E X.V ∧ ∀ u v ∈ X.V, E u v = X.D u v`**!
   - `marked_unsaturated_orbit_min_gone_and_period`: on EVERY unsaturated periodic `Marked` orbit
     (`ALL q ≥ 2`, MIXED `Iso` AND `Trade`), EVERY periodic point satisfies **`2 ≤ (gone a.val).card`**,
     **`4 ≤ Function.minimalPeriod go a.val`**, **`Even (Function.minimalPeriod go a.val)`**, and
     **`q + 3 ≤ X.V.card`**.
   - `q3_m2_unsaturated_card_ge_seven`: eliminates `X.V.card = 6` (`X.V = A ∪ B`) on EVERY `m = 2`
     unsaturated `q = 3` `Marked` orbit (`7 ≤ X.V.card`).
3. **Prong 10B — Complete `q = 3` Exterior Floor Upgrades (`4 ≤ |W|` on `θ = 1`, `5 ≤ |W|` on `P`-Petal, ALL `P, d ≥ 3`, ZERO `Sat 3`!):**
   - `q3_offset_theta1_four_le_W_card`: closes `|W| ≤ 3` on EVERY `BalancedOffsetOrbit 3 d 3 1 1`
     with `θ = 1` (`ALL d ≥ 3`, ZERO `Sat 3`!) via 3 exact 4-row linear Farkas certificates, proving
     **`4 ≤ W.card`** (hence `3 * d + 4 ≤ V.card`, `13 ≤ V.card` at `d = 3`).
   - `q3_petal_five_le_W_card`: closes `|W| = 4` on EVERY `BalancedOffsetOrbit 3 P 2 2 0`
     (`ALL P ≥ 3`, ZERO `Sat 3`!) via 6 exact integer Farkas certificates, upgrading Module #24's
     `4 ≤ W.card` to **`5 ≤ W.card`** (hence `2 * P + 5 ≤ V.card`, `11 ≤ V.card` at `P = 3`).
   - `capstone_q3_all_iso_master_dichotomy_v2`: upgraded Capstone `q = 3` all-`Iso` master dichotomy
     combining unconditional `BRsub.Sat 3 ∧ E = X.D` with `4 ≤ W.card` (`θ = 1`, `3 ≤ d ≤ 20`) and
     `5 ≤ W.card` (`m = 2, P = 3`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.FlatLawAndQ3ClosureExtension

open Finset Matrix BRq2 BRq3 BR45 WeightedSD WeightedArithmetic ShenCycleSuccessor
open FlatChildExchange FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation
open CapstoneIsoOrbitBridge CapstoneAllIsoSatAndEvenQClosure CapstoneTradeAndQ3SatClosure
open AllOddQPetalAndOffsetOrbitClosure CapstoneQ3AllIsoAndTradeClosure
open SharedArcPacketReturns
open scoped Matrix

private theorem bool_ite_t {α : Type*} {inst : Decidable ((true : Bool) = true)} (x y : α) :
    @ite α ((true : Bool) = true) inst x y = x := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact (h rfl).elim

private theorem bool_ite_f {α : Type*} {inst : Decidable ((false : Bool) = true)} (x y : α) :
    @ite α ((false : Bool) = true) inst x y = y := by
  cases inst with
  | isTrue h => exact Bool.noConfusion h
  | isFalse _ => rfl

private theorem eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim

/-! ### 1. Prong 10A(i) — `FlatLaw` / `exact_parent` Modularity, Weighted Degree, and Diameter Floors -/

section FlatLawObstructions

/-- **Universal All-`q` Modularity Law on Positive/Rational Flat Unit Rows:**
for EVERY `q` and EVERY `w : ℕ → ℚ` with `mass V w = 1` and
`∀ i ∈ V, WeightedSD.row q E V w i = 1`, **`(V.card : ZMod q) = 1`**! -/
theorem flat_unit_card_mod_q {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} (hmass : mass V w = 1)
    (hrows : ∀ i ∈ V, WeightedSD.row q E V w i = 1) :
    (V.card : ZMod q) = 1 := by
  classical
  let A : Matrix V V ℤ := fun i j => if E i.1 j.1 = true then 1 else 0
  let p : V → ℚ := fun i => w i.1
  have hp_eq : rationalMatrix q A *ᵥ p = fun _ => 1 := by
    funext i
    rw [rational_mulVec_apply]
    have hsum : ∑ j : V, (A i j : ℚ) * p j = outW E V w i.1 := by
      rw [outW, ← sum_coe_sort V]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [A, p]
      split_ifs <;> simp
    rw [hsum]
    exact hrows i.1 i.2
  let M := closedMatrix q A
  obtain ⟨z, hz⟩ := integer_numerators M p hp_eq
  let d : ℤ := M.det
  have hd_mod : (d : ZMod q) = 1 := det_mod q A
  have hz_row : ∀ i : V, z i + (q : ℤ) * ∑ j : V, A i j * z j = d := by
    intro i
    have hQ : ((z i + (q : ℤ) * ∑ j : V, A i j * z j : ℤ) : ℚ) = (d : ℚ) := by
      have hmul : (d : ℚ) * (p i + (q : ℚ) * ∑ j : V, (A i j : ℚ) * p j) = (d : ℚ) := by
        have h1 := congrFun hp_eq i
        rw [rational_mulVec_apply] at h1
        rw [h1, mul_one]
      have hlhs : ((z i + (q : ℤ) * ∑ j : V, A i j * z j : ℤ) : ℚ) =
          (d : ℚ) * (p i + (q : ℚ) * ∑ j : V, (A i j : ℚ) * p j) := by
        push_cast
        have htail : (d : ℚ) * ((q : ℚ) * ∑ j : V, (A i j : ℚ) * p j) =
            (q : ℚ) * ∑ j : V, (A i j : ℚ) * (z j : ℚ) := by
          rw [mul_left_comm, mul_sum]
          congr 1
          refine sum_congr rfl fun j _ => ?_
          rw [← hz j]
          ring
        rw [mul_add, hz i, htail]
      rw [hlhs, hmul]
    exact_mod_cast hQ
  have hz_mod : ∀ i : V, (z i : ZMod q) = 1 := by
    intro i
    have h := congrArg (Int.cast : ℤ → ZMod q) (hz_row i)
    push_cast at h
    rw [ZMod.natCast_self q, zero_mul, add_zero, hd_mod] at h
    exact h
  have hsum_z : ∑ i : V, z i = d := by
    have hQ : ((∑ i : V, z i : ℤ) : ℚ) = (d : ℚ) := by
      rw [Int.cast_sum]
      have hm : ∑ i : V, p i = 1 := by
        dsimp only [p]
        rw [sum_coe_sort V w]
        exact hmass
      calc ∑ i : V, (z i : ℚ)
          = ∑ i : V, (d : ℚ) * p i := sum_congr rfl fun i _ => (hz i).symm
        _ = (d : ℚ) * ∑ i : V, p i := (mul_sum _ _ _).symm
        _ = (d : ℚ) := by rw [hm, mul_one]
    exact_mod_cast hQ
  have hcast := congrArg (Int.cast : ℤ → ZMod q) hsum_z
  rw [Int.cast_sum, hd_mod] at hcast
  have hcard_eq : (∑ _i : V, (1 : ZMod q)) = (V.card : ZMod q) := by
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
  rw [sum_congr rfl fun i _ => hz_mod i, hcard_eq] at hcast
  exact hcast

/-- **Exact Weighted Degree Identities & Degree Floors on Positive Flat Unit Laws:**
summing `row q E V w i = 1` and `col q E V p i = 1` over `V` gives
`q * ∑ j ∈ V, d⁻(j) * w j = |V| - 1` and `q * ∑ i ∈ V, d⁺(i) * p i = |V| - 1`,
forcing `1 ≤ d⁺(i)`, `1 ≤ d⁻(j)` (when `2 ≤ |V|`), plus max and min degree bounds! -/
theorem flat_unit_weighted_degree_identities {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w p : ℕ → ℚ} (hpos : ∀ i ∈ V, 0 < w i ∧ 0 < p i)
    (hwm : mass V w = 1) (hpm : mass V p = 1)
    (hrows : ∀ i ∈ V, WeightedSD.row q E V w i = 1)
    (hcols : ∀ i ∈ V, WeightedSD.col q E V p i = 1) :
    (q : ℚ) * (∑ j ∈ V, ((inN E V j).card : ℚ) * w j) = (V.card : ℚ) - 1 ∧
    (q : ℚ) * (∑ i ∈ V, ((outN E V i).card : ℚ) * p i) = (V.card : ℚ) - 1 ∧
    (2 ≤ V.card → ∀ i ∈ V, 1 ≤ (outN E V i).card ∧ 1 ≤ (inN E V i).card) ∧
    (V.Nonempty → (∃ i ∈ V, V.card - 1 ≤ q * (outN E V i).card) ∧
      (∃ j ∈ V, V.card - 1 ≤ q * (inN E V j).card) ∧
      (∃ i ∈ V, q * (outN E V i).card ≤ V.card - 1) ∧
      (∃ j ∈ V, q * (inN E V j).card ≤ V.card - 1)) := by
  classical
  have hsum_rows : (q : ℚ) * (∑ j ∈ V, ((inN E V j).card : ℚ) * w j) = (V.card : ℚ) - 1 := by
    have h1 : ∑ i ∈ V, WeightedSD.row q E V w i = (V.card : ℚ) := by
      rw [sum_congr rfl fun i hi => hrows i hi, sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ i ∈ V, WeightedSD.row q E V w i =
        mass V w + (q : ℚ) * ∑ j ∈ V, ((inN E V j).card : ℚ) * w j := by
      simp only [WeightedSD.row, outW, sum_add_distrib, ← mul_sum]
      congr 1
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    rw [h2, hwm] at h1
    linarith
  have hsum_cols : (q : ℚ) * (∑ i ∈ V, ((outN E V i).card : ℚ) * p i) = (V.card : ℚ) - 1 := by
    have h1 : ∑ j ∈ V, WeightedSD.col q E V p j = (V.card : ℚ) := by
      rw [sum_congr rfl fun j hj => hcols j hj, sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ j ∈ V, WeightedSD.col q E V p j =
        mass V p + (q : ℚ) * ∑ i ∈ V, ((outN E V i).card : ℚ) * p i := by
      simp only [WeightedSD.col, inW, sum_add_distrib, ← mul_sum]
      congr 1
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    rw [h2, hpm] at h1
    linarith
  have hmindeg : 2 ≤ V.card → ∀ i ∈ V, 1 ≤ (outN E V i).card ∧ 1 ≤ (inN E V i).card := by
    intro hV2 i hiV
    obtain ⟨j, hjV, hji⟩ := Finset.exists_mem_ne (by omega : 1 < V.card) i
    have hwi_lt : w i < 1 := by
      have h1 := add_sum_erase V w hiV
      have h2 : w j ≤ ∑ k ∈ V.erase i, w k :=
        single_le_sum (fun k hk => (hpos k (mem_of_mem_erase hk)).1.le) (mem_erase.mpr ⟨hji, hjV⟩)
      have hjpos : 0 < w j := (hpos j hjV).1
      rw [show ∑ k ∈ V, w k = mass V w from rfl, hwm] at h1
      linarith
    have hpi_lt : p i < 1 := by
      have h1 := add_sum_erase V p hiV
      have h2 : p j ≤ ∑ k ∈ V.erase i, p k :=
        single_le_sum (fun k hk => (hpos k (mem_of_mem_erase hk)).2.le) (mem_erase.mpr ⟨hji, hjV⟩)
      have hjpos : 0 < p j := (hpos j hjV).2
      rw [show ∑ k ∈ V, p k = mass V p from rfl, hpm] at h1
      linarith
    constructor
    · by_contra h0
      have hout0 : outN E V i = ∅ := card_eq_zero.mp (by omega)
      have hzw : outW E V w i = 0 := by
        unfold outW
        refine sum_eq_zero fun v hv => ?_
        have hf : E i v = false := by
          cases h : E i v
          · rfl
          · have hm : v ∈ outN E V i := mem_outN.mpr ⟨hv, h⟩
            rw [hout0] at hm
            exact (notMem_empty v hm).elim
        rw [hf, bool_ite_f]
      have hr := hrows i hiV
      unfold WeightedSD.row at hr
      rw [hzw, mul_zero, add_zero] at hr
      linarith
    · by_contra h0
      have hin0 : inN E V i = ∅ := card_eq_zero.mp (by omega)
      have hzp : inW E V p i = 0 := by
        unfold inW
        refine sum_eq_zero fun v hv => ?_
        have hf : E v i = false := by
          cases h : E v i
          · rfl
          · have hm : v ∈ inN E V i := mem_inN.mpr ⟨hv, h⟩
            rw [hin0] at hm
            exact (notMem_empty v hm).elim
        rw [hf, bool_ite_f]
      have hc := hcols i hiV
      unfold WeightedSD.col at hc
      rw [hzp, mul_zero, add_zero] at hc
      linarith
  have havg : V.Nonempty →
      (∃ i ∈ V, V.card - 1 ≤ q * (outN E V i).card) ∧
      (∃ j ∈ V, V.card - 1 ≤ q * (inN E V j).card) ∧
      (∃ i ∈ V, q * (outN E V i).card ≤ V.card - 1) ∧
      (∃ j ∈ V, q * (inN E V j).card ≤ V.card - 1) := by
    intro hne
    have hV1 : 1 ≤ V.card := card_pos.mpr hne
    have hsub_cast : ((V.card - 1 : ℕ) : ℚ) = (V.card : ℚ) - 1 := by
      rw [Nat.cast_sub hV1, Nat.cast_one]
    have havg_gen : ∀ (f : ℕ → ℕ) (u : ℕ → ℚ),
        (∀ x ∈ V, 0 < u x) → mass V u = 1 →
        (q : ℚ) * (∑ x ∈ V, (f x : ℚ) * u x) = (V.card : ℚ) - 1 →
        (∃ x ∈ V, V.card - 1 ≤ q * f x) ∧ (∃ x ∈ V, q * f x ≤ V.card - 1) := by
      intro f u hupos hum heq
      have hsum_eq : ∑ x ∈ V, ((q * f x : ℕ) : ℚ) * u x = ((V.card - 1 : ℕ) : ℚ) := by
        rw [hsub_cast, ← heq, mul_sum]
        refine sum_congr rfl fun x _ => by push_cast; ring
      constructor
      · by_contra hall
        push Not at hall
        obtain ⟨x₀, hx₀⟩ := hne
        have hlt : ∑ x ∈ V, ((q * f x : ℕ) : ℚ) * u x < ∑ x ∈ V, ((V.card - 1 : ℕ) : ℚ) * u x := by
          refine sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_right (by exact_mod_cast (hall x hx).le) (hupos x hx).le)
            ⟨x₀, hx₀, mul_lt_mul_of_pos_right (by exact_mod_cast hall x₀ hx₀) (hupos x₀ hx₀)⟩
        rw [← mul_sum, show ∑ x ∈ V, u x = mass V u from rfl, hum, mul_one] at hlt
        linarith
      · by_contra hall
        push Not at hall
        obtain ⟨x₀, hx₀⟩ := hne
        have hlt : ∑ x ∈ V, ((V.card - 1 : ℕ) : ℚ) * u x < ∑ x ∈ V, ((q * f x : ℕ) : ℚ) * u x := by
          refine sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_right (by exact_mod_cast (hall x hx).le) (hupos x hx).le)
            ⟨x₀, hx₀, mul_lt_mul_of_pos_right (by exact_mod_cast hall x₀ hx₀) (hupos x₀ hx₀)⟩
        rw [← mul_sum, show ∑ x ∈ V, u x = mass V u from rfl, hum, mul_one] at hlt
        linarith
    have hout := havg_gen (fun i => (outN E V i).card) p (fun x hx => (hpos x hx).2) hpm hsum_cols
    have hin := havg_gen (fun j => (inN E V j).card) w (fun x hx => (hpos x hx).1) hwm hsum_rows
    exact ⟨hout.1, hin.1, hout.2, hin.2⟩
  exact ⟨hsum_rows, hsum_cols, hmindeg, havg⟩

private theorem walk_sub_local {E : CH.Digraph} {V : Finset ℕ} {f : ℕ → ℕ} {L : ℕ}
    (hfV : ∀ i ≤ L, f i ∈ V) (hfe : ∀ i < L, E (f i) (f (i + 1)) = true)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) :
    Walk E V (f a) (f b) (b - a) := by
  suffices h : ∀ d, ∀ a, a + d ≤ L → Walk E V (f a) (f (a + d)) d by
    simpa only [Nat.add_sub_cancel' hab] using h (b - a) a (by omega)
  intro d
  induction d with
  | zero => intro a _; simpa only [Nat.add_zero] using Walk.refl (f a)
  | succ d ih =>
    intro a had
    have w := Walk.step (hfV (a + 1) (by omega)) (hfe a (by omega)) (ih (a + 1) (by omega))
    simpa only [show a + 1 + d = a + (d + 1) by omega] using w

/-- **Pure Graph-Theoretic Induced `q`-Path & Order Floor `q + 2 ≤ V.card` (ALL `q ≥ 2`, ZERO Weights!):**
every `QFree E V q` digraph with `diam(E) ≤ q`, `¬BRsub.Sat q E V`, and min out-degree `≥ 1`
contains an exact chordless induced `q`-path `b = f 0 → ... → f q = a` whose endpoint `a` has all
its out-neighbors strictly outside the path, forcing **`q + 2 ≤ V.card`**. -/
theorem diam_addable_induced_q_path_and_card_gt_q_plus_one {q : ℕ} (hq : 2 ≤ q)
    {E : CH.Digraph} {V : Finset ℕ} (free : QFree E V q)
    (hdiam : ∀ u ∈ V, ∀ v ∈ V, v ∈ ball E V u q)
    (hunsat : ¬BRsub.Sat q E V)
    (hmindeg : ∀ u ∈ V, 1 ≤ (outN E V u).card) :
    ∃ (f : ℕ → ℕ), (∀ i ≤ q, f i ∈ V) ∧ (∀ i ≤ q, ∀ j ≤ q, f i = f j → i = j) ∧
      (∀ i < q, E (f i) (f (i + 1)) = true) ∧
      (∀ i ≤ q, ∀ j ≤ q, E (f i) (f j) = true → j = i + 1) ∧
      q + 2 ≤ V.card := by
  classical
  unfold BRsub.Sat at hunsat
  push Not at hunsat
  obtain ⟨b, hbV, a, haV, hab_false, ha_far⟩ := hunsat
  have hab : E a b = false := eq_false_of_ne_true hab_false
  obtain ⟨_, L, hLq, walk⟩ := mem_ball.mp (hdiam b hbV a haV)
  have hLeq : L = q := by
    by_contra hne
    exact ha_far (mem_ball.mpr ⟨haV, L, by omega, walk⟩)
  rw [hLeq] at walk
  obtain ⟨f, hf0, hfq, hfe⟩ := walk.toFun
  have hfV : ∀ i ≤ q, f i ∈ V := fun i hi => by
    by_cases hi0 : i = 0
    · rw [hi0, hf0]; exact hbV
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using (hfe (i - 1) (by omega)).1
  have hfe' : ∀ i < q, E (f i) (f (i + 1)) = true := fun i hi => (hfe i hi).2
  have hinj : ∀ i ≤ q, ∀ j ≤ q, f i = f j → i = j := by
    intro i hi j hj heq
    by_contra hne
    rcases lt_trichotomy i j with hij | rfl | hji
    · have wc := walk_sub_local hfV hfe' hij.le hj
      rw [← heq] at wc
      exact free (f i) (j - i) (by omega) (by omega) wc
    · exact hne rfl
    · have wc := walk_sub_local hfV hfe' hji.le hi
      rw [heq] at wc
      exact free (f j) (i - j) (by omega) (by omega) wc
  have hchordless : ∀ i ≤ q, ∀ j ≤ q, E (f i) (f j) = true → j = i + 1 := by
    intro i hi j hj harc
    by_contra hne
    rcases le_or_gt j i with hji | hij
    · by_cases heq : j = i
      · rw [heq] at harc
        exact loopfree free (by omega) (hfV i hi) harc
      · by_cases h0q : i = q ∧ j = 0
        · rw [h0q.1, h0q.2, hfq, hf0] at harc
          exact Bool.noConfusion (harc.symm.trans hab)
        · have wback := walk_sub_local hfV hfe' hji hi
          exact free (f i) (i - j + 1) (by omega) (by omega) (Walk.step (hfV j hj) harc wback)
    · have h2 : i + 2 ≤ j := by omega
      have w1 := walk_sub_local hfV hfe' (Nat.zero_le i) hi
      have w2 := walk_sub_local hfV hfe' hj le_rfl
      rw [hf0] at w1
      rw [hfq] at w2
      have wshort := w1.append (Walk.step (hfV j hj) harc w2)
      exact ha_far (mem_ball.mpr ⟨haV, i + (q - j + 1), by omega, wshort⟩)
  let P := (range (q + 1)).image f
  have hPsub : P ⊆ V := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hfV i (by have := mem_range.mp hi; omega)
  have hPcard : P.card = q + 1 := by
    rw [card_image_of_injOn (fun i hi j hj heq => hinj i (by have := mem_range.mp hi; omega) j (by have := mem_range.mp hj; omega) heq),
      card_range]
  obtain ⟨z, hz⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < 1) (hmindeg a haV))
  obtain ⟨hzV, haz⟩ := mem_outN.mp hz
  have hzNotP : z ∉ P := by
    intro hzP
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hzP
    have hjq : j ≤ q := by have := mem_range.mp hj; omega
    have hfq_arc : E (f q) (f j) = true := hfq.symm ▸ haz
    have hj_eq := hchordless q le_rfl j hjq hfq_arc
    omega
  have hcard_ge : q + 2 ≤ V.card := by
    have hsub : insert z P ⊆ V := insert_subset hzV hPsub
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hzNotP, hPcard] at hc
    omega
  exact ⟨f, hfV, hinj, hfe', hchordless, hcard_ge⟩

/-- **Pure `q = 2` Tournament-Forcing Law (`QFree 2 + diam ≤ 2 + ¬Sat 2 → 6 ≤ V.card`):**
every oriented (`QFree 2`) digraph on at most `5` vertices of diameter `≤ 2` is a tournament! -/
theorem q2_diam_addable_card_ge_six {E : CH.Digraph} {V : Finset ℕ}
    (free : QFree E V 2) (hdiam : ∀ u ∈ V, ∀ v ∈ V, v ∈ ball E V u 2)
    (hunsat : ¬BRsub.Sat 2 E V) : 6 ≤ V.card := by
  classical
  unfold BRsub.Sat at hunsat
  push Not at hunsat
  obtain ⟨b, hbV, a, haV, hab_false, ha_far⟩ := hunsat
  have hab : E a b = false := eq_false_of_ne_true hab_false
  have hne : a ≠ b := fun heq => ha_far (mem_ball.mpr ⟨haV, 0, by omega, heq ▸ Walk.refl a⟩)
  have hba : E b a = false := by
    cases h : E b a
    · rfl
    · exact (ha_far (mem_ball.mpr ⟨haV, 1, by omega, Walk.step haV h (Walk.refl a)⟩)).elim
  have hreach2 : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → E u v = false →
      ∃ z ∈ V, E u z = true ∧ E z v = true := by
    intro u hu v hv huv hnf
    obtain ⟨_, L, hL2, w⟩ := mem_ball.mp (hdiam u hu v hv)
    cases w with
    | refl => exact (huv rfl).elim
    | @step _ z _ m hzV huz rest =>
      cases rest with
      | refl => exact Bool.noConfusion (huz.symm.trans hnf)
      | @step _ y _ k hyV hzy rest2 =>
        cases rest2 with
        | refl => exact ⟨z, hzV, huz, hzy⟩
        | step _ _ _ => omega
  have hout_pos : 1 ≤ (outN E V a).card := by
    obtain ⟨z, hzV, haz, _⟩ := hreach2 a haV b hbV hne hab
    exact card_pos.mpr ⟨z, mem_outN.mpr ⟨hzV, haz⟩⟩
  have hin_pos : 1 ≤ (inN E V a).card := by
    obtain ⟨z, hzV, _, hza⟩ := hreach2 b hbV a haV hne.symm hba
    exact card_pos.mpr ⟨z, mem_inN.mpr ⟨hzV, hza⟩⟩
  have hdisj : Disjoint (outN E V a) (inN E V a) := by
    rw [disjoint_left]
    intro x hxO hxI
    exact digonfree free le_rfl haV (mem_outN.mp hxO).1 (mem_outN.mp hxO).2 (mem_inN.mp hxI).2
  have hsub_rem : outN E V a ∪ inN E V a ⊆ (V.erase a).erase b := by
    intro x hx
    have hxa : x ≠ a := fun heq => by
      rcases mem_union.mp hx with hO | hI
      · exact loopfree free (by omega) haV (heq ▸ (mem_outN.mp hO).2)
      · exact loopfree free (by omega) haV (heq ▸ (mem_inN.mp hI).2)
    have hxb : x ≠ b := fun heq => by
      rcases mem_union.mp hx with hO | hI
      · exact Bool.noConfusion ((heq ▸ (mem_outN.mp hO).2).symm.trans hab)
      · exact Bool.noConfusion ((heq ▸ (mem_inN.mp hI).2).symm.trans hba)
    have hxV : x ∈ V := by
      rcases mem_union.mp hx with hO | hI
      · exact (mem_outN.mp hO).1
      · exact (mem_inN.mp hI).1
    exact mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, hxV⟩⟩
  by_contra hle5
  have hrem_card : ((V.erase a).erase b).card = V.card - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hbV⟩), card_erase_of_mem haV]
    omega
  have hsum_le3 : (outN E V a).card + (inN E V a).card ≤ 3 := by
    have hc := card_le_card hsub_rem
    rw [card_union_of_disjoint hdisj, hrem_card] at hc
    omega
  have hcases : (outN E V a).card = 1 ∨ (inN E V a).card = 1 := by omega
  rcases hcases with hout1 | hin1
  · obtain ⟨x, hx_eq⟩ := card_eq_one.mp hout1
    have hxO : x ∈ outN E V a := hx_eq ▸ mem_singleton_self x
    obtain ⟨hxV, hax⟩ := mem_outN.mp hxO
    have hxa : x ≠ a := fun heq => loopfree free (by omega) haV (heq ▸ hax)
    have hxb : x ≠ b := fun heq => Bool.noConfusion ((heq ▸ hax).symm.trans hab)
    have hx_all : ∀ y ∈ V, y ≠ a → y ≠ x → E x y = true := by
      intro y hyV hya hyx
      have hay_f : E a y = false := by
        cases h : E a y
        · rfl
        · exact (hyx (mem_singleton.mp (hx_eq ▸ mem_outN.mpr ⟨hyV, h⟩))).elim
      obtain ⟨z, hzV, haz, hzy⟩ := hreach2 a haV y hyV hya.symm hay_f
      have hzx : z = x := mem_singleton.mp (hx_eq ▸ mem_outN.mpr ⟨hzV, haz⟩)
      exact hzx ▸ hzy
    have hbx_f : E b x = false := by
      cases h : E b x
      · rfl
      · exact (digonfree free le_rfl hxV hbV (hx_all b hbV hne.symm hxb.symm) h).elim
    obtain ⟨z, hzV, hbz, hzx⟩ := hreach2 b hbV x hxV hxb.symm hbx_f
    have hza : z = a := by
      by_contra hne_a
      have hzx_ne : z ≠ x := fun heq => loopfree free (by omega) hxV (heq ▸ hzx)
      exact digonfree free le_rfl hxV hzV (hx_all z hzV hne_a hzx_ne) hzx
    exact Bool.noConfusion ((hza ▸ hbz).symm.trans hba)
  · obtain ⟨x, hx_eq⟩ := card_eq_one.mp hin1
    have hxI : x ∈ inN E V a := hx_eq ▸ mem_singleton_self x
    obtain ⟨hxV, hxa_arc⟩ := mem_inN.mp hxI
    have hxa : x ≠ a := fun heq => loopfree free (by omega) haV (heq ▸ hxa_arc)
    have hxb : x ≠ b := fun heq => Bool.noConfusion ((heq ▸ hxa_arc).symm.trans hba)
    have hx_all : ∀ y ∈ V, y ≠ a → y ≠ x → E y x = true := by
      intro y hyV hya hyx
      have hya_f : E y a = false := by
        cases h : E y a
        · rfl
        · exact (hyx (mem_singleton.mp (hx_eq ▸ mem_inN.mpr ⟨hyV, h⟩))).elim
      obtain ⟨z, hzV, hyz, hza⟩ := hreach2 y hyV a haV hya hya_f
      have hzx : z = x := mem_singleton.mp (hx_eq ▸ mem_inN.mpr ⟨hzV, hza⟩)
      exact hzx ▸ hyz
    have hxb_f : E x b = false := by
      cases h : E x b
      · rfl
      · exact (digonfree free le_rfl hbV hxV (hx_all b hbV hne.symm hxb.symm) h).elim
    obtain ⟨z, hzV, hxz, hzb⟩ := hreach2 x hxV b hbV hxb hxb_f
    have hza : z = a := by
      by_contra hne_a
      have hzx_ne : z ≠ x := fun heq => loopfree free (by omega) hxV (heq ▸ hxz)
      exact digonfree free le_rfl hzV hxV (hx_all z hzV hne_a hzx_ne) hxz
    exact Bool.noConfusion ((hza ▸ hzb).symm.trans hab)

/-- **Direct `SharedArcPacketReturns.exact_parent` Order & Modularity Floor (`ALL q ≥ 2`):**
on EVERY equality-branch parent graph `E = graph X.D F` from `exact_parent`:
1. **`(X.V.card : ZMod q) = 1`** (`X.V.card % q = 1`),
2. **`2 * q + 1 ≤ X.V.card`** (eliminating `|V| = 1` and `|V| = q + 1` for ALL `q ≥ 2`!),
3. **`7 ≤ X.V.card`** whenever `q = 2`! -/
theorem exact_parent_card_mod_and_ge_two_q_plus_one {q n : ℕ} (X : ShortestCycleWeights.Model q n)
    (hq : 2 ≤ q) (small : SmallerSmallRow q X.V.card)
    {F B} (step : SharedArcBarrier.Boundary X F B)
    (least : ∀ M, SharedArcBarrier.Boundary X F M →
      (SharedArcBarrier.targets X.D X.V F B).card ≤ (SharedArcBarrier.targets X.D X.V F M).card)
    {H : Matrix X.V X.V ℝ}
    (inv : FiniteCutInverse.CommonInverse (realMatrix q (FirstPacketBarrier.graph X.D (insert B F)) X.V) H)
    (charge : ∀ a b : X.V, (a : ℕ) ∈ B → (b : ℕ) ∈ B → X.D a b = true →
      FirstPacketBarrier.graph X.D F a b = false → 1 ≤ (q : ℝ) * H b a)
    (a b : X.V) (ab : (a : ℕ) ∈ B) (bb : (b : ℕ) ∈ B) (ed : X.D a b = true)
    (off : FirstPacketBarrier.graph X.D F a b = false) (threshold : (q : ℝ) * H b a = 1) :
    (X.V.card : ZMod q) = 1 ∧ 2 * q + 1 ≤ X.V.card ∧ (q = 2 → 7 ≤ X.V.card) := by
  obtain ⟨_, _, ⟨w, p, hpos, hwm, hpm, hrows, hcols⟩, hdiam, hunsat, _, _⟩ :=
    exact_parent X hq small step least inv charge a b ab bb ed off threshold
  have hmod : (X.V.card : ZMod q) = 1 := flat_unit_card_mod_q hwm hrows
  have hV2 : 2 ≤ X.V.card := by
    have hne : (a : ℕ) ≠ (b : ℕ) := fun heq => loopfree X.free (by omega) a.property (heq ▸ ed)
    have hsub : ({(a : ℕ), (b : ℕ)} : Finset ℕ) ⊆ X.V :=
      insert_subset a.property (singleton_subset_iff.mpr b.property)
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hne]), card_singleton] at hc
    exact hc
  have hmindeg : ∀ u ∈ X.V, 1 ≤ (outN (FirstPacketBarrier.graph X.D F) X.V u).card := fun u hu =>
    ((flat_unit_weighted_degree_identities hpos hwm hpm hrows hcols).2.2.1 hV2 u hu).1
  have hfreeE : QFree (FirstPacketBarrier.graph X.D F) X.V q := PrivateArcEndpoints.graph_free X F
  obtain ⟨_, _, _, _, _, hgt⟩ :=
    diam_addable_induced_q_path_and_card_gt_q_plus_one hq hfreeE hdiam hunsat hmindeg
  have hmod_nat : X.V.card % q = 1 := by
    have : Fact (1 < q) := ⟨by omega⟩
    have h1 := congrArg ZMod.val hmod
    rw [ZMod.val_natCast, ZMod.val_one] at h1
    exact h1
  have hge2q1 : 2 * q + 1 ≤ X.V.card := by
    have hdiv := Nat.div_add_mod X.V.card q
    have hqge2 : 2 ≤ X.V.card / q := by
      by_contra hlt
      have hle1 : X.V.card / q ≤ 1 := by omega
      have hmul : q * (X.V.card / q) ≤ q * 1 := Nat.mul_le_mul_left q hle1
      omega
    have h2q : q * 2 ≤ q * (X.V.card / q) := Nat.mul_le_mul_left q hqge2
    omega
  refine ⟨hmod, hge2q1, fun hq2 => ?_⟩
  cases hq2
  have hge6 : 6 ≤ X.V.card := q2_diam_addable_card_ge_six hfreeE hdiam hunsat
  omega

end FlatLawObstructions

/-! ### 2. Prong 10A(ii) — Single-Step `Marked` Saturation & `m ≥ 2` `Trade` Locking -/

section MarkedTradeSaturation

/-- **UPGRADED SINGLE-STEP `m = 1` SATURATION (`ALL q ≥ 2`, MIXED `Iso`/`Trade` ORBITS):**
Even a **SINGLE** periodic point `a` with `(RawRepairAlternative.gone a.val).card = 1` anywhere on
a periodic `Marked` orbit (without needing `(gone (go a.val)).card = 1`!) forces global
**`BRsub.Sat q E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v`**! -/
theorem capstone_single_step_singleton_saturated {q n : ℕ} (X : ShortestCycleWeights.Model q n)
    (hq : 1 ≤ q) {F : MarkedCyclePeeling.Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat q (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (hCycle : ∀ s : PairedFamilyLoop.State F,
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.previous s) ∧
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.current s))
    (hMark : ∀ s : PairedFamilyLoop.State F,
      Marked (FirstPacketBarrier.graph X.D F) (PairedFamilyLoop.previous s)
        (PairedFamilyLoop.current s) (PairedFamilyLoop.current (go s)))
    (a : Function.periodicPts go)
    (hOneA : (RawRepairAlternative.gone a.val).card = 1) :
    let E := FirstPacketBarrier.graph X.D F
    BRsub.Sat q E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v := by
  intro E
  rcases FlatOrbitSaturation.frontier X hq go join sat with
    hsat | ⟨u, _, v, _, _, _, halt⟩
  · exact hsat
  · exfalso
    let A := PairedFamilyLoop.previous a.val
    let B := PairedFamilyLoop.current a.val
    let C := PairedFamilyLoop.current (go a.val)
    have hprevB : PairedFamilyLoop.previous (go a.val) = B := join a.val
    have hcardBA : (B \ A).card = 1 := by
      have h1 := card_sdiff_add_card_inter A B
      have h2 := card_sdiff_add_card_inter B A
      rw [inter_comm B A, (hCycle a.val).2.size] at h2
      rw [(hCycle a.val).1.size] at h1
      change (A \ B).card = 1 at hOneA
      omega
    have hb_mem : go a.val ∈ Function.periodicPts go := by
      obtain ⟨k, hk_pos, hka⟩ := a.property
      refine ⟨k, hk_pos, ?_⟩
      change go^[k] (go a.val) = go a.val
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact congrArg go hka
    let b : Function.periodicPts go := ⟨go a.val, hb_mem⟩
    have ha_alt := halt a
    have hb_alt := halt b
    obtain ⟨y, hyBC, hyNotA⟩ := marked_inter_not_subset (hMark a.val)
    have hyB : y ∈ B := (mem_inter.mp hyBC).1
    have hyC : y ∈ C := (mem_inter.mp hyBC).2
    have hyBA : y ∈ B \ A := mem_sdiff.mpr ⟨hyB, hyNotA⟩
    have kill_v_in_BA : ∀ x, x ∈ B \ A → x ∉ C → False := by
      intro x hxBA hxNotC
      obtain ⟨z, hz_eq⟩ := card_eq_one.mp hcardBA
      have hxz : x = z := mem_singleton.mp (hz_eq ▸ hxBA)
      have hyz : y = z := mem_singleton.mp (hz_eq ▸ hyBA)
      exact hxNotC ((hxz.trans hyz.symm) ▸ hyC)
    by_cases huA : u ∈ A
    · have hvNotA : v ∉ A := ha_alt.2.1.mp huA
      have hvB : v ∈ B := ha_alt.2.2.2.mpr hvNotA
      have hvNotC : v ∉ C := fun hvC => hb_alt.2.2.2.mp hvC (by rwa [hprevB])
      exact kill_v_in_BA v (mem_sdiff.mpr ⟨hvB, hvNotA⟩) hvNotC
    · have huB : u ∈ B := ha_alt.2.2.1.mpr huA
      have huNotC : u ∉ C := fun huC => hb_alt.2.2.1.mp huC (by rwa [hprevB])
      exact kill_v_in_BA u (mem_sdiff.mpr ⟨huB, huA⟩) huNotC

/-- **Universal Unsaturated `Marked`-Orbit Structural Floor (`ALL q ≥ 2`, MIXED `Iso`/`Trade`):**
Whenever `¬(BRsub.Sat q E X.V ∧ E = X.D)` on a periodic `Marked` orbit, EVERY periodic point `a`
must satisfy `2 ≤ (gone a.val).card`, `4 ≤ Function.minimalPeriod go a.val`,
`Even (Function.minimalPeriod go a.val)`, and `q + 3 ≤ X.V.card`! -/
theorem marked_unsaturated_orbit_min_gone_and_period {q n : ℕ} (X : ShortestCycleWeights.Model q n)
    (hq : 1 ≤ q) {F : MarkedCyclePeeling.Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat q (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (hCycle : ∀ s : PairedFamilyLoop.State F,
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.previous s) ∧
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.current s))
    (hMark : ∀ s : PairedFamilyLoop.State F,
      Marked (FirstPacketBarrier.graph X.D F) (PairedFamilyLoop.previous s)
        (PairedFamilyLoop.current s) (PairedFamilyLoop.current (go s)))
    (hunsat : ¬(BRsub.Sat q (FirstPacketBarrier.graph X.D F) X.V ∧
      ∀ u ∈ X.V, ∀ v ∈ X.V, FirstPacketBarrier.graph X.D F u v = X.D u v))
    (a : Function.periodicPts go) :
    2 ≤ (RawRepairAlternative.gone a.val).card ∧
    4 ≤ Function.minimalPeriod go a.val ∧
    Even (Function.minimalPeriod go a.val) ∧
    q + 3 ≤ X.V.card := by
  have hge3 : 3 ≤ Function.minimalPeriod go a.val := marked_minimalPeriod_ge_three go join hMark a
  have hne0 : (RawRepairAlternative.gone a.val).card ≠ 0 := by
    intro h0
    have hsub : PairedFamilyLoop.previous a.val ⊆ PairedFamilyLoop.current a.val :=
      sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
    have heq : PairedFamilyLoop.previous a.val = PairedFamilyLoop.current a.val :=
      eq_of_subset_of_card_le hsub (by rw [(hCycle a.val).1.size, (hCycle a.val).2.size])
    exact (mem_filter.mp a.val.property).2 heq
  have hne1 : (RawRepairAlternative.gone a.val).card ≠ 1 := fun h1 =>
    hunsat (capstone_single_step_singleton_saturated X hq go join sat hCycle hMark a h1)
  have hgone2 : 2 ≤ (RawRepairAlternative.gone a.val).card := by omega
  rcases FlatOrbitSaturation.frontier X hq go join sat with hsat | ⟨_, _, _, _, _, _, halt⟩
  · exact (hunsat hsat).elim
  · have heven : Even (Function.minimalPeriod go a.val) := (halt a).1
    have hge4 : 4 ≤ Function.minimalPeriod go a.val := by
      rcases heven with ⟨k, hk⟩
      omega
    have hAB_sub : PairedFamilyLoop.previous a.val ∪ PairedFamilyLoop.current a.val ⊆ X.V :=
      union_subset (hCycle a.val).1.sub (hCycle a.val).2.sub
    have hcard_u : (PairedFamilyLoop.previous a.val ∪ PairedFamilyLoop.current a.val).card =
        (RawRepairAlternative.gone a.val).card + (PairedFamilyLoop.current a.val).card :=
      (card_sdiff_add_card _ _).symm
    have hVge : q + 3 ≤ X.V.card := by
      have hc := card_le_card hAB_sub
      rw [hcard_u, (hCycle a.val).2.size] at hc
      omega
    exact ⟨hgone2, hge4, heven, hVge⟩

/-- **`q = 3, m = 2` Unsaturated `Marked`-Orbit Order Floor (`7 ≤ X.V.card`):**
eliminates `X.V.card = 6` (`X.V = A ∪ B`) on EVERY `m = 2` unsaturated `q = 3` `Marked` orbit! -/
theorem q3_m2_unsaturated_card_ge_seven {n : ℕ} (X : ShortestCycleWeights.Model 3 n)
    {F : MarkedCyclePeeling.Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat 3 (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (hCycle : ∀ s : PairedFamilyLoop.State F,
      Cycle (FirstPacketBarrier.graph X.D F) X.V 3 (PairedFamilyLoop.previous s) ∧
      Cycle (FirstPacketBarrier.graph X.D F) X.V 3 (PairedFamilyLoop.current s))
    (hMark : ∀ s : PairedFamilyLoop.State F,
      Marked (FirstPacketBarrier.graph X.D F) (PairedFamilyLoop.previous s)
        (PairedFamilyLoop.current s) (PairedFamilyLoop.current (go s)))
    (hunsat : ¬(BRsub.Sat 3 (FirstPacketBarrier.graph X.D F) X.V ∧
      ∀ u ∈ X.V, ∀ v ∈ X.V, FirstPacketBarrier.graph X.D F u v = X.D u v))
    (a : Function.periodicPts go)
    (hTwoA : (RawRepairAlternative.gone a.val).card = 2)
    (hTwoB : (RawRepairAlternative.gone (go a.val)).card = 2) :
    7 ≤ X.V.card := by
  classical
  let E := FirstPacketBarrier.graph X.D F
  have hfree : QFree E X.V 3 := PrivateArcEndpoints.graph_free X F
  have hge6 : 6 ≤ X.V.card :=
    (marked_unsaturated_orbit_min_gone_and_period X (by decide) go join sat hCycle hMark hunsat a).2.2.2
  by_contra hlt7
  have hV6 : X.V.card = 6 := by omega
  let A := PairedFamilyLoop.previous a.val
  let B := PairedFamilyLoop.current a.val
  let C := PairedFamilyLoop.current (go a.val)
  have hprevB : PairedFamilyLoop.previous (go a.val) = B := join a.val
  have hCA : Cycle E X.V 3 A := (hCycle a.val).1
  have hCB : Cycle E X.V 3 B := (hCycle a.val).2
  have hCC : Cycle E X.V 3 C := (hCycle (go a.val)).2
  have hAB_eq_V : A ∪ B = X.V := by
    apply eq_of_subset_of_card_le (union_subset hCA.sub hCB.sub)
    have hc := card_sdiff_add_card A B
    change (RawRepairAlternative.gone a.val).card + B.card = (A ∪ B).card at hc
    rw [hTwoA, hCB.size] at hc
    omega
  rcases FlatOrbitSaturation.frontier X (by decide) go join sat with hsat | ⟨u, _, v, _, _, _, halt⟩
  · exact hunsat hsat
  · have hb_mem : go a.val ∈ Function.periodicPts go := by
      obtain ⟨k, hk_pos, hka⟩ := a.property
      refine ⟨k, hk_pos, ?_⟩
      change go^[k] (go a.val) = go a.val
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact congrArg go hka
    let b : Function.periodicPts go := ⟨go a.val, hb_mem⟩
    have ha_alt := halt a
    have hb_alt := halt b
    obtain ⟨y, hyBC, hyNotA⟩ := marked_inter_not_subset (hMark a.val)
    have hyB : y ∈ B := (mem_inter.mp hyBC).1
    have hyC : y ∈ C := (mem_inter.mp hyBC).2
    -- Extract the alternating label x₀ ∈ (B \ A) \ C
    have hx₀_ex : ∃ x₀, x₀ ∈ B \ A ∧ x₀ ∉ C := by
      by_cases huA : u ∈ A
      · have hvNotA : v ∉ A := ha_alt.2.1.mp huA
        have hvB : v ∈ B := ha_alt.2.2.2.mpr hvNotA
        have hvNotC : v ∉ C := fun hvC => hb_alt.2.2.2.mp hvC (by rwa [hprevB])
        exact ⟨v, mem_sdiff.mpr ⟨hvB, hvNotA⟩, hvNotC⟩
      · have huB : u ∈ B := ha_alt.2.2.1.mpr huA
        have huNotC : u ∉ C := fun huC => hb_alt.2.2.1.mp huC (by rwa [hprevB])
        exact ⟨u, mem_sdiff.mpr ⟨huB, huA⟩, huNotC⟩
    obtain ⟨x₀, hx₀BA, hx₀NotC⟩ := hx₀_ex
    have hx₀B : x₀ ∈ B := (mem_sdiff.mp hx₀BA).1
    have hx₀NotA : x₀ ∉ A := (mem_sdiff.mp hx₀BA).2
    have hBA_card : (B \ A).card = 2 := by
      have h1 := card_sdiff_add_card_inter A B
      have h2 := card_sdiff_add_card_inter B A
      rw [inter_comm B A, hCB.size] at h2
      rw [hCA.size] at h1
      change (RawRepairAlternative.gone a.val).card + (A ∩ B).card = 4 at h1
      omega
    have hBC_card : (B \ C).card = 2 := by
      have h := hTwoB
      dsimp only [RawRepairAlternative.gone] at h
      rwa [hprevB] at h
    have hy_ne_x₀ : y ≠ x₀ := fun heq => hx₀NotC (heq ▸ hyC)
    have hBA_eq : B \ A = {x₀, y} :=
      (eq_of_subset_of_card_le
        (insert_subset hx₀BA (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hyB, hyNotA⟩)))
        (by rw [hBA_card, card_insert_of_notMem (by simp [hy_ne_x₀.symm]), card_singleton])).symm
    have hBC_erase_card : ((B \ C).erase x₀).card = 1 := by
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨hx₀B, hx₀NotC⟩), hBC_card]
    obtain ⟨z₁, hz₁_eq⟩ := card_eq_one.mp hBC_erase_card
    have hz₁_mem : z₁ ∈ (B \ C).erase x₀ := hz₁_eq ▸ mem_singleton_self z₁
    have hz₁_ne_x₀ : z₁ ≠ x₀ := (mem_erase.mp hz₁_mem).1
    have hz₁B : z₁ ∈ B := (mem_sdiff.mp (mem_erase.mp hz₁_mem).2).1
    have hz₁NotC : z₁ ∉ C := (mem_sdiff.mp (mem_erase.mp hz₁_mem).2).2
    have hz₁_ne_y : z₁ ≠ y := fun heq => hz₁NotC (heq ▸ hyC)
    have hz₁A : z₁ ∈ A := by
      by_contra hnotA
      have hm : z₁ ∈ B \ A := mem_sdiff.mpr ⟨hz₁B, hnotA⟩
      rw [hBA_eq, mem_insert, mem_singleton] at hm
      exact hm.elim hz₁_ne_x₀ hz₁_ne_y
    -- Therefore C = (A.erase z₁) ∪ {y} and A ∩ B = {z₁, z₂}!
    have hAinterB_card : (A ∩ B).card = 2 := by
      have h1 := card_sdiff_add_card_inter A B
      change (RawRepairAlternative.gone a.val).card + (A ∩ B).card = A.card at h1
      rw [hTwoA, hCA.size] at h1
      omega
    have hAB_erase_card : ((A ∩ B).erase z₁).card = 1 := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨hz₁A, hz₁B⟩), hAinterB_card]
    obtain ⟨z₂, hz₂_eq⟩ := card_eq_one.mp hAB_erase_card
    have hz₂_mem : z₂ ∈ (A ∩ B).erase z₁ := hz₂_eq ▸ mem_singleton_self z₂
    have hz₂_ne_z₁ : z₂ ≠ z₁ := (mem_erase.mp hz₂_mem).1
    have hz₂A : z₂ ∈ A := (mem_inter.mp (mem_erase.mp hz₂_mem).2).1
    have hz₂B : z₂ ∈ B := (mem_inter.mp (mem_erase.mp hz₂_mem).2).2
    have hz₂_ne_x₀ : z₂ ≠ x₀ := fun heq => hx₀NotA (heq ▸ hz₂A)
    have hz₂_ne_y : z₂ ≠ y := fun heq => hyNotA (heq ▸ hz₂A)
    have hB_eq : B = {x₀, y, z₁, z₂} :=
      (eq_of_subset_of_card_le
        (insert_subset hx₀B (insert_subset hyB (insert_subset hz₁B (singleton_subset_iff.mpr hz₂B))))
        (by
          rw [hCB.size, card_insert_of_notMem (by simp [hy_ne_x₀.symm, hz₁_ne_x₀.symm, hz₂_ne_x₀.symm]),
              card_insert_of_notMem (by simp [hz₁_ne_y.symm, hz₂_ne_y.symm]),
              card_insert_of_notMem (by simp [hz₂_ne_z₁.symm]), card_singleton])).symm
    have hC_eq : C = insert y (A.erase z₁) := by
      have hsub : C ⊆ insert y (A.erase z₁) := by
        intro w hwC
        have hwV : w ∈ A ∪ B := hAB_eq_V.symm ▸ hCC.sub hwC
        by_cases hwA : w ∈ A
        · exact mem_insert_of_mem (mem_erase.mpr ⟨fun heq => hz₁NotC (heq ▸ hwC), hwA⟩)
        · have hwBA : w ∈ B \ A := mem_sdiff.mpr ⟨(mem_union.mp hwV).resolve_left hwA, hwA⟩
          rw [hBA_eq, mem_insert, mem_singleton] at hwBA
          exact mem_insert.mpr (Or.inl (hwBA.resolve_left (fun heq => hx₀NotC (heq ▸ hwC))))
      refine eq_of_subset_of_card_le hsub ?_
      rw [hCC.size, card_insert_of_notMem (fun h => hyNotA (mem_of_mem_erase h)), card_erase_of_mem hz₁A, hCA.size]
    -- In A (chordless 4-cycle), z₁ has unique out-neighbor s⁺ ∈ A.erase z₁ and in-neighbor s⁻ ∈ A.erase z₁.
    -- In C = insert y (A.erase z₁), y MUST share the EXACT SAME s⁺ and s⁻!
    have hout_A_eq : ∀ w ∈ A.erase z₁, E w z₁ = true ↔ E w y = true := by
      intro w hw
      have hwA : w ∈ A := mem_of_mem_erase hw
      have hwC : w ∈ C := hC_eq ▸ mem_insert_of_mem hw
      have hA_split : (outN E A w).card = (outN E (A.erase z₁) w).card + (if E w z₁ = true then 1 else 0) := by
        have heq : outN E A w = if E w z₁ = true then insert z₁ (outN E (A.erase z₁) w) else outN E (A.erase z₁) w := by
          ext t; simp only [mem_outN]; split_ifs with h
          · simp only [mem_insert, mem_outN, mem_erase]
            constructor
            · rintro ⟨htA, hwt⟩
              by_cases htz : t = z₁
              · exact Or.inl htz
              · exact Or.inr ⟨⟨htz, htA⟩, hwt⟩
            · rintro (rfl | ⟨⟨_, htA⟩, hwt⟩)
              · exact ⟨hz₁A, h⟩
              · exact ⟨htA, hwt⟩
          · simp only [mem_outN, mem_erase]
            exact ⟨fun ⟨htA, hwt⟩ => ⟨⟨fun htz => h (htz ▸ hwt), htA⟩, hwt⟩, fun ⟨⟨_, htA⟩, hwt⟩ => ⟨htA, hwt⟩⟩
        rw [heq]; split_ifs
        · rw [card_insert_of_notMem (fun hm => (mem_erase.mp (mem_outN.mp hm).1).1 rfl)]
        · omega
      have hC_split : (outN E C w).card = (outN E (A.erase z₁) w).card + (if E w y = true then 1 else 0) := by
        have heq : outN E C w = if E w y = true then insert y (outN E (A.erase z₁) w) else outN E (A.erase z₁) w := by
          ext t; simp only [mem_outN, hC_eq, mem_insert]; split_ifs with h
          · simp only [mem_insert, mem_outN]
            constructor
            · rintro ⟨rfl | ht', hwt⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨ht', hwt⟩
            · rintro (rfl | ⟨ht', hwt⟩)
              · exact ⟨Or.inl rfl, h⟩
              · exact ⟨Or.inr ht', hwt⟩
          · simp only [mem_outN]
            exact ⟨fun ⟨ht, hwt⟩ => ⟨ht.resolve_left (fun hty => h (hty ▸ hwt)), hwt⟩,
              fun ⟨ht', hwt⟩ => ⟨Or.inr ht', hwt⟩⟩
        rw [heq]; split_ifs
        · rw [card_insert_of_notMem (fun hm => hyNotA (mem_of_mem_erase (mem_outN.mp hm).1))]
        · omega
      rw [hCA.heads w hwA] at hA_split
      rw [hCC.heads w hwC] at hC_split
      cases h1 : E w z₁ <;> cases h2 : E w y
      · simp
      · rw [h1, bool_ite_f] at hA_split; rw [h2, bool_ite_t] at hC_split; omega
      · rw [h1, bool_ite_t] at hA_split; rw [h2, bool_ite_f] at hC_split; omega
      · simp
    have hin_A_eq : ∀ w ∈ A.erase z₁, E z₁ w = true ↔ E y w = true := by
      intro w hw
      have hwA : w ∈ A := mem_of_mem_erase hw
      have hwC : w ∈ C := hC_eq ▸ mem_insert_of_mem hw
      have hA_split : (A.filter (fun t => E t w = true)).card =
          ((A.erase z₁).filter (fun t => E t w = true)).card + (if E z₁ w = true then 1 else 0) := by
        have heq : A.filter (fun t => E t w = true) =
            if E z₁ w = true then insert z₁ ((A.erase z₁).filter (fun t => E t w = true))
            else (A.erase z₁).filter (fun t => E t w = true) := by
          ext t; simp only [mem_filter]; split_ifs with h
          · simp only [mem_insert, mem_filter, mem_erase]
            constructor
            · rintro ⟨htA, htw⟩
              by_cases htz : t = z₁
              · exact Or.inl htz
              · exact Or.inr ⟨⟨htz, htA⟩, htw⟩
            · rintro (rfl | ⟨⟨_, htA⟩, htw⟩)
              · exact ⟨hz₁A, h⟩
              · exact ⟨htA, htw⟩
          · simp only [mem_filter, mem_erase]
            exact ⟨fun ⟨htA, htw⟩ => ⟨⟨fun htz => h (htz ▸ htw), htA⟩, htw⟩, fun ⟨⟨_, htA⟩, htw⟩ => ⟨htA, htw⟩⟩
        rw [heq]; split_ifs
        · rw [card_insert_of_notMem (fun hm => (mem_erase.mp (mem_filter.mp hm).1).1 rfl)]
        · omega
      have hC_split : (C.filter (fun t => E t w = true)).card =
          ((A.erase z₁).filter (fun t => E t w = true)).card + (if E y w = true then 1 else 0) := by
        have heq : C.filter (fun t => E t w = true) =
            if E y w = true then insert y ((A.erase z₁).filter (fun t => E t w = true))
            else (A.erase z₁).filter (fun t => E t w = true) := by
          ext t; simp only [mem_filter, hC_eq, mem_insert]; split_ifs with h
          · simp only [mem_insert, mem_filter]
            constructor
            · rintro ⟨rfl | ht', htw⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨ht', htw⟩
            · rintro (rfl | ⟨ht', htw⟩)
              · exact ⟨Or.inl rfl, h⟩
              · exact ⟨Or.inr ht', htw⟩
          · simp only [mem_filter]
            exact ⟨fun ⟨ht, htw⟩ => ⟨ht.resolve_left (fun hty => h (hty ▸ htw)), htw⟩,
              fun ⟨ht', htw⟩ => ⟨Or.inr ht', htw⟩⟩
        rw [heq]; split_ifs
        · rw [card_insert_of_notMem (fun hm => hyNotA (mem_of_mem_erase (mem_filter.mp hm).1))]
        · omega
      have hA_in : (A.filter (fun t => E t w = true)).card = 1 := hCA.incoming w hwA
      have hC_in : (C.filter (fun t => E t w = true)).card = 1 := hCC.incoming w hwC
      rw [hA_in] at hA_split
      rw [hC_in] at hC_split
      cases h1 : E z₁ w <;> cases h2 : E y w
      · simp
      · rw [h1, bool_ite_f] at hA_split; rw [h2, bool_ite_t] at hC_split; omega
      · rw [h1, bool_ite_t] at hA_split; rw [h2, bool_ite_f] at hC_split; omega
      · simp
    -- Apply to z₂ ∈ A.erase z₁ inside B = {x₀, y, z₁, z₂}!
    have hz₂_er : z₂ ∈ A.erase z₁ := mem_erase.mpr ⟨hz₂_ne_z₁, hz₂A⟩
    by_cases h1 : E z₂ z₁ = true
    · have h2 : E z₂ y = true := (hout_A_eq z₂ hz₂_er).mp h1
      have hle := hCB.heads z₂ hz₂B
      have hsub : ({z₁, y} : Finset ℕ) ⊆ outN E B z₂ :=
        insert_subset (mem_outN.mpr ⟨hz₁B, h1⟩) (singleton_subset_iff.mpr (mem_outN.mpr ⟨hyB, h2⟩))
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hz₁_ne_y]), card_singleton, hle] at hc
      omega
    · by_cases h2 : E z₁ z₂ = true
      · have h3 : E y z₂ = true := (hin_A_eq z₂ hz₂_er).mp h2
        have hle : (B.filter (fun t => E t z₂ = true)).card = 1 := hCB.incoming z₂ hz₂B
        have hsub : ({z₁, y} : Finset ℕ) ⊆ B.filter (fun t => E t z₂ = true) :=
          insert_subset (mem_filter.mpr ⟨hz₁B, h2⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hyB, h3⟩))
        have hc := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hz₁_ne_y]), card_singleton, hle] at hc
        omega
      · have h1' : E z₂ y ≠ true := fun h => h1 ((hout_A_eq z₂ hz₂_er).mpr h)
        have h2' : E y z₂ ≠ true := fun h => h2 ((hin_A_eq z₂ hz₂_er).mpr h)
        obtain ⟨o, ho⟩ := card_pos.mp (by rw [hCB.heads z₂ hz₂B]; omega : 0 < (outN E B z₂).card)
        obtain ⟨hoB, hz₂o⟩ := mem_outN.mp ho
        have ho_eq : o = x₀ := by
          rw [hB_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hoB
          rcases hoB with rfl | rfl | rfl | rfl
          · rfl
          · exact (h1' hz₂o).elim
          · exact (h1 hz₂o).elim
          · exact (loopfree hfree (by omega) (hCB.sub hz₂B) hz₂o).elim
        have hBin1 : (B.filter (fun t => E t z₂ = true)).card = 1 := hCB.incoming z₂ hz₂B
        obtain ⟨i, hi⟩ := card_pos.mp (by rw [hBin1]; omega : 0 < (B.filter (fun t => E t z₂ = true)).card)
        obtain ⟨hiB, hiz₂⟩ := mem_filter.mp hi
        have hi_eq : i = x₀ := by
          rw [hB_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hiB
          rcases hiB with rfl | rfl | rfl | rfl
          · rfl
          · exact (h2' hiz₂).elim
          · exact (h2 hiz₂).elim
          · exact (loopfree hfree (by omega) (hCB.sub hz₂B) hiz₂).elim
        exact digonfree hfree (by omega) (hCB.sub hz₂B) (hCB.sub hx₀B) (ho_eq ▸ hz₂o) (hi_eq ▸ hiz₂)

end MarkedTradeSaturation

/-! ### 3. Prong 10B — `4 ≤ W.card` on `θ = 1` & `5 ≤ W.card` on `P`-Petal (`ALL d, P ≥ 3`, ZERO `Sat`!) -/

section Q3ExteriorCardUpgrades

private theorem q3_no_cycle3 {E : CH.Digraph} {V : Finset ℕ} (free : QFree E V 3)
    {a b c : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : E a b = true) (hbc : E b c = true) (hca : E c a = true) : False :=
  free a 3 (by decide) le_rfl (Walk.step hb hab (Walk.step hc hbc (Walk.step ha hca (Walk.refl a))))

private theorem q3_no_cycle2 {E : CH.Digraph} {V : Finset ℕ} (free : QFree E V 3)
    {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hab : E a b = true) (hba : E b a = true) : False :=
  digonfree free (by omega) ha hb hab hba

private theorem outW_split_orbit {q P m k r₀ : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit q P m k r₀ E V W B f) (w : ℕ → ℚ) (u : ℕ) :
    outW E V w u = (∑ t ∈ range P, ∑ i ∈ range m, if E u (f t i) = true then w (f t i) else 0) +
      outW E W w u := by
  unfold outW
  exact O.sum_V_split (fun v => if E u v = true then w v else 0)

private theorem outW_petals_sym_le {q P m k r₀ : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {w : ℕ → ℚ}
    (hw_sym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i)) {u : ℕ} (huW : u ∈ W) :
    (∑ t ∈ range P, ∑ i ∈ range m, if E u (f t i) = true then w (f t i) else 0) =
      (P : ℚ) * ∑ i ∈ range m, if E u (f 0 i) = true then w (f 0 i) else 0 := by
  have h1 : ∀ t ∈ range P, (∑ i ∈ range m, if E u (f t i) = true then w (f t i) else 0) =
      ∑ i ∈ range m, if E u (f 0 i) = true then w (f 0 i) else 0 := by
    intro t ht
    refine sum_congr rfl fun i hi => ?_
    rw [O.inW t (mem_range.mp ht) i (mem_range.mp hi) u huW, hw_sym t (mem_range.mp ht) i (mem_range.mp hi)]
  rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul]

/-- **PRONG 10B(ii) HEADLINE (`4 ≤ W.card` ON EVERY `θ = 1` `BalancedOffsetOrbit 3 d 3 1 1`, ALL `d ≥ 3`, ZERO `Sat`!):**
Closes `|W| = 0, 1, 2, 3` unconditionally via 3 exact 4-row linear Farkas certificates, forcing
**`4 ≤ W.card`** (and `3 * d + 4 ≤ V.card`) whenever `¬WeightedSD.SmallRow 3 E V`! -/
theorem q3_offset_theta1_four_le_W_card {d : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 d 3 1 1 E V W B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    (hshort : E (f 0 2) (f 1 0) = true) (hbad : ¬WeightedSD.SmallRow 3 E V) :
    4 ≤ W.card := by
  classical
  have hd := O.hP
  have hdQ : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  obtain ⟨hdisjW_ab, _, hne_fn⟩ := q3_offset_theta1_disjoint_W_and_mass_bound O free small hshort
  obtain ⟨hUb_ne, hVb_ne⟩ := hne_fn hbad
  -- Prove U_a is also nonempty directly (via smallRow_of_disjoint_unit_out_pairs!)
  have hUa_ne : (outN E W (f 0 0)).Nonempty := by
    by_contra hemp
    apply hbad
    refine smallRow_of_disjoint_unit_out_pairs (q := 3) (d := d)
      (a := fun t => f t 0) (b := fun t => f t 1) (by decide) hd
      (fun t ht => O.f_mem_V ht (by omega)) (fun t ht => O.f_mem_V ht (by omega))
      (fun s hs t ht h => (O.f_inj hs ht (by omega) (by omega) h).1)
      (fun s hs t ht h => (O.f_inj hs ht (by omega) (by omega) h).1)
      (fun s hs t ht h => by have := (O.f_inj hs ht (by omega) (by omega) h).2; omega)
      (fun t ht u huV htu => ?_)
    by_cases huW : u ∈ W
    · have h0u : E (f 0 0) u = true := (O.outW t ht 0 (by omega) u huW).symm.trans htu
      exact (hemp ⟨u, mem_outN.mpr ⟨huW, h0u⟩⟩).elim
    · obtain ⟨s, hs, j, hj, rfl⟩ := (O.mem_V_cases huV).resolve_right huW
      by_cases hst : s = t
      · rw [hst] at htu
        have hch := ((O.chain t ht).edge 0 (by rw [O.card t ht]; omega) j (by rw [O.card t ht]; omega)).mp htu
        rw [hst, hch]
      · exfalso
        have h01 : E (f 0 0) (f 1 j) = true :=
          (O.cross_sym t ht s hs (Ne.symm hst) 0 (by omega) j hj).symm.trans htu
        have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) (by omega) hj h01
        omega
  -- Construct symmetric positive strict witness w
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  have hz_pos := strict_positive_of_proper_smallRow (small.induced free) z hz_nn hz_strict
  let w := BalancedOffsetOrbit.symWeight 3 d W f z
  have hw_pos : ∀ v ∈ V, 0 < w v := O.symWeight_pos hz_pos
  have hw_sym : ∀ t < d, ∀ i < 3, w (f t i) = w (f 0 i) := fun t ht i hi => O.symWeight_petal_eq z ht hi
  have hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v := O.symWeight_strict hz_strict
  let a := w (f 0 0); let b := w (f 0 1); let c := w (f 0 2); let M := mass V w
  have ha : 0 < a := hw_pos _ (O.f_mem_V (by omega) (by omega))
  have hb : 0 < b := hw_pos _ (O.f_mem_V (by omega) (by omega))
  have hc : 0 < c := hw_pos _ (O.f_mem_V (by omega) (by omega))
  have h3a_le : 3 * a ≤ (d : ℚ) * a := mul_le_mul_of_nonneg_right hdQ ha.le
  have h3b_le : 3 * b ≤ (d : ℚ) * b := mul_le_mul_of_nonneg_right hdQ hb.le
  have h3c_le : 3 * c ≤ (d : ℚ) * c := mul_le_mul_of_nonneg_right hdQ hc.le
  have hM_eq : M = (d : ℚ) * a + (d : ℚ) * b + (d : ℚ) * c + mass W w := by
    change mass V w = _
    rw [O.sym_mass hw_sym, sum_range_succ, sum_range_succ, sum_range_one]; ring
  -- Exact petal rows for f 0 0, f 0 1, f 0 2 (fully distributed in d*a, d*b, d*c!)
  have hrow_a0 : M < a + 3 * b + 3 * outW E W w (f 0 0) := by
    have hst := hw_strict (f 0 0) (O.f_mem_V (by omega) (by omega))
    rw [O.sym_row_general hw_sym (i := 0) (by omega), Nat.cast_ofNat] at hst
    have hcr : (∑ j ∈ range 3, if E (f 0 0) (f 1 j) = true then w (f 0 j) else 0) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hf : E (f 0 0) (f 1 j) = false := by
        cases h : E (f 0 0) (f 1 j); · rfl
        · exfalso; have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) (by omega) (mem_range.mp hj) h; omega
      rw [hf, bool_ite_f]
    rw [hcr, mul_zero, add_zero] at hst
    have h1 : (if (0 : ℕ) + 1 < 3 then w (f 0 (0 + 1)) else 0) = b := by simp [b]
    rw [h1, ← outW_eq_mass] at hst
    change M < _ at hst
    linarith
  have hrow_b0 : M < b + 3 * c + 3 * ((d : ℚ) * a) - 3 * a + 3 * outW E W w (f 0 1) := by
    have hst := hw_strict (f 0 1) (O.f_mem_V (by omega) (by omega))
    rw [O.sym_row_general hw_sym (i := 1) (by omega), Nat.cast_ofNat] at hst
    have hcr : (∑ j ∈ range 3, if E (f 0 1) (f 1 j) = true then w (f 0 j) else 0) = a := by
      rw [sum_range_succ, sum_range_succ, sum_range_one]
      have h10 : E (f 0 1) (f 1 0) = true := O.bridge_in 0 (by omega) 1 (by omega) (by omega)
      have h11 : E (f 0 1) (f 1 1) = false := by
        cases h : E (f 0 1) (f 1 1); · rfl
        · exfalso; have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) (by omega) (by omega) h; omega
      have h12 : E (f 0 1) (f 1 2) = false := by
        cases h : E (f 0 1) (f 1 2); · rfl
        · exfalso; have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) (by omega) (by omega) h; omega
      rw [h10, h11, h12, bool_ite_t, bool_ite_f, bool_ite_f]; ring
    have h1 : (if (1 : ℕ) + 1 < 3 then w (f 0 (1 + 1)) else 0) = c := by simp [c]
    rw [hcr, h1, ← outW_eq_mass] at hst
    have hexp : 3 * ((d : ℚ) - 1) * a = 3 * ((d : ℚ) * a) - 3 * a := by ring
    change M < _ at hst
    linarith
  have hrow_c0 : M < c + 3 * ((d : ℚ) * a) - 3 * a + 3 * ((d : ℚ) * b) - 3 * b + 3 * outW E W w (f 0 2) := by
    have hst := hw_strict (f 0 2) (O.f_mem_V (by omega) (by omega))
    rw [O.sym_row_general hw_sym (i := 2) (by omega), Nat.cast_ofNat] at hst
    have hcr : (∑ j ∈ range 3, if E (f 0 2) (f 1 j) = true then w (f 0 j) else 0) = a + b := by
      rw [sum_range_succ, sum_range_succ, sum_range_one]
      have h21 : E (f 0 2) (f 1 1) = true := O.bridge_out 0 (by omega) 1 (by omega) (by omega)
      have h22 : E (f 0 2) (f 1 2) = false := by
        cases h : E (f 0 2) (f 1 2); · rfl
        · exfalso; have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) (by omega) (by omega) h; omega
      rw [hshort, h21, h22, bool_ite_t, bool_ite_t, bool_ite_f]; ring
    have h1 : (if (2 : ℕ) + 1 < 3 then w (f 0 (2 + 1)) else 0) = 0 := by simp
    rw [hcr, h1, ← outW_eq_mass] at hst
    have hexp : 3 * ((d : ℚ) - 1) * (a + b) = 3 * ((d : ℚ) * a) - 3 * a + 3 * ((d : ℚ) * b) - 3 * b := by ring
    change M < _ at hst
    linarith
  -- Helper: row bound on any u ∈ W (fully distributed!)
  have hrow_W : ∀ u ∈ W, M < w u +
      3 * ((d : ℚ) * (if E u (f 0 0) = true then a else 0) +
           (d : ℚ) * (if E u (f 0 1) = true then b else 0) +
           (d : ℚ) * (if E u (f 0 2) = true then c else 0) + outW E W w u) := by
    intro u huW
    have hst := hw_strict u (O.ext_sub_V huW)
    unfold WeightedSD.row at hst
    rw [Nat.cast_ofNat, outW_split_orbit O w u, outW_petals_sym_le O hw_sym huW,
      sum_range_succ, sum_range_succ, sum_range_one] at hst
    have hdist : (d : ℚ) * ((if E u (f 0 0) = true then a else 0) +
        (if E u (f 0 1) = true then b else 0) + (if E u (f 0 2) = true then c else 0)) =
        (d : ℚ) * (if E u (f 0 0) = true then a else 0) +
        (d : ℚ) * (if E u (f 0 1) = true then b else 0) +
        (d : ℚ) * (if E u (f 0 2) = true then c else 0) := by ring
    linarith
  -- Partition W by U = U_a ∪ U_b and V_ext = V_a ∪ V_b ∪ V_c
  let U := W.filter (fun u => E (f 0 0) u = true ∨ E (f 0 1) u = true)
  let Vext := W.filter (fun u => E u (f 0 0) = true ∨ E u (f 0 1) = true ∨ E u (f 0 2) = true)
  have hU_sub : U ⊆ W := filter_subset _ W
  have hVext_sub : Vext ⊆ W := filter_subset _ W
  have hdisj_UV : Disjoint U Vext := by
    rw [disjoint_left]
    intro u huU huV
    have h3 := hdisjW_ab u (mem_filter.mp huU).1 (mem_filter.mp huU).2
    rcases (mem_filter.mp huV).2 with h | h | h
    · exact Bool.noConfusion (h.symm.trans h3.1)
    · exact Bool.noConfusion (h.symm.trans h3.2.1)
    · exact Bool.noConfusion (h.symm.trans h3.2.2)
  have hU_ne : U.Nonempty := by
    obtain ⟨u, hu⟩ := hUb_ne
    exact ⟨u, mem_filter.mpr ⟨(mem_outN.mp hu).1, Or.inr (mem_outN.mp hu).2⟩⟩
  have hVext_ne : Vext.Nonempty := by
    obtain ⟨v, hv⟩ := hVb_ne
    exact ⟨v, mem_filter.mpr ⟨(mem_inN.mp hv).1, Or.inr (Or.inl (mem_inN.mp hv).2)⟩⟩
  have hUV_le_W : U.card + Vext.card ≤ W.card := by
    have h := card_le_card (union_subset hU_sub hVext_sub)
    rwa [card_union_of_disjoint hdisj_UV] at h
  have hW2 : 2 ≤ W.card := by
    have h1 := card_pos.mpr hU_ne; have h2 := card_pos.mpr hVext_ne; omega
  have hno_edge_b : ∀ x ∈ W, ∀ y ∈ W, E (f 0 1) x = true → E y (f 0 1) = true → E x y = false := by
    intro x hx y hy hbx hyb
    cases h : E x y
    · rfl
    · exact (q3_no_cycle3 free (O.f_mem_V (by omega) (by omega)) (O.ext_sub_V hx) (O.ext_sub_V hy) hbx h hyb).elim
  have hno_edge_a : ∀ x ∈ W, ∀ y ∈ W, E (f 0 0) x = true → E y (f 0 0) = true → E x y = false := by
    intro x hx y hy hax hya
    cases h : E x y
    · rfl
    · exact (q3_no_cycle3 free (O.f_mem_V (by omega) (by omega)) (O.ext_sub_V hx) (O.ext_sub_V hy) hax h hya).elim
  have hno_edge_c : ∀ x ∈ W, ∀ y ∈ W, E (f 0 2) x = true → E y (f 0 2) = true → E x y = false := by
    intro x hx y hy hcx hyc
    cases h : E x y
    · rfl
    · exact (q3_no_cycle3 free (O.f_mem_V (by omega) (by omega)) (O.ext_sub_V hx) (O.ext_sub_V hy) hcx h hyc).elim
  have hnotVext_arcs : ∀ u ∈ W, u ∉ Vext →
      E u (f 0 0) = false ∧ E u (f 0 1) = false ∧ E u (f 0 2) = false := by
    intro u huW huNot
    refine ⟨?_, ?_, ?_⟩
    · cases h : E u (f 0 0)
      · rfl
      · exact (huNot (mem_filter.mpr ⟨huW, Or.inl h⟩)).elim
    · cases h : E u (f 0 1)
      · rfl
      · exact (huNot (mem_filter.mpr ⟨huW, Or.inr (Or.inl h)⟩)).elim
    · cases h : E u (f 0 2)
      · rfl
      · exact (huNot (mem_filter.mpr ⟨huW, Or.inr (Or.inr h)⟩)).elim
  -- Helper: if u ∈ W \ Vext has outN E W u ⊆ {y}, then E u y = true and M < w u + 3 * w y!
  have hforce_single : ∀ {u y : ℕ}, u ∈ W → y ∈ W → u ∉ Vext →
      (∀ z ∈ W, E u z = true → z = y) → E u y = true ∧ M < w u + 3 * w y := by
    intro u y huW hyW huNot hsub
    have h3 := hnotVext_arcs u huW huNot
    have hr := hrow_W u huW
    rw [h3.1, h3.2.1, h3.2.2, bool_ite_f, bool_ite_f, bool_ite_f, mul_zero] at hr
    have hout_eq : outW E W w u = if E u y = true then w y else 0 := by
      unfold outW
      rw [← add_sum_erase W _ hyW]
      have hrest : ∑ z ∈ W.erase y, (if E u z = true then w z else 0) = 0 := by
        refine sum_eq_zero fun z hz => ?_
        have hf : E u z = false := by
          cases h : E u z; · rfl
          · exact ((mem_erase.mp hz).1 (hsub z (mem_of_mem_erase hz) h)).elim
        rw [hf, bool_ite_f]
      rw [hrest, add_zero]
    rw [hout_eq] at hr
    have huy : E u y = true := by
      cases h : E u y
      · rw [h, bool_ite_f] at hr
        have hwu_le : w u ≤ mass W w := single_le_sum (fun x hx => (hw_pos x (O.ext_sub_V hx)).le) huW
        linarith
      · rfl
    rw [huy, bool_ite_t] at hr
    exact ⟨huy, by linarith⟩
  by_contra hlt4
  have hW23 : W.card = 2 ∨ W.card = 3 := by omega
  rcases hW23 with hW2_eq | hW3_eq
  · -- Eliminate |W| = 2: U = {u}, Vext = {v}, E u v = false => outW u = 0!
    have hU1 : U.card = 1 := by have := card_pos.mpr hU_ne; have := card_pos.mpr hVext_ne; omega
    have hV1 : Vext.card = 1 := by have := card_pos.mpr hU_ne; have := card_pos.mpr hVext_ne; omega
    obtain ⟨u, hu_eq⟩ := card_eq_one.mp hU1
    obtain ⟨v, hv_eq⟩ := card_eq_one.mp hV1
    have huU : u ∈ U := hu_eq ▸ mem_singleton_self u
    have hvV : v ∈ Vext := hv_eq ▸ mem_singleton_self v
    have huW : u ∈ W := hU_sub huU
    have hvW : v ∈ W := hVext_sub hvV
    have huv_ne : u ≠ v := fun heq => disjoint_left.mp hdisj_UV huU (heq ▸ hvV)
    have hW_eq : W = {u, v} :=
      (eq_of_subset_of_card_le
        (insert_subset huW (singleton_subset_iff.mpr hvW))
        (by rw [hW2_eq, card_insert_of_notMem (by simp [huv_ne]), card_singleton])).symm
    have hu_b : E (f 0 1) u = true := by
      obtain ⟨x, hx⟩ := hUb_ne
      have hxU : x ∈ U := mem_filter.mpr ⟨(mem_outN.mp hx).1, Or.inr (mem_outN.mp hx).2⟩
      exact (mem_singleton.mp (hu_eq ▸ hxU)) ▸ (mem_outN.mp hx).2
    have hv_b : E v (f 0 1) = true := by
      obtain ⟨x, hx⟩ := hVb_ne
      have hxV : x ∈ Vext := mem_filter.mpr ⟨(mem_inN.mp hx).1, Or.inr (Or.inl (mem_inN.mp hx).2)⟩
      exact (mem_singleton.mp (hv_eq ▸ hxV)) ▸ (mem_inN.mp hx).2
    have huv_f : E u v = false := hno_edge_b u huW v hvW hu_b hv_b
    have hu_notV : u ∉ Vext := disjoint_left.mp hdisj_UV huU
    have h3 := hnotVext_arcs u huW hu_notV
    have hr := hrow_W u huW
    rw [h3.1, h3.2.1, h3.2.2, bool_ite_f, bool_ite_f, bool_ite_f, mul_zero] at hr
    have hout0 : outW E W w u = 0 := by
      unfold outW
      rw [hW_eq, sum_pair huv_ne, eq_false_of_ne_true (loopfree free (by omega) (O.ext_sub_V huW)),
        huv_f, bool_ite_f, bool_ite_f, add_zero]
    rw [hout0] at hr
    have hwu_le : w u ≤ mass W w := single_le_sum (fun x hx => (hw_pos x (O.ext_sub_V hx)).le) huW
    linarith
  · -- Eliminate |W| = 3 via the 3 exact 4-row Farkas certificates!
    have hUpos : 1 ≤ U.card := card_pos.mpr hU_ne
    have hVpos : 1 ≤ Vext.card := card_pos.mpr hVext_ne
    have h3cases : (U.card = 1 ∧ Vext.card = 1) ∨ (U.card = 2 ∧ Vext.card = 1) ∨ (U.card = 1 ∧ Vext.card = 2) := by omega
    rcases h3cases with ⟨hU1, hV1⟩ | ⟨hU2, hV1⟩ | ⟨hU1, hV2⟩
    · -- Case 1: U = {u}, Vext = {v}, W = {u, z, v}
      obtain ⟨u, hu_eq⟩ := card_eq_one.mp hU1
      obtain ⟨v, hv_eq⟩ := card_eq_one.mp hV1
      have huU : u ∈ U := hu_eq ▸ mem_singleton_self u
      have hvV : v ∈ Vext := hv_eq ▸ mem_singleton_self v
      have huW : u ∈ W := hU_sub huU; have hvW : v ∈ W := hVext_sub hvV
      have huv_ne : u ≠ v := fun heq => disjoint_left.mp hdisj_UV huU (heq ▸ hvV)
      have hrem1 : (W \ (U ∪ Vext)).card = 1 := by
        have h := card_sdiff_add_card_eq_card (union_subset hU_sub hVext_sub)
        rw [card_union_of_disjoint hdisj_UV, hU1, hV1, hW3_eq] at h; omega
      obtain ⟨z₀, hz₀_eq⟩ := card_eq_one.mp hrem1
      have hz₀_mem : z₀ ∈ W \ (U ∪ Vext) := hz₀_eq ▸ mem_singleton_self z₀
      have hz₀W : z₀ ∈ W := (mem_sdiff.mp hz₀_mem).1
      have hz₀_notU : z₀ ∉ U := fun h => (mem_sdiff.mp hz₀_mem).2 (mem_union_left _ h)
      have hz₀_notV : z₀ ∉ Vext := fun h => (mem_sdiff.mp hz₀_mem).2 (mem_union_right _ h)
      have hzu : z₀ ≠ u := fun heq => hz₀_notU (heq ▸ huU)
      have hzv : z₀ ≠ v := fun heq => hz₀_notV (heq ▸ hvV)
      have hW_eq : W = {u, z₀, v} :=
        (eq_of_subset_of_card_le
          (insert_subset huW (insert_subset hz₀W (singleton_subset_iff.mpr hvW)))
          (by
            rw [hW3_eq, card_insert_of_notMem (by simp [hzu.symm, huv_ne]),
                card_insert_of_notMem (by simp [hzv]), card_singleton])).symm
      have hmassW : mass W w = w u + w z₀ + w v := by
        unfold mass
        rw [hW_eq, sum_insert (by simp [hzu.symm, huv_ne]), sum_pair hzv]; ring
      have hu_b : E (f 0 1) u = true := by
        obtain ⟨x, hx⟩ := hUb_ne
        have hxU : x ∈ U := mem_filter.mpr ⟨(mem_outN.mp hx).1, Or.inr (mem_outN.mp hx).2⟩
        exact (mem_singleton.mp (hu_eq ▸ hxU)) ▸ (mem_outN.mp hx).2
      have hv_b : E v (f 0 1) = true := by
        obtain ⟨x, hx⟩ := hVb_ne
        have hxV : x ∈ Vext := mem_filter.mpr ⟨(mem_inN.mp hx).1, Or.inr (Or.inl (mem_inN.mp hx).2)⟩
        exact (mem_singleton.mp (hv_eq ▸ hxV)) ▸ (mem_inN.mp hx).2
      have huv_f : E u v = false := hno_edge_b u huW v hvW hu_b hv_b
      obtain ⟨huz, hrow_u⟩ := hforce_single huW hz₀W (disjoint_left.mp hdisj_UV huU) fun x hxW hux => by
        rw [hW_eq, mem_insert, mem_insert, mem_singleton] at hxW
        rcases hxW with rfl | rfl | rfl
        · exact (loopfree free (by omega) (O.ext_sub_V huW) hux).elim
        · rfl
        · exact Bool.noConfusion (hux.symm.trans huv_f)
      have hzu_f : E z₀ u = false := by
        cases h : E z₀ u; · rfl
        · exact (q3_no_cycle2 free (O.ext_sub_V huW) (O.ext_sub_V hz₀W) huz h).elim
      obtain ⟨hzv_arc, hrow_z⟩ := hforce_single hz₀W hvW hz₀_notV fun x hxW hzx => by
        rw [hW_eq, mem_insert, mem_insert, mem_singleton] at hxW
        rcases hxW with rfl | rfl | rfl
        · exact Bool.noConfusion (hzx.symm.trans hzu_f)
        · exact (loopfree free (by omega) (O.ext_sub_V hz₀W) hzx).elim
        · rfl
      have hvz_f : E v z₀ = false := by
        cases h : E v z₀; · rfl
        · exact (q3_no_cycle2 free (O.ext_sub_V hz₀W) (O.ext_sub_V hvW) hzv_arc h).elim
      have hvu_f : E v u = false := by
        cases h : E v u; · rfl
        · exact (q3_no_cycle3 free (O.ext_sub_V huW) (O.ext_sub_V hz₀W) (O.ext_sub_V hvW) huz hzv_arc h).elim
      have hrow_v : M < w v + 3 * ((d : ℚ) * a) + 3 * ((d : ℚ) * b) + 3 * ((d : ℚ) * c) := by
        have hr := hrow_W v hvW
        have hout0 : outW E W w v = 0 := by
          unfold outW
          rw [hW_eq, sum_insert (by simp [hzu.symm, huv_ne]), sum_pair hzv,
            hvu_f, hvz_f, eq_false_of_ne_true (loopfree free (by omega) (O.ext_sub_V hvW)),
            bool_ite_f, bool_ite_f, bool_ite_f]; ring
        rw [hout0, add_zero] at hr
        have hle_a : (d : ℚ) * (if E v (f 0 0) = true then a else 0) ≤ (d : ℚ) * a :=
          mul_le_mul_of_nonneg_left (by split_ifs <;> linarith) (by linarith)
        have hle_b : (d : ℚ) * (if E v (f 0 1) = true then b else 0) ≤ (d : ℚ) * b := by
          rw [hv_b, bool_ite_t]
        have hle_c : (d : ℚ) * (if E v (f 0 2) = true then c else 0) ≤ (d : ℚ) * c :=
          mul_le_mul_of_nonneg_left (by split_ifs <;> linarith) (by linarith)
        linarith
      have hout_a0 : outW E W w (f 0 0) ≤ w u := by
        unfold outW
        rw [hW_eq, sum_insert (by simp [hzu.symm, huv_ne]), sum_pair hzv]
        have hz_f : E (f 0 0) z₀ = false := by
          cases h : E (f 0 0) z₀
          · rfl
          · exact (hz₀_notU (mem_filter.mpr ⟨hz₀W, Or.inl h⟩)).elim
        have hv_f : E (f 0 0) v = false := by
          cases h : E (f 0 0) v
          · rfl
          · exact (disjoint_left.mp hdisj_UV (mem_filter.mpr ⟨hvW, Or.inl h⟩) hvV).elim
        rw [hz_f, hv_f, bool_ite_f, bool_ite_f]
        split_ifs <;> linarith [hw_pos u (O.ext_sub_V huW)]
      linarith
    · -- Case 2: |U| = 2, |Vext| = 1, W = {u₁, u₂, v}
      obtain ⟨v, hv_eq⟩ := card_eq_one.mp hV1
      have hvV : v ∈ Vext := hv_eq ▸ mem_singleton_self v
      have hvW : v ∈ W := hVext_sub hvV
      obtain ⟨u₁, hu₁_out⟩ := hUb_ne
      have hu₁W : u₁ ∈ W := (mem_outN.mp hu₁_out).1
      have hu₁_b : E (f 0 1) u₁ = true := (mem_outN.mp hu₁_out).2
      have hu₁U : u₁ ∈ U := mem_filter.mpr ⟨hu₁W, Or.inr hu₁_b⟩
      have hU_er : (U.erase u₁).card = 1 := by rw [card_erase_of_mem hu₁U, hU2]
      obtain ⟨u₂, hu₂_eq⟩ := card_eq_one.mp hU_er
      have hu₂_mem : u₂ ∈ U.erase u₁ := hu₂_eq ▸ mem_singleton_self u₂
      have hu₂_ne_u₁ : u₂ ≠ u₁ := (mem_erase.mp hu₂_mem).1
      have hu₂U : u₂ ∈ U := mem_of_mem_erase hu₂_mem
      have hu₂W : u₂ ∈ W := hU_sub hu₂U
      have hu₁_ne_v : u₁ ≠ v := fun heq => disjoint_left.mp hdisj_UV hu₁U (heq ▸ hvV)
      have hu₂_ne_v : u₂ ≠ v := fun heq => disjoint_left.mp hdisj_UV hu₂U (heq ▸ hvV)
      have hW_eq : W = {u₁, u₂, v} :=
        (eq_of_subset_of_card_le
          (insert_subset hu₁W (insert_subset hu₂W (singleton_subset_iff.mpr hvW)))
          (by
            rw [hW3_eq, card_insert_of_notMem (by simp [hu₂_ne_u₁.symm, hu₁_ne_v]),
                card_insert_of_notMem (by simp [hu₂_ne_v]), card_singleton])).symm
      have hmassW : mass W w = w u₁ + w u₂ + w v := by
        unfold mass
        rw [hW_eq, sum_insert (by simp [hu₂_ne_u₁.symm, hu₁_ne_v]), sum_pair hu₂_ne_v]; ring
      have hv_b : E v (f 0 1) = true := by
        obtain ⟨x, hx⟩ := hVb_ne
        have hxV : x ∈ Vext := mem_filter.mpr ⟨(mem_inN.mp hx).1, Or.inr (Or.inl (mem_inN.mp hx).2)⟩
        exact (mem_singleton.mp (hv_eq ▸ hxV)) ▸ (mem_inN.mp hx).2
      have hu₁v_f : E u₁ v = false := hno_edge_b u₁ hu₁W v hvW hu₁_b hv_b
      obtain ⟨hu₁u₂, hrow_u₁⟩ := hforce_single hu₁W hu₂W (disjoint_left.mp hdisj_UV hu₁U) fun x hxW hu₁x => by
        rw [hW_eq, mem_insert, mem_insert, mem_singleton] at hxW
        rcases hxW with rfl | rfl | rfl
        · exact (loopfree free (by omega) (O.ext_sub_V hu₁W) hu₁x).elim
        · rfl
        · exact Bool.noConfusion (hu₁x.symm.trans hu₁v_f)
      have hu₂u₁_f : E u₂ u₁ = false := by
        cases h : E u₂ u₁; · rfl
        · exact (q3_no_cycle2 free (O.ext_sub_V hu₁W) (O.ext_sub_V hu₂W) hu₁u₂ h).elim
      obtain ⟨hu₂v, hrow_u₂⟩ := hforce_single hu₂W hvW (disjoint_left.mp hdisj_UV hu₂U) fun x hxW hu₂x => by
        rw [hW_eq, mem_insert, mem_insert, mem_singleton] at hxW
        rcases hxW with rfl | rfl | rfl
        · exact Bool.noConfusion (hu₂x.symm.trans hu₂u₁_f)
        · exact (loopfree free (by omega) (O.ext_sub_V hu₂W) hu₂x).elim
        · rfl
      have hu₂_notb : E (f 0 1) u₂ = false := by
        cases h : E (f 0 1) u₂; · rfl
        · exact Bool.noConfusion (hu₂v.symm.trans (hno_edge_b u₂ hu₂W v hvW h hv_b))
      have hu₂_a : E (f 0 0) u₂ = true := by
        rcases (mem_filter.mp hu₂U).2 with ha2 | hb2
        · exact ha2
        · exact Bool.noConfusion (hb2.symm.trans hu₂_notb)
      have hv_nota : E v (f 0 0) = false := by
        cases h : E v (f 0 0); · rfl
        · exact Bool.noConfusion (hu₂v.symm.trans (hno_edge_a u₂ hu₂W v hvW hu₂_a h))
      have hvu₂_f : E v u₂ = false := by
        cases h : E v u₂; · rfl
        · exact (q3_no_cycle2 free (O.ext_sub_V hu₂W) (O.ext_sub_V hvW) hu₂v h).elim
      have hvu₁_f : E v u₁ = false := by
        cases h : E v u₁; · rfl
        · exact (q3_no_cycle3 free (O.ext_sub_V hu₁W) (O.ext_sub_V hu₂W) (O.ext_sub_V hvW) hu₁u₂ hu₂v h).elim
      have hrow_v : M < w v + 3 * ((d : ℚ) * b) + 3 * ((d : ℚ) * c) := by
        have hr := hrow_W v hvW
        have hout0 : outW E W w v = 0 := by
          unfold outW
          rw [hW_eq, sum_insert (by simp [hu₂_ne_u₁.symm, hu₁_ne_v]), sum_pair hu₂_ne_v,
            hvu₁_f, hvu₂_f, eq_false_of_ne_true (loopfree free (by omega) (O.ext_sub_V hvW)),
            bool_ite_f, bool_ite_f, bool_ite_f]; ring
        rw [hout0, add_zero, hv_nota, bool_ite_f, mul_zero, zero_add] at hr
        have hle_b : (d : ℚ) * (if E v (f 0 1) = true then b else 0) ≤ (d : ℚ) * b := by
          rw [hv_b, bool_ite_t]
        have hle_c : (d : ℚ) * (if E v (f 0 2) = true then c else 0) ≤ (d : ℚ) * c :=
          mul_le_mul_of_nonneg_left (by split_ifs <;> linarith) (by linarith)
        linarith
      have hout_b0 : outW E W w (f 0 1) = w u₁ := by
        unfold outW
        rw [hW_eq, sum_insert (by simp [hu₂_ne_u₁.symm, hu₁_ne_v]), sum_pair hu₂_ne_v]
        have hv_notb_in : E (f 0 1) v = false := by
          cases h : E (f 0 1) v; · rfl
          · exact (disjoint_left.mp hdisj_UV (mem_filter.mpr ⟨hvW, Or.inr h⟩) hvV).elim
        rw [hu₁_b, hu₂_notb, hv_notb_in, bool_ite_t, bool_ite_f, bool_ite_f]; ring
      rw [hout_b0] at hrow_b0
      linarith
    · -- Case 3: |U| = 1, |Vext| = 2, W = {u, v₁, v₂}
      obtain ⟨u, hu_eq⟩ := card_eq_one.mp hU1
      have huU : u ∈ U := hu_eq ▸ mem_singleton_self u
      have huW : u ∈ W := hU_sub huU
      obtain ⟨v₂, hv₂_in⟩ := hVb_ne
      have hv₂W : v₂ ∈ W := (mem_inN.mp hv₂_in).1
      have hv₂_b : E v₂ (f 0 1) = true := (mem_inN.mp hv₂_in).2
      have hv₂V : v₂ ∈ Vext := mem_filter.mpr ⟨hv₂W, Or.inr (Or.inl hv₂_b)⟩
      have hV_er : (Vext.erase v₂).card = 1 := by rw [card_erase_of_mem hv₂V, hV2]
      obtain ⟨v₁, hv₁_eq⟩ := card_eq_one.mp hV_er
      have hv₁_mem : v₁ ∈ Vext.erase v₂ := hv₁_eq ▸ mem_singleton_self v₁
      have hv₁_ne_v₂ : v₁ ≠ v₂ := (mem_erase.mp hv₁_mem).1
      have hv₁V : v₁ ∈ Vext := mem_of_mem_erase hv₁_mem
      have hv₁W : v₁ ∈ W := hVext_sub hv₁V
      have hu_ne_v₁ : u ≠ v₁ := fun heq => disjoint_left.mp hdisj_UV huU (heq ▸ hv₁V)
      have hu_ne_v₂ : u ≠ v₂ := fun heq => disjoint_left.mp hdisj_UV huU (heq ▸ hv₂V)
      have hW_eq : W = {u, v₁, v₂} :=
        (eq_of_subset_of_card_le
          (insert_subset huW (insert_subset hv₁W (singleton_subset_iff.mpr hv₂W)))
          (by
            rw [hW3_eq, card_insert_of_notMem (by simp [hu_ne_v₁, hu_ne_v₂]),
                card_insert_of_notMem (by simp [hv₁_ne_v₂]), card_singleton])).symm
      have hmassW : mass W w = w u + w v₁ + w v₂ := by
        unfold mass
        rw [hW_eq, sum_insert (by simp [hu_ne_v₁, hu_ne_v₂]), sum_pair hv₁_ne_v₂]; ring
      have hu_a : E (f 0 0) u = true := by
        obtain ⟨x, hx⟩ := hUa_ne
        have hxU : x ∈ U := mem_filter.mpr ⟨(mem_outN.mp hx).1, Or.inl (mem_outN.mp hx).2⟩
        exact (mem_singleton.mp (hu_eq ▸ hxU)) ▸ (mem_outN.mp hx).2
      have hu_b : E (f 0 1) u = true := by
        obtain ⟨x, hx⟩ := hUb_ne
        have hxU : x ∈ U := mem_filter.mpr ⟨(mem_outN.mp hx).1, Or.inr (mem_outN.mp hx).2⟩
        exact (mem_singleton.mp (hu_eq ▸ hxU)) ▸ (mem_outN.mp hx).2
      have huv₂_f : E u v₂ = false := hno_edge_b u huW v₂ hv₂W hu_b hv₂_b
      obtain ⟨huv₁, hrow_u⟩ := hforce_single huW hv₁W (disjoint_left.mp hdisj_UV huU) fun x hxW hux => by
        rw [hW_eq, mem_insert, mem_insert, mem_singleton] at hxW
        rcases hxW with rfl | rfl | rfl
        · exact (loopfree free (by omega) (O.ext_sub_V huW) hux).elim
        · rfl
        · exact Bool.noConfusion (hux.symm.trans huv₂_f)
      have hv₁_nota : E v₁ (f 0 0) = false := by
        cases h : E v₁ (f 0 0); · rfl
        · exact Bool.noConfusion (huv₁.symm.trans (hno_edge_a u huW v₁ hv₁W hu_a h))
      have hv₁_notb : E v₁ (f 0 1) = false := by
        cases h : E v₁ (f 0 1); · rfl
        · exact Bool.noConfusion (huv₁.symm.trans (hno_edge_b u huW v₁ hv₁W hu_b h))
      have hv₁_c : E v₁ (f 0 2) = true := by
        rcases (mem_filter.mp hv₁V).2 with ha1 | hb1 | hc1
        · exact Bool.noConfusion (ha1.symm.trans hv₁_nota)
        · exact Bool.noConfusion (hb1.symm.trans hv₁_notb)
        · exact hc1
      have hv₁u_f : E v₁ u = false := by
        cases h : E v₁ u; · rfl
        · exact (q3_no_cycle2 free (O.ext_sub_V huW) (O.ext_sub_V hv₁W) huv₁ h).elim
      have hrow_v₁ : M < w v₁ + 3 * ((d : ℚ) * c) + 3 * w v₂ := by
        have hr := hrow_W v₁ hv₁W
        rw [hv₁_nota, hv₁_notb, hv₁_c, bool_ite_f, bool_ite_f, bool_ite_t, mul_zero, zero_add] at hr
        have hout_v₁ : outW E W w v₁ ≤ w v₂ := by
          unfold outW
          rw [hW_eq, sum_insert (by simp [hu_ne_v₁, hu_ne_v₂]), sum_pair hv₁_ne_v₂,
            hv₁u_f, eq_false_of_ne_true (loopfree free (by omega) (O.ext_sub_V hv₁W)),
            bool_ite_f, bool_ite_f]
          split_ifs <;> linarith [hw_pos v₂ (O.ext_sub_V hv₂W)]
        linarith
      -- Prove U_c = ∅!
      have hout_c0 : outW E W w (f 0 2) = 0 := by
        unfold outW
        rw [hW_eq, sum_insert (by simp [hu_ne_v₁, hu_ne_v₂]), sum_pair hv₁_ne_v₂]
        have hc_u : E (f 0 2) u = false := by
          cases h : E (f 0 2) u; · rfl
          · exact Bool.noConfusion (huv₁.symm.trans (hno_edge_c u huW v₁ hv₁W h hv₁_c))
        have hc_v₁ : E (f 0 2) v₁ = false := by
          cases h : E (f 0 2) v₁; · rfl
          · exact (q3_no_cycle2 free (O.f_mem_V (by omega) (by omega)) (O.ext_sub_V hv₁W) h hv₁_c).elim
        have hc_v₂ : E (f 0 2) v₂ = false := by
          cases h : E (f 0 2) v₂; · rfl
          · have hbc0 : E (f 0 1) (f 0 2) = true :=
              ((O.chain 0 (by omega)).edge 1 (by rw [O.card 0 (by omega)]; omega) 2 (by rw [O.card 0 (by omega)]; omega)).mpr rfl
            exact (q3_no_cycle3 free (O.f_mem_V (by omega) (by omega)) (O.f_mem_V (by omega) (by omega))
              (O.ext_sub_V hv₂W) hbc0 h hv₂_b).elim
        rw [hc_u, hc_v₁, hc_v₂, bool_ite_f, bool_ite_f, bool_ite_f]; ring
      have hout_a0 : outW E W w (f 0 0) = w u := by
        unfold outW
        rw [hW_eq, sum_insert (by simp [hu_ne_v₁, hu_ne_v₂]), sum_pair hv₁_ne_v₂]
        have ha_v₁ : E (f 0 0) v₁ = false := by
          cases h : E (f 0 0) v₁; · rfl
          · exact (disjoint_left.mp hdisj_UV (mem_filter.mpr ⟨hv₁W, Or.inl h⟩) hv₁V).elim
        have ha_v₂ : E (f 0 0) v₂ = false := by
          cases h : E (f 0 0) v₂; · rfl
          · exact (disjoint_left.mp hdisj_UV (mem_filter.mpr ⟨hv₂W, Or.inl h⟩) hv₂V).elim
        rw [hu_a, ha_v₁, ha_v₂, bool_ite_t, bool_ite_f, bool_ite_f]; ring
      rw [hout_c0, mul_zero, add_zero] at hrow_c0
      rw [hout_a0] at hrow_a0
      have hwv₂ : 0 < w v₂ := hw_pos v₂ (O.ext_sub_V hv₂W)
      linarith

/-- **PRONG 10B(i) HEADLINE (`5 ≤ W.card` ON EVERY `q = 3` `P`-PETAL `BalancedOffsetOrbit 3 P 2 2 0`, ALL `P ≥ 3`, ZERO `Sat`!):**
Closes `|W| = 4` unconditionally for ALL `P ≥ 3` via 6 exact integer Farkas certificates,
upgrading Module #24's `4 ≤ W.card` to **`5 ≤ W.card`** (and `2 * P + 5 ≤ V.card`, `11 ≤ V.card` at `P = 3`)! -/
theorem q3_petal_five_le_W_card {P : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 P 2 2 0 E V W B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    (hbad : ¬WeightedSD.SmallRow 3 E V) :
    5 ≤ W.card := by
  classical
  have hP := O.hP
  have hPQ : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
  obtain ⟨⟨u₀, hu₀W, hu₀_in0, hu₀_not1⟩, ⟨u₁, hu₁W, hu₁_in1⟩,
          ⟨v₀, hv₀W, hv₀_out0⟩, ⟨v₁, hv₁W, hv₁_out1, hv₁_not0⟩, hW4⟩ :=
    (q3_petal_nonempty_roles_and_min_exterior_card O free small).2 hbad
  by_contra hlt5
  have hW_eq4 : W.card = 4 := by omega
  have hu₀_noout : E u₀ (f 0 0) = false ∧ E u₀ (f 0 1) = false :=
    (q3_petal_legal_roles O free hu₀W).1 hu₀_in0
  have hu₁_noout : E u₁ (f 0 0) = false ∧ E u₁ (f 0 1) = false :=
    (q3_petal_legal_roles O free hu₁W).2 hu₁_in1
  have hv₀_noin : E (f 0 0) v₀ = false ∧ E (f 0 1) v₀ = false := by
    have hl := q3_petal_legal_roles O free hv₀W
    refine ⟨?_, ?_⟩
    · cases h : E (f 0 0) v₀
      · rfl
      · exact Bool.noConfusion (hv₀_out0.symm.trans (hl.1 h).1)
    · cases h : E (f 0 1) v₀
      · rfl
      · exact Bool.noConfusion (hv₀_out0.symm.trans (hl.2 h).1)
  have hv₁_noin : E (f 0 0) v₁ = false ∧ E (f 0 1) v₁ = false := by
    have hl := q3_petal_legal_roles O free hv₁W
    refine ⟨?_, ?_⟩
    · cases h : E (f 0 0) v₁
      · rfl
      · exact Bool.noConfusion (hv₁_out1.symm.trans (hl.1 h).2)
    · cases h : E (f 0 1) v₁
      · rfl
      · exact Bool.noConfusion (hv₁_out1.symm.trans (hl.2 h).2)
  have hne_u0u1 : u₀ ≠ u₁ := fun h => Bool.noConfusion ((h ▸ hu₀_not1).symm.trans hu₁_in1)
  have hne_u0v0 : u₀ ≠ v₀ := fun h => Bool.noConfusion ((h ▸ hu₀_in0).symm.trans hv₀_noin.1)
  have hne_u0v1 : u₀ ≠ v₁ := fun h => Bool.noConfusion ((h ▸ hu₀_in0).symm.trans hv₁_noin.1)
  have hne_u1v0 : u₁ ≠ v₀ := fun h => Bool.noConfusion ((h ▸ hu₁_in1).symm.trans hv₀_noin.2)
  have hne_u1v1 : u₁ ≠ v₁ := fun h => Bool.noConfusion ((h ▸ hu₁_in1).symm.trans hv₁_noin.2)
  have hne_v0v1 : v₀ ≠ v₁ := fun h => Bool.noConfusion ((h ▸ hv₀_out0).symm.trans hv₁_not0)
  have hW_eq : W = {u₀, u₁, v₀, v₁} :=
    (eq_of_subset_of_card_le
      (insert_subset hu₀W (insert_subset hu₁W (insert_subset hv₀W (singleton_subset_iff.mpr hv₁W))))
      (by
        rw [hW_eq4, card_insert_of_notMem (by simp [hne_u0u1, hne_u0v0, hne_u0v1]),
            card_insert_of_notMem (by simp [hne_u1v0, hne_u1v1]),
            card_insert_of_notMem (by simp [hne_v0v1]), card_singleton])).symm
  -- Symmetric strict witness w
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  have hz_pos := strict_positive_of_proper_smallRow (small.induced free) z hz_nn hz_strict
  let w := BalancedOffsetOrbit.symWeight 2 P W f z
  have hw_pos : ∀ v ∈ V, 0 < w v := O.symWeight_pos hz_pos
  have hw_sym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i) := fun t ht i hi => O.symWeight_petal_eq z ht hi
  have hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v := O.symWeight_strict hz_strict
  let a := w (f 0 0); let b := w (f 0 1); let M := mass V w
  have ha : 0 < a := hw_pos _ (O.f_mem_V (by omega) (by omega))
  have hb : 0 < b := hw_pos _ (O.f_mem_V (by omega) (by omega))
  have h3a_le : 3 * a ≤ (P : ℚ) * a := mul_le_mul_of_nonneg_right hPQ ha.le
  have h3b_le : 3 * b ≤ (P : ℚ) * b := mul_le_mul_of_nonneg_right hPQ hb.le
  have hwu0 : 0 < w u₀ := hw_pos u₀ (O.ext_sub_V hu₀W)
  have hwu1 : 0 < w u₁ := hw_pos u₁ (O.ext_sub_V hu₁W)
  have hwv0 : 0 < w v₀ := hw_pos v₀ (O.ext_sub_V hv₀W)
  have hwv1 : 0 < w v₁ := hw_pos v₁ (O.ext_sub_V hv₁W)
  have hmassW : mass W w = w u₀ + w u₁ + w v₀ + w v₁ := by
    unfold mass
    rw [hW_eq, sum_insert (by simp [hne_u0u1, hne_u0v0, hne_u0v1]),
        sum_insert (by simp [hne_u1v0, hne_u1v1]), sum_pair hne_v0v1]; ring
  have hM_eq : M = (P : ℚ) * a + (P : ℚ) * b + w u₀ + w u₁ + w v₀ + w v₁ := by
    change mass V w = _
    rw [O.sym_mass hw_sym, sum_range_succ, sum_range_one, hmassW]; ring
  have houtW_expand : ∀ x ∈ W, outW E W w x =
      (if E x u₀ = true then w u₀ else 0) + (if E x u₁ = true then w u₁ else 0) +
      (if E x v₀ = true then w v₀ else 0) + (if E x v₁ = true then w v₁ else 0) := by
    intro x _
    unfold outW
    rw [hW_eq, sum_insert (by simp [hne_u0u1, hne_u0v0, hne_u0v1]),
        sum_insert (by simp [hne_u1v0, hne_u1v1]), sum_pair hne_v0v1]; ring
  have hrow_W : ∀ x ∈ W, M < w x + 3 * ((P : ℚ) * (if E x (f 0 0) = true then a else 0) +
      (P : ℚ) * (if E x (f 0 1) = true then b else 0) + outW E W w x) := by
    intro x hxW
    have hst := hw_strict x (O.ext_sub_V hxW)
    unfold WeightedSD.row at hst
    rw [Nat.cast_ofNat, outW_split_orbit O w x, outW_petals_sym_le O hw_sym hxW,
      sum_range_succ, sum_range_one] at hst
    have hdist : (P : ℚ) * ((if E x (f 0 0) = true then a else 0) + (if E x (f 0 1) = true then b else 0)) =
        (P : ℚ) * (if E x (f 0 0) = true then a else 0) + (P : ℚ) * (if E x (f 0 1) = true then b else 0) := by ring
    linarith
  -- Petal rows for f 0 0 and f 0 1
  have hrow_f0 : M < a + 3 * b + 3 * (w u₀ + if E (f 0 0) u₁ = true then w u₁ else 0) := by
    have hst := hw_strict (f 0 0) (O.f_mem_V (by omega) (by omega))
    rw [O.sym_row_general hw_sym (i := 0) (by omega), Nat.cast_ofNat] at hst
    have hcr : (∑ j ∈ range 2, if E (f 0 0) (f 1 j) = true then w (f 0 j) else 0) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hf : E (f 0 0) (f 1 j) = false := by
        cases h : E (f 0 0) (f 1 j); · rfl
        · exfalso; have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) (by omega) (mem_range.mp hj) h; omega
      rw [hf, bool_ite_f]
    have h1 : (if (0 : ℕ) + 1 < 2 then w (f 0 (0 + 1)) else 0) = b := by simp [b]
    have hout : outW E W w (f 0 0) = w u₀ + if E (f 0 0) u₁ = true then w u₁ else 0 := by
      unfold outW
      rw [hW_eq, sum_insert (by simp [hne_u0u1, hne_u0v0, hne_u0v1]),
          sum_insert (by simp [hne_u1v0, hne_u1v1]), sum_pair hne_v0v1,
          hu₀_in0, hv₀_noin.1, hv₁_noin.1, bool_ite_t, bool_ite_f, bool_ite_f]; ring
    rw [hcr, mul_zero, add_zero, h1, ← outW_eq_mass, hout] at hst
    change M < _ at hst
    linarith
  have hrow_f1 : M < b + 3 * ((P : ℚ) * a) - 3 * a + 3 * w u₁ := by
    have hst := hw_strict (f 0 1) (O.f_mem_V (by omega) (by omega))
    rw [O.sym_row_general hw_sym (i := 1) (by omega), Nat.cast_ofNat] at hst
    have hcr : (∑ j ∈ range 2, if E (f 0 1) (f 1 j) = true then w (f 0 j) else 0) = a := by
      rw [sum_range_succ, sum_range_one]
      have h10 : E (f 0 1) (f 1 0) = true := O.bridge_in 0 (by omega) 1 (by omega) (by omega)
      have h11 : E (f 0 1) (f 1 1) = false := by
        cases h : E (f 0 1) (f 1 1); · rfl
        · exfalso; have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) (by omega) (by omega) h; omega
      rw [h10, h11, bool_ite_t, bool_ite_f]; ring
    have h1 : (if (1 : ℕ) + 1 < 2 then w (f 0 (1 + 1)) else 0) = 0 := by simp
    have hout : outW E W w (f 0 1) = w u₁ := by
      unfold outW
      rw [hW_eq, sum_insert (by simp [hne_u0u1, hne_u0v0, hne_u0v1]),
          sum_insert (by simp [hne_u1v0, hne_u1v1]), sum_pair hne_v0v1,
          hu₀_not1, hu₁_in1, hv₀_noin.2, hv₁_noin.2, bool_ite_f, bool_ite_t, bool_ite_f, bool_ite_f]; ring
    rw [hcr, h1, ← outW_eq_mass, hout] at hst
    change M < _ at hst
    have hexp : 3 * ((P : ℚ) - 1) * a = 3 * ((P : ℚ) * a) - 3 * a := by ring
    linarith
  -- Forced forbidden arcs from QFree 3 against petals
  have hu0v0_f : E u₀ v₀ = false := by
    cases h : E u₀ v₀; · rfl
    · exact (q3_no_cycle3 free (O.f_mem_V (by omega) (by omega)) (O.ext_sub_V hu₀W) (O.ext_sub_V hv₀W) hu₀_in0 h hv₀_out0).elim
  have hu1v1_f : E u₁ v₁ = false := by
    cases h : E u₁ v₁; · rfl
    · exact (q3_no_cycle3 free (O.f_mem_V (by omega) (by omega)) (O.ext_sub_V hu₁W) (O.ext_sub_V hv₁W) hu₁_in1 h hv₁_out1).elim
  have hu00_f : E u₀ u₀ = false := eq_false_of_ne_true (loopfree free (by omega) (O.ext_sub_V hu₀W))
  have hu11_f : E u₁ u₁ = false := eq_false_of_ne_true (loopfree free (by omega) (O.ext_sub_V hu₁W))
  have hv00_f : E v₀ v₀ = false := eq_false_of_ne_true (loopfree free (by omega) (O.ext_sub_V hv₀W))
  have hv11_f : E v₁ v₁ = false := eq_false_of_ne_true (loopfree free (by omega) (O.ext_sub_V hv₁W))
  -- Helper: killing E u₁ v₀ = false (covers Case B u₁ ∈ U01, Case C v₀ ∈ V01, and Case A with u₁ ↛ v₀!)
  have kill_not_u1v0 : E u₁ v₀ = false → False := by
    intro hu1v0_f
    have hru1 := hrow_W u₁ hu₁W
    rw [hu₁_noout.1, hu₁_noout.2, bool_ite_f, bool_ite_f, mul_zero, houtW_expand u₁ hu₁W,
        hu11_f, hu1v0_f, hu1v1_f, bool_ite_f, bool_ite_f, bool_ite_f] at hru1
    have hu1u0 : E u₁ u₀ = true := by
      cases h : E u₁ u₀
      · rw [h, bool_ite_f] at hru1; linarith
      · rfl
    rw [hu1u0, bool_ite_t] at hru1
    have hu0u1_f : E u₀ u₁ = false := by
      cases h : E u₀ u₁; · rfl
      · exact (q3_no_cycle2 free (O.ext_sub_V hu₁W) (O.ext_sub_V hu₀W) hu1u0 h).elim
    have hru0 := hrow_W u₀ hu₀W
    rw [hu₀_noout.1, hu₀_noout.2, bool_ite_f, bool_ite_f, mul_zero, houtW_expand u₀ hu₀W,
        hu00_f, hu0u1_f, hu0v0_f, bool_ite_f, bool_ite_f, bool_ite_f] at hru0
    have hu0v1 : E u₀ v₁ = true := by
      cases h : E u₀ v₁
      · rw [h, bool_ite_f] at hru0; linarith
      · rfl
    rw [hu0v1, bool_ite_t] at hru0
    have hv1u0_f : E v₁ u₀ = false := by
      cases h : E v₁ u₀; · rfl
      · exact (q3_no_cycle2 free (O.ext_sub_V hu₀W) (O.ext_sub_V hv₁W) hu0v1 h).elim
    have hv1u1_f : E v₁ u₁ = false := by
      cases h : E v₁ u₁; · rfl
      · exact (q3_no_cycle3 free (O.ext_sub_V hu₁W) (O.ext_sub_V hu₀W) (O.ext_sub_V hv₁W) hu1u0 hu0v1 h).elim
    have hrv1 := hrow_W v₁ hv₁W
    rw [hv₁_not0, hv₁_out1, bool_ite_f, bool_ite_t, mul_zero, houtW_expand v₁ hv₁W,
        hv1u0_f, hv1u1_f, hv11_f, bool_ite_f, bool_ite_f, bool_ite_f] at hrv1
    have hv1_le : (if E v₁ v₀ = true then w v₀ else 0) ≤ w v₀ := by split_ifs <;> linarith
    linarith
  -- Therefore E u₁ v₀ = true! This forces u₁ ∉ U0 AND v₀ ∉ V1!
  have hu1v0 : E u₁ v₀ = true := by
    cases h : E u₁ v₀
    · exact (kill_not_u1v0 h).elim
    · rfl
  have hu1_not0 : E (f 0 0) u₁ = false := by
    cases h : E (f 0 0) u₁; · rfl
    · exact (q3_no_cycle3 free (O.f_mem_V (by omega) (by omega)) (O.ext_sub_V hu₁W) (O.ext_sub_V hv₀W) h hu1v0 hv₀_out0).elim
  have hv0_not1 : E v₀ (f 0 1) = false := by
    cases h : E v₀ (f 0 1); · rfl
    · exact (q3_no_cycle3 free (O.f_mem_V (by omega) (by omega)) (O.ext_sub_V hu₁W) (O.ext_sub_V hv₀W) hu₁_in1 hu1v0 h).elim
  rw [hu1_not0, bool_ite_f, add_zero] at hrow_f0
  -- Also force E u₀ v₁ = true!
  have hu0v1 : E u₀ v₁ = true := by
    cases h : E u₀ v₁
    · exfalso
      have hru0 := hrow_W u₀ hu₀W
      rw [hu₀_noout.1, hu₀_noout.2, bool_ite_f, bool_ite_f, mul_zero, houtW_expand u₀ hu₀W,
          hu00_f, hu0v0_f, h, bool_ite_f, bool_ite_f, bool_ite_f] at hru0
      have hu0u1 : E u₀ u₁ = true := by
        cases h' : E u₀ u₁
        · rw [h', bool_ite_f] at hru0; linarith
        · rfl
      rw [hu0u1, bool_ite_t] at hru0
      have hu1u0_f : E u₁ u₀ = false := by
        cases h' : E u₁ u₀; · rfl
        · exact (q3_no_cycle2 free (O.ext_sub_V hu₀W) (O.ext_sub_V hu₁W) hu0u1 h').elim
      have hv0u1_f : E v₀ u₁ = false := by
        cases h' : E v₀ u₁; · rfl
        · exact (q3_no_cycle2 free (O.ext_sub_V hu₁W) (O.ext_sub_V hv₀W) hu1v0 h').elim
      have hv0u0_f : E v₀ u₀ = false := by
        cases h' : E v₀ u₀; · rfl
        · exact (q3_no_cycle3 free (O.ext_sub_V hu₀W) (O.ext_sub_V hu₁W) (O.ext_sub_V hv₀W) hu0u1 hu1v0 h').elim
      have hru1 := hrow_W u₁ hu₁W
      rw [hu₁_noout.1, hu₁_noout.2, bool_ite_f, bool_ite_f, mul_zero, houtW_expand u₁ hu₁W,
          hu1u0_f, hu11_f, hu1v0, hu1v1_f, bool_ite_f, bool_ite_f, bool_ite_t, bool_ite_f] at hru1
      have hrv0 := hrow_W v₀ hv₀W
      rw [hv₀_out0, hv0_not1, bool_ite_t, bool_ite_f, mul_zero, houtW_expand v₀ hv₀W,
          hv0u0_f, hv0u1_f, hv00_f, bool_ite_f, bool_ite_f, bool_ite_f] at hrv0
      have hv0_le : (if E v₀ v₁ = true then w v₁ else 0) ≤ w v₁ := by split_ifs <;> linarith
      linarith
    · rfl
  -- Now BOTH E u₀ v₁ = true AND E u₁ v₀ = true hold!
  have hv1u0_f : E v₁ u₀ = false := by
    cases h : E v₁ u₀
    · rfl
    · exact (q3_no_cycle2 free (O.ext_sub_V hu₀W) (O.ext_sub_V hv₁W) hu0v1 h).elim
  have hv0u1_f : E v₀ u₁ = false := by
    cases h : E v₀ u₁
    · rfl
    · exact (q3_no_cycle2 free (O.ext_sub_V hu₁W) (O.ext_sub_V hv₀W) hu1v0 h).elim
  -- Certificate 3 helper: kills (E u₀ u₁ = false ∧ E v₁ u₁ = false ∧ E v₁ v₀ = false)
  have cert3 : E u₀ u₁ = false → E v₁ u₁ = false → E v₁ v₀ = false → False := by
    intro hu0u1_f hv1u1_f hv1v0_f
    have hru0 := hrow_W u₀ hu₀W
    rw [hu₀_noout.1, hu₀_noout.2, bool_ite_f, bool_ite_f, mul_zero, houtW_expand u₀ hu₀W,
        hu00_f, hu0u1_f, hu0v0_f, hu0v1, bool_ite_f, bool_ite_f, bool_ite_f, bool_ite_t] at hru0
    have hrv1 := hrow_W v₁ hv₁W
    rw [hv₁_not0, hv₁_out1, bool_ite_f, bool_ite_t, mul_zero, houtW_expand v₁ hv₁W,
        hv1u0_f, hv1u1_f, hv1v0_f, hv11_f, bool_ite_f, bool_ite_f, bool_ite_f, bool_ite_f] at hrv1
    linarith
  -- Case split on (E v₀ v₁, E v₁ v₀)
  cases hv0v1 : E v₀ v₁
  · cases hv1v0 : E v₁ v₀
    · -- Branch 1: no arc between v₀ and v₁
      cases hu0u1 : E u₀ u₁
      · cases hu1u0 : E u₁ u₀
        · -- 1a: Certificate 1 (u0 + u1 + v0 + v1)
          have hru0 := hrow_W u₀ hu₀W
          rw [hu₀_noout.1, hu₀_noout.2, bool_ite_f, bool_ite_f, mul_zero, houtW_expand u₀ hu₀W,
              hu00_f, hu0u1, hu0v0_f, hu0v1, bool_ite_f, bool_ite_f, bool_ite_f, bool_ite_t] at hru0
          have hru1 := hrow_W u₁ hu₁W
          rw [hu₁_noout.1, hu₁_noout.2, bool_ite_f, bool_ite_f, mul_zero, houtW_expand u₁ hu₁W,
              hu1u0, hu11_f, hu1v0, hu1v1_f, bool_ite_f, bool_ite_f, bool_ite_t, bool_ite_f] at hru1
          have hrv0 := hrow_W v₀ hv₀W
          rw [hv₀_out0, hv0_not1, bool_ite_t, bool_ite_f, mul_zero, houtW_expand v₀ hv₀W,
              hv0u1_f, hv00_f, hv0v1, bool_ite_f, bool_ite_f, bool_ite_f] at hrv0
          have hrv1 := hrow_W v₁ hv₁W
          rw [hv₁_not0, hv₁_out1, bool_ite_f, bool_ite_t, mul_zero, houtW_expand v₁ hv₁W,
              hv1u0_f, hv1v0, hv11_f, bool_ite_f, bool_ite_f, bool_ite_f] at hrv1
          have hle0 : (if E v₀ u₀ = true then w u₀ else 0) ≤ w u₀ := by split_ifs <;> linarith
          have hle1 : (if E v₁ u₁ = true then w u₁ else 0) ≤ w u₁ := by split_ifs <;> linarith
          linarith
        · -- 1c: u₁ → u₀ forces v₁ ↛ u₁ → Cert 3!
          have hv1u1_f : E v₁ u₁ = false := by
            cases h : E v₁ u₁; · rfl
            · exact (q3_no_cycle3 free (O.ext_sub_V hu₁W) (O.ext_sub_V hu₀W) (O.ext_sub_V hv₁W) hu1u0 hu0v1 h).elim
          exact cert3 hu0u1 hv1u1_f hv1v0
      · -- 1b: u₀ → u₁ forces u₁ ↛ u₀ and v₀ ↛ u₀ → Certificate 2 (f0 + u1 + v0 + v1)
        have hu1u0_f : E u₁ u₀ = false := by
          cases h : E u₁ u₀
          · rfl
          · exact (q3_no_cycle2 free (O.ext_sub_V hu₀W) (O.ext_sub_V hu₁W) hu0u1 h).elim
        have hv0u0_f : E v₀ u₀ = false := by
          cases h : E v₀ u₀; · rfl
          · exact (q3_no_cycle3 free (O.ext_sub_V hu₀W) (O.ext_sub_V hu₁W) (O.ext_sub_V hv₀W) hu0u1 hu1v0 h).elim
        have hru1 := hrow_W u₁ hu₁W
        rw [hu₁_noout.1, hu₁_noout.2, bool_ite_f, bool_ite_f, mul_zero, houtW_expand u₁ hu₁W,
            hu1u0_f, hu11_f, hu1v0, hu1v1_f, bool_ite_f, bool_ite_f, bool_ite_t, bool_ite_f] at hru1
        have hrv0 := hrow_W v₀ hv₀W
        rw [hv₀_out0, hv0_not1, bool_ite_t, bool_ite_f, mul_zero, houtW_expand v₀ hv₀W,
            hv0u0_f, hv0u1_f, hv00_f, hv0v1, bool_ite_f, bool_ite_f, bool_ite_f, bool_ite_f] at hrv0
        have hrv1 := hrow_W v₁ hv₁W
        rw [hv₁_not0, hv₁_out1, bool_ite_f, bool_ite_t, mul_zero, houtW_expand v₁ hv₁W,
            hv1u0_f, hv1v0, hv11_f, bool_ite_f, bool_ite_f, bool_ite_f] at hrv1
        have hle1 : (if E v₁ u₁ = true then w u₁ else 0) ≤ w u₁ := by split_ifs <;> linarith
        linarith
    · -- Branch 3: E v₁ v₀ = true ⇒ E v₀ u₀ = false (3-cycle u₀ → v₁ → v₀ → u₀!)
      have hv0u0_f : E v₀ u₀ = false := by
        cases h : E v₀ u₀; · rfl
        · exact (q3_no_cycle3 free (O.ext_sub_V hu₀W) (O.ext_sub_V hv₁W) (O.ext_sub_V hv₀W) hu0v1 hv1v0 h).elim
      have hrv0 := hrow_W v₀ hv₀W
      rw [hv₀_out0, hv0_not1, bool_ite_t, bool_ite_f, mul_zero, houtW_expand v₀ hv₀W,
          hv0u0_f, hv0u1_f, hv00_f, hv0v1, bool_ite_f, bool_ite_f, bool_ite_f, bool_ite_f] at hrv0
      cases hu1u0 : E u₁ u₀
      · -- 3a: Certificate 5 (30*f0 + 31*u0 + 28*u1 + 37*v0)
        have hru0 := hrow_W u₀ hu₀W
        rw [hu₀_noout.1, hu₀_noout.2, bool_ite_f, bool_ite_f, mul_zero, houtW_expand u₀ hu₀W,
            hu00_f, hu0v0_f, hu0v1, bool_ite_f, bool_ite_f, bool_ite_t] at hru0
        have hle_u1 : (if E u₀ u₁ = true then w u₁ else 0) ≤ w u₁ := by split_ifs <;> linarith
        have hru1 := hrow_W u₁ hu₁W
        rw [hu₁_noout.1, hu₁_noout.2, bool_ite_f, bool_ite_f, mul_zero, houtW_expand u₁ hu₁W,
            hu1u0, hu11_f, hu1v0, hu1v1_f, bool_ite_f, bool_ite_f, bool_ite_t, bool_ite_f] at hru1
        linarith
      · -- 3b: u₁ → u₀ forces u₀ ↛ u₁ and v₁ ↛ u₁ → Certificate 6 (u0 + v1 + v0 + f0)
        have hu0u1_f : E u₀ u₁ = false := by
          cases h : E u₀ u₁
          · rfl
          · exact (q3_no_cycle2 free (O.ext_sub_V hu₁W) (O.ext_sub_V hu₀W) hu1u0 h).elim
        have hv1u1_f : E v₁ u₁ = false := by
          cases h : E v₁ u₁; · rfl
          · exact (q3_no_cycle3 free (O.ext_sub_V hu₁W) (O.ext_sub_V hu₀W) (O.ext_sub_V hv₁W) hu1u0 hu0v1 h).elim
        have hru0 := hrow_W u₀ hu₀W
        rw [hu₀_noout.1, hu₀_noout.2, bool_ite_f, bool_ite_f, mul_zero, houtW_expand u₀ hu₀W,
            hu00_f, hu0u1_f, hu0v0_f, hu0v1, bool_ite_f, bool_ite_f, bool_ite_f, bool_ite_t] at hru0
        have hrv1 := hrow_W v₁ hv₁W
        rw [hv₁_not0, hv₁_out1, bool_ite_f, bool_ite_t, mul_zero, houtW_expand v₁ hv₁W,
            hv1u0_f, hv1u1_f, hv1v0, hv11_f, bool_ite_f, bool_ite_f, bool_ite_t, bool_ite_f] at hrv1
        linarith
  · -- Branch 2: E v₀ v₁ = true ⇒ E v₁ v₀ = false ∧ E v₁ u₁ = false (3-cycle u₁ → v₀ → v₁ → u₁!)
    have hv1v0_f : E v₁ v₀ = false := by
      cases h : E v₁ v₀
      · rfl
      · exact (q3_no_cycle2 free (O.ext_sub_V hv₀W) (O.ext_sub_V hv₁W) hv0v1 h).elim
    have hv1u1_f : E v₁ u₁ = false := by
      cases h : E v₁ u₁; · rfl
      · exact (q3_no_cycle3 free (O.ext_sub_V hu₁W) (O.ext_sub_V hv₀W) (O.ext_sub_V hv₁W) hu1v0 hv0v1 h).elim
    cases hu0u1 : E u₀ u₁
    · exact cert3 hu0u1 hv1u1_f hv1v0_f
    · -- 2b: Certificate 4 (2*f0 + f1 + u1 + v0 + v1)
      have hu1u0_f : E u₁ u₀ = false := by
        cases h : E u₁ u₀
        · rfl
        · exact (q3_no_cycle2 free (O.ext_sub_V hu₀W) (O.ext_sub_V hu₁W) hu0u1 h).elim
      have hv0u0_f : E v₀ u₀ = false := by
        cases h : E v₀ u₀; · rfl
        · exact (q3_no_cycle3 free (O.ext_sub_V hu₀W) (O.ext_sub_V hu₁W) (O.ext_sub_V hv₀W) hu0u1 hu1v0 h).elim
      have hru1 := hrow_W u₁ hu₁W
      rw [hu₁_noout.1, hu₁_noout.2, bool_ite_f, bool_ite_f, mul_zero, houtW_expand u₁ hu₁W,
          hu1u0_f, hu11_f, hu1v0, hu1v1_f, bool_ite_f, bool_ite_f, bool_ite_t, bool_ite_f] at hru1
      have hrv0 := hrow_W v₀ hv₀W
      rw [hv₀_out0, hv0_not1, bool_ite_t, bool_ite_f, mul_zero, houtW_expand v₀ hv₀W,
          hv0u0_f, hv0u1_f, hv00_f, hv0v1, bool_ite_f, bool_ite_f, bool_ite_f, bool_ite_t] at hrv0
      have hrv1 := hrow_W v₁ hv₁W
      rw [hv₁_not0, hv₁_out1, bool_ite_f, bool_ite_t, mul_zero, houtW_expand v₁ hv₁W,
          hv1u0_f, hv1u1_f, hv1v0_f, hv11_f, bool_ite_f, bool_ite_f, bool_ite_f, bool_ite_f] at hrv1
      linarith

private theorem shiftOrbit {q' P' m' k' : ℕ} {E' : CH.Digraph} {V' : Finset ℕ}
    {C' B' I' : ℕ → Finset ℕ} {f' : ℕ → ℕ → ℕ} {r' : ℕ → ℕ}
    (O : IsoOrbit q' P' m' k' E' V' C' B' I' f' r') (t₀ : ℕ) :
    IsoOrbit q' P' m' k' E' V' (fun t => C' (t + t₀)) (fun t => B' (t + t₀))
      (fun t => I' (t + t₀)) (fun t => f' (t + t₀)) (fun t => r' (t + t₀)) where
  hq := O.hq
  hP_pos := O.hP_pos
  hk := O.hk
  hkm := O.hkm
  hsum := O.hsum
  free := O.free
  C_per := fun t => by rw [show t + P' + t₀ = (t + t₀) + P' by omega, O.C_per]
  B_per := fun t => by rw [show t + P' + t₀ = (t + t₀) + P' by omega, O.B_per]
  I_per := fun t => by rw [show t + P' + t₀ = (t + t₀) + P' by omega, O.I_per]
  f_per := fun t i => by rw [show t + P' + t₀ = (t + t₀) + P' by omega, O.f_per]
  r_per := fun t => by rw [show t + P' + t₀ = (t + t₀) + P' by omega, O.r_per]
  cycle := fun t => O.cycle (t + t₀)
  B_eq := fun t => by rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.B_eq (t + t₀)
  I_eq := fun t => by rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.I_eq (t + t₀)
  B_card := fun t => O.B_card (t + t₀)
  I_card := fun t => O.I_card (t + t₀)
  disj_I := fun t => by rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.disj_I (t + t₀)
  chain := fun t => O.chain (t + t₀)
  r_bound := fun t => O.r_bound (t + t₀)
  I_subinterval := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.I_subinterval (t + t₀)
  I_mem_subinterval := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.I_mem_subinterval (t + t₀)
  bridge_out := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.bridge_out (t + t₀)
  bridge_in := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.bridge_in (t + t₀)
  twin := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.twin (t + t₀)

/-- **UPGRADED CAPSTONE `q = 3` ALL-`Iso` MASTER DICHOTOMY (`v2`):**
Upgrades Module #24's `capstone_q3_all_iso_master_dichotomy` with both new Strike 10 exterior floors:
- **`m = 3`** (`θ = 1`, `3 ≤ d ≤ 20`): **`4 ≤ W.card`** (hence `13 ≤ X.V.card`!),
- **`m = 2`** (`P = 3`): **`5 ≤ W.card`** (hence `11 ≤ X.V.card`!). -/
theorem capstone_q3_all_iso_master_dichotomy_v2 {n m : ℕ} (X : ShortestCycleWeights.Model 3 n)
    (small : WeightedSD.SmallerSmallRow 3 X.V.card)
    {F : MarkedCyclePeeling.Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat 3 (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (a : Function.periodicPts go)
    (hCycle : ∀ t, Cycle (FirstPacketBarrier.graph X.D F) X.V 3 (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hLarge : 3 < 2 * m)
    (hStep : ∀ t,
      let E := FirstPacketBarrier.graph X.D F
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧
      (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧
      (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E X.V (B \ C) (A \ B)))
    (hMark : ∀ t, Marked (FirstPacketBarrier.graph X.D F) (PairedFamilyLoop.previous (go^[t] a.val))
      (PairedFamilyLoop.current (go^[t] a.val)) (PairedFamilyLoop.current (go^[t + 1] a.val))) :
    let E := FirstPacketBarrier.graph X.D F
    let B : ℕ → Finset ℕ := fun t => RawRepairAlternative.gone (go^[t] a.val)
    (BRsub.Sat 3 E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v) ∧
    (WeightedSD.SmallRow 3 E X.V ∨
      (m = 3 ∧ ∃ (f : ℕ → ℕ → ℕ) (r : ℕ → ℕ), ∃ d : ℕ, 3 ≤ d ∧ d ≤ 20 ∧
        (∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ))) ∧
        ∃ t₀, B (t₀ + d) = B t₀ ∧ (∀ s < d, r (s + t₀) = 1) ∧
          (∀ s < d, ∀ t < d, s ≠ t → E (f (s + t₀) 2) (f (t + t₀) 0) = true) ∧
          let W := X.V \ (range d).biUnion (fun s => B (s + t₀))
          4 ≤ W.card ∧ 13 ≤ X.V.card) ∨
      (m = 2 ∧ Function.minimalPeriod go a.val = 3 ∧
        ∃ f, BalancedOffsetOrbit 3 3 2 2 0 E X.V (X.V \ (range 3).biUnion B) B f ∧
          let W := X.V \ (range 3).biUnion B
          5 ≤ W.card ∧ 11 ≤ X.V.card)) := by
  intro E B
  have hfree : QFree E X.V 3 := PrivateArcEndpoints.graph_free X F
  obtain ⟨hsat, hcases⟩ :=
    capstone_q3_all_iso_master_dichotomy X small go join sat a hCycle hConst hLarge hStep hMark
  refine ⟨hsat, ?_⟩
  rcases hcases with hsr | ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ |
      ⟨rfl, hP3, f, BO, _, _, _, _, _⟩
  · exact Or.inl hsr
  · by_cases hsr : WeightedSD.SmallRow 3 E X.V
    · exact Or.inl hsr
    · right; left
      obtain ⟨f', r', O⟩ := isoOrbit_of_capstone (F := F) (q := 3) (m := 3) (by omega) hfree
        go join a hCycle hConst hLarge hStep
      have hO_fr := O.q3_k1_sharp_frontier small
      rcases hO_fr with hsr' | ⟨d', hd3', hd20', hdisj', t₀', hret', hr1', hθ', _, _, _, _⟩
      · exact (hsr hsr').elim
      · let O_sh := shiftOrbit O t₀'
        have hdisj_sh : ∀ s Δ, 1 ≤ Δ → Δ < d' → Disjoint (B (s + t₀')) (B (s + Δ + t₀')) :=
          fun s Δ h1 h2 => by simpa only [show s + t₀' + Δ = s + Δ + t₀' by omega] using hdisj' (s + t₀') Δ h1 h2
        have hret_sh : B (d' + t₀') = B (0 + t₀') := by
          simpa only [Nat.zero_add, Nat.add_comm d' t₀'] using hret'
        let BO' := O_sh.q3_k1_to_balancedOffsetOrbit hd3' hdisj_sh hret_sh
        have hshort' : E (f' (0 + t₀') 2) (f' (1 + t₀') 0) = true := hθ' 0 (by omega) 1 (by omega) (by omega)
        have hW4 : 4 ≤ (X.V \ (range d').biUnion (fun s => B (s + t₀'))).card :=
          q3_offset_theta1_four_le_W_card BO' hfree small hshort' hsr
        have hV13 : 13 ≤ X.V.card := by
          have hc : X.V.card = d' * 3 + (X.V \ (range d').biUnion (fun s => B (s + t₀'))).card := BO'.card_V
          omega
        exact ⟨rfl, f', r', d', hd3', hd20', hdisj', t₀', hret', hr1', hθ', hW4, hV13⟩
  · by_cases hsr : WeightedSD.SmallRow 3 E X.V
    · exact Or.inl hsr
    · right; right
      have hW5 : 5 ≤ (X.V \ (range 3).biUnion B).card := q3_petal_five_le_W_card BO hfree small hsr
      have hV11 : 11 ≤ X.V.card := by
        have hc : X.V.card = 3 * 2 + (X.V \ (range 3).biUnion B).card := BO.card_V
        omega
      exact ⟨rfl, hP3, f, BO, hW5, hV11⟩

end Q3ExteriorCardUpgrades

ch_catalog_axioms flat_unit_card_mod_q
ch_catalog_axioms flat_unit_weighted_degree_identities
ch_catalog_axioms diam_addable_induced_q_path_and_card_gt_q_plus_one
ch_catalog_axioms q2_diam_addable_card_ge_six
ch_catalog_axioms exact_parent_card_mod_and_ge_two_q_plus_one
ch_catalog_axioms capstone_single_step_singleton_saturated
ch_catalog_axioms marked_unsaturated_orbit_min_gone_and_period
ch_catalog_axioms q3_m2_unsaturated_card_ge_seven
ch_catalog_axioms q3_offset_theta1_four_le_W_card
ch_catalog_axioms q3_petal_five_le_W_card
ch_catalog_axioms capstone_q3_all_iso_master_dichotomy_v2

end LeanCH.BR.Closure.FlatLawAndQ3ClosureExtension
