import checkpoints.shen_extension.CapstoneTradeAndQ3SatClosure
import checkpoints.shen_extension.AllOddQPetalAndOffsetOrbitClosure

/-!
# `q = 3` Two-Block Shift `θ = 0` Annihilation, `θ = 1` Complete Structural Locking,
# `BRsub.Sat 3` `P`-Petal Role-Locking, Half-Block Period-3 Pinning, and Capstone `q = 3` Dichotomy
# (`CapstoneQ3AllIsoAndTradeClosure.lean`)

Complete, zero-`sorry`, zero-`native_decide`, zero-`nlinarith`, `autoImplicit = false` Lean 4.35.0
module extending `CapstoneTradeAndQ3SatClosure` (Module #21) and `AllOddQPetalAndOffsetOrbitClosure`
(Module #16) with the Strike 9 breakthroughs:

## Headline Results
1. **Universal Two-Block Primal Shift Theorem — Complete `θ = 0` Annihilation (`q3_offset_no_shortcut_smallRow`)
   & `q = 3` `P`-Petal Ratio Floor (`q3_petal_two_block_ratio_bounds`):**
   - For EVERY `BalancedOffsetOrbit 3 d 3 1 1` (ALL `d ≥ 3`, ALL `W`, ZERO `Sat`!), if
     `E (f 0 2) (f 1 0) = false` (`θ = 0`), an explicit 3-way 2-block primal weight shift on
     `V.erase (f 0 0)`, `V.erase (f 0 1)`, `V.erase (f 0 2)` unconditionally proves
     **`WeightedSD.SmallRow 3 E V`** — upgrading Module #16's `d ≤ 18` cap to 100% elimination!
   - The exact same 2-block shift on `BalancedOffsetOrbit 3 P 2 2 0` proves
     `w (f 0 1) < 3 * w (f 0 0) ∧ w (f 0 0) < 3 * w (f 0 1)` on every symmetric strict witness.
2. **Prong 9A — `θ = 1` Complete Structural Locking & Upgraded `IsoOrbit.q3_k1_sharp_frontier`:**
   - `IsoOrbit.q3_k1_to_balancedOffsetOrbit`: directly lifts ANY `q = 3, (3, 1)` `IsoOrbit`
     with minimal equal-block return `3 ≤ d, B d = B 0` to `BalancedOffsetOrbit 3 d 3 1 1`.
   - `q3_offset_theta1_disjoint_W_and_mass_bound`: at `θ = 1`, proves `(U_a ∪ U_b) ∩ (V_a ∪ V_b ∪ V_c) = ∅`,
     the sharp exterior mass bound `(5 * d - 2) * a + (5 * d - 6) * b + 5 * d * c < 4 * mass W w`,
     and **unconditional nonemptiness of BOTH `U_b` (`f 0 1 → W`) AND `V_b` (`W → f 0 1`)** for all `d ≥ 3`!
   - `q3_offset_theta1_sat_connectors`: exact `BRsub.Sat 3` directed connectors across `(U_a, U_b, U_c, V_a, V_b, V_c)`.
   - `IsoOrbit.q3_k1_sharp_frontier`: upgrades Module #21's `q3_k1_frontier` — on EVERY `q = 3, (3, 1)`
     `IsoOrbit`, either `SmallRow 3 E V` OR `3 ≤ d ≤ 20`, `θ = 1` (`∀ s ≠ t < d, c_s → a_t`), `r ≡ 1`,
     and ALL FOUR exterior classes `U_a, U_b, V_b, V_c` are nonempty!
3. **Prong 9B — `q = 3` `P`-Petal `BRsub.Sat 3` Role-Locking, Unconditional `4 ≤ |W|` (ALL `P ≥ 3`, ZERO `Sat`!),
   Universal All-Odd-`q` Half-Block Period-3 Pinning, & Capstone `q = 3` Master Dichotomy:**
   - `IsoOrbit.q3_m2_to_balancedOffsetOrbit`: directly lifts ANY `IsoOrbit 3 3 2 2` to `BalancedOffsetOrbit 3 3 2 2 0`.
   - `q3_petal_legal_roles`: eliminates 9 of 16 4-bit exterior roles via `QFree 3`.
   - `q3_petal_sat_strict_bipartite_loops`: combines Module #18's unconditional `BRsub.Sat 3` with
     `QFree 3` to lock all 4 strict bipartite loops (`U0\U1 → V1\V0`, `V1\V0 ← U0\U1`, `U1\U0 → V0\V1`,
     `V0\V1 ← U1\U0`), complete inter-role arc prohibitions, AND the `U01–V01` neutral-bypass law!
   - `q3_petal_nonempty_roles_and_min_exterior_card`: proves `(5 * P - 2) * a + (5 * P - 6) * b < 4 * mass W w`,
     100% unconditional nonemptiness of ALL FOUR roles `U0\U1, U1, V0, V1\V0`, and **`4 ≤ W.card`**
     for ALL `P ≥ 3` with ZERO `Sat`!
   - `capstone_half_block_period_three`: for **ALL odd `q ≥ 3`**, ANY all-`Iso` periodic orbit of `go`
     with `2 * m = q + 1` and `Marked` steps satisfies **`Function.minimalPeriod go a.val = 3`**!
   - `capstone_q3_all_iso_master_dichotomy`: direct Capstone `repairGo` master dichotomy at `q = 3`
     combining unconditional `BRsub.Sat 3 ∧ E = X.D`, `m = 3` (`q3_k1_sharp_frontier`), and `m = 2`
     (`P = 3` pairwise-disjoint `BalancedOffsetOrbit 3 3 2 2 0` with `4 ≤ W.card`!).
4. **Prong 9C — `m = 1` `Trade` Saturation + Period `≥ 3` + Nonempty Contact Rigidity:**
   - `singleton_trade_nonempty_contacts_and_sat_return` and `capstone_singleton_trade_saturated_period_ge_three`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open FlatChildExchange FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation
open CapstoneIsoOrbitBridge CapstoneAllIsoSatAndEvenQClosure CapstoneTradeAndQ3SatClosure
open AllOddQPetalAndOffsetOrbitClosure

/-! ### 1. Universal Two-Block Primal Shift Theorem (`θ = 0` Annihilation & `P`-Petal Ratio Floor) -/

section TwoBlockPrimalShift

private theorem bool_ite_t {α : Type*} {inst : Decidable True} (x y : α) :
    @ite α True inst x y = x := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact (h trivial).elim

private theorem bool_ite_f {α : Type*} {inst : Decidable ((false : Bool) = true)} (x y : α) :
    @ite α ((false : Bool) = true) inst x y = y := by
  cases inst with
  | isTrue h => exact Bool.noConfusion h
  | isFalse _ => rfl

private theorem ite_eq_true_of {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs
  rfl

private theorem ite_eq_false_of {α : Type*} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs
  rfl

private def twoBlockDelta3 (f : ℕ → ℕ → ℕ) (da db dc : ℚ) (v : ℕ) : ℚ :=
  if v = f 0 0 then -da
  else if v = f 1 0 then da
  else if v = f 0 1 then -db
  else if v = f 1 1 then db
  else if v = f 0 2 then -dc
  else if v = f 1 2 then dc
  else 0

private def twoBlockDelta2 (f : ℕ → ℕ → ℕ) (da db : ℚ) (v : ℕ) : ℚ :=
  if v = f 0 0 then -da
  else if v = f 1 0 then da
  else if v = f 0 1 then -db
  else if v = f 1 1 then db
  else 0

private theorem twoBlockDelta3_eval {d : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 d 3 1 1 E V W B f) (da db dc : ℚ) :
    twoBlockDelta3 f da db dc (f 0 0) = -da ∧
    twoBlockDelta3 f da db dc (f 1 0) = da ∧
    twoBlockDelta3 f da db dc (f 0 1) = -db ∧
    twoBlockDelta3 f da db dc (f 1 1) = db ∧
    twoBlockDelta3 f da db dc (f 0 2) = -dc ∧
    twoBlockDelta3 f da db dc (f 1 2) = dc ∧
    (∀ t < d, 2 ≤ t → ∀ i < 3, twoBlockDelta3 f da db dc (f t i) = 0) ∧
    (∀ u ∈ W, twoBlockDelta3 f da db dc u = 0) := by
  have hd := O.hP
  have hne : ∀ s t i j, s < d → t < d → i < 3 → j < 3 → (s ≠ t ∨ i ≠ j) → f s i ≠ f t j := by
    intro s t i j hs ht hi hj hdiff heq
    have ⟨hst, hij⟩ := O.f_inj hs ht hi hj heq
    rcases hdiff with h | h <;> exact h (by assumption)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold twoBlockDelta3
    exact ite_eq_true_of rfl _ _
  · unfold twoBlockDelta3
    rw [ite_eq_false_of (hne 1 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))),
        ite_eq_true_of rfl]
  · unfold twoBlockDelta3
    rw [ite_eq_false_of (hne 0 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        ite_eq_false_of (hne 0 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))),
        ite_eq_true_of rfl]
  · unfold twoBlockDelta3
    rw [ite_eq_false_of (hne 1 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))),
        ite_eq_false_of (hne 1 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        ite_eq_false_of (hne 1 0 1 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))),
        ite_eq_true_of rfl]
  · unfold twoBlockDelta3
    rw [ite_eq_false_of (hne 0 0 2 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        ite_eq_false_of (hne 0 1 2 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))),
        ite_eq_false_of (hne 0 0 2 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        ite_eq_false_of (hne 0 1 2 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))),
        ite_eq_true_of rfl]
  · unfold twoBlockDelta3
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact (hne 1 0 2 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) h1).elim
    · exact (hne 1 1 2 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) h2).elim
    · exact (hne 1 0 2 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) h3).elim
    · exact (hne 1 1 2 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) h4).elim
    · exact (hne 1 0 2 2 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) h5).elim
    · rfl
    · exact (h6 rfl).elim
  · intro t ht ht2 i hi
    unfold twoBlockDelta3
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact (hne t 0 i 0 ht (by omega) hi (by omega) (Or.inl (by omega)) h1).elim
    · exact (hne t 1 i 0 ht (by omega) hi (by omega) (Or.inl (by omega)) h2).elim
    · exact (hne t 0 i 1 ht (by omega) hi (by omega) (Or.inl (by omega)) h3).elim
    · exact (hne t 1 i 1 ht (by omega) hi (by omega) (Or.inl (by omega)) h4).elim
    · exact (hne t 0 i 2 ht (by omega) hi (by omega) (Or.inl (by omega)) h5).elim
    · exact (hne t 1 i 2 ht (by omega) hi (by omega) (Or.inl (by omega)) h6).elim
    · rfl
  · intro u huW
    unfold twoBlockDelta3
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact (O.f_not_W (by omega) (by omega) (h1 ▸ huW)).elim
    · exact (O.f_not_W (by omega) (by omega) (h2 ▸ huW)).elim
    · exact (O.f_not_W (by omega) (by omega) (h3 ▸ huW)).elim
    · exact (O.f_not_W (by omega) (by omega) (h4 ▸ huW)).elim
    · exact (O.f_not_W (by omega) (by omega) (h5 ▸ huW)).elim
    · exact (O.f_not_W (by omega) (by omega) (h6 ▸ huW)).elim
    · rfl

private theorem sum_V_twoBlockDelta3 {d : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 d 3 1 1 E V W B f) (da db dc : ℚ)
    (g : ℕ → ℚ → ℚ) (hg0 : ∀ v, g v 0 = 0) :
    ∑ v ∈ V, g v (twoBlockDelta3 f da db dc v) =
      g (f 0 0) (-da) + g (f 0 1) (-db) + g (f 0 2) (-dc) +
      g (f 1 0) da + g (f 1 1) db + g (f 1 2) dc := by
  have hd := O.hP
  obtain ⟨h00, h10, h01, h11, h02, h12, hge2, hW⟩ := twoBlockDelta3_eval O da db dc
  rw [O.sum_V_split]
  have hsumW : ∑ w ∈ W, g w (twoBlockDelta3 f da db dc w) = 0 :=
    sum_eq_zero fun w hw => by rw [hW w hw, hg0]
  rw [hsumW, add_zero]
  have h0mem : 0 ∈ range d := mem_range.mpr (by omega)
  have h1mem : 1 ∈ (range d).erase 0 := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  rw [← add_sum_erase _ _ h0mem, ← add_sum_erase _ _ h1mem]
  have hrest : ∑ t ∈ ((range d).erase 0).erase 1, ∑ i ∈ range 3, g (f t i) (twoBlockDelta3 f da db dc (f t i)) = 0 := by
    refine sum_eq_zero fun t ht => sum_eq_zero fun i hi => ?_
    have ht1 : t ≠ 1 := (mem_erase.mp ht).1
    have ht0 : t ≠ 0 := (mem_erase.mp (mem_erase.mp ht).2).1
    have htd : t < d := mem_range.mp (mem_erase.mp (mem_erase.mp ht).2).2
    rw [hge2 t htd (by omega) i (mem_range.mp hi), hg0]
  rw [hrest, add_zero]
  simp only [sum_range_succ, sum_range_zero, zero_add, h00, h10, h01, h11, h02, h12]
  ring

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

/-- **HEADLINE THEOREM 1 (100% Unconditional `θ = 0` Annihilation for ALL `d ≥ 3` and ALL `W`!):**
On EVERY `BalancedOffsetOrbit 3 d 3 1 1` (`q = 3, m = 3, k = 1, r₀ = 1`, ALL `d ≥ 3`, arbitrary `W`,
ZERO `Sat`, ZERO `NativeMerge`!), if `E (f 0 2) (f 1 0) = false` (`θ = 0`), then
`WeightedSD.SmallRow 3 E V` holds unconditionally via the exact 3-way 2-block primal weight shift
on `V.erase (f 0 0)`, `V.erase (f 0 1)`, and `V.erase (f 0 2)`! -/
theorem q3_offset_no_shortcut_smallRow {d : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 d 3 1 1 E V W B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    (hno : E (f 0 2) (f 1 0) = false) :
    WeightedSD.SmallRow 3 E V := by
  by_contra hbad
  have hd := O.hP
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  have hz_pos := strict_positive_of_proper_smallRow (small.induced free) z hz_nn hz_strict
  let w := BalancedOffsetOrbit.symWeight 3 d W f z
  have hw_pos : ∀ v ∈ V, 0 < w v := O.symWeight_pos hz_pos
  have hw_sym : ∀ t < d, ∀ i < 3, w (f t i) = w (f 0 i) := fun t ht i hi => O.symWeight_petal_eq z ht hi
  have hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v := O.symWeight_strict hz_strict
  have hV2 : 2 ≤ V.card := by have := O.card_V; omega
  -- Exact cross-arc table between B 0 and B 1 when θ = 0!
  have hcross_false : ∀ s < d, ∀ t < d, s ≠ t → ∀ i < 3, ∀ j < 3,
      (i = 0 ∨ (i = 1 ∧ 1 ≤ j) ∨ (i = 2 ∧ j ≠ 1)) → E (f s i) (f t j) = false := by
    intro s hs t ht hst i hi j hj hcase
    cases h : E (f s i) (f t j)
    · rfl
    · exfalso
      have h01 : E (f 0 i) (f 1 j) = true := (O.cross_sym s hs t ht hst i hi j hj).symm.trans h
      rcases hcase with rfl | ⟨rfl, hj1⟩ | ⟨rfl, hjne1⟩
      · have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) (by omega) hj h01; omega
      · have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) (by omega) hj h01; omega
      · by_cases hj0 : j = 0
        · rw [hj0] at h01; exact Bool.noConfusion (h01.symm.trans hno)
        · have hj2 : j = 2 := by omega
          rw [hj2] at h01
          have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) (by omega) (by omega) h01; omega
  have hchain_t : ∀ t < d, ∀ i, i + 1 < 3 → E (f t i) (f t (i + 1)) = true := by
    intro t ht i hi
    exact ((O.chain t ht).edge i ((O.card t ht).symm ▸ (by omega)) (i + 1) ((O.card t ht).symm ▸ hi)).mpr rfl
  have hchain_f : ∀ t < d, ∀ i < 3, ∀ j < 3, j ≠ i + 1 → E (f t i) (f t j) = false := by
    intro t ht i hi j hj hne'
    cases h : E (f t i) (f t j)
    · rfl
    · exact (hne' (((O.chain t ht).edge i ((O.card t ht).symm ▸ hi) j ((O.card t ht).symm ▸ hj)).mp h)).elim
  -- Master shift helper: given (da, db, dc) and a zero-out vertex x0 in B 0, if w + δ >= 0 on V \ {x0}
  -- and row_δ >= 0 on the 5 surviving vertices of B 0 ∪ B 1, contradiction!
  have shift_kill : ∀ (da db dc : ℚ) (x₀ : ℕ), x₀ ∈ V →
      w x₀ + twoBlockDelta3 f da db dc x₀ = 0 →
      (∀ v ∈ V.erase x₀, 0 ≤ w v + twoBlockDelta3 f da db dc v) →
      (f 0 0 ≠ x₀ → 0 ≤ -da - 3 * db) →
      (f 1 0 ≠ x₀ → 0 ≤ da + 3 * db) →
      (f 0 1 ≠ x₀ → 0 ≤ -db - 3 * dc + 3 * da) →
      (f 1 1 ≠ x₀ → 0 ≤ db + 3 * dc - 3 * da) →
      (f 0 2 ≠ x₀ → 0 ≤ -dc + 3 * db) →
      (f 1 2 ≠ x₀ → 0 ≤ dc - 3 * db) → False := by
    intro da db dc x₀ hx₀V hzero hnn hr00 hr10 hr01 hr11 hr02 hr12
    let δ := twoBlockDelta3 f da db dc
    let w' := fun v => w v + δ v
    obtain ⟨h00, h10, h01, h11, h02, h12, hge2, hW⟩ := twoBlockDelta3_eval O da db dc
    have hmass_eq : mass V w' = mass V w := by
      unfold mass
      have hsplit : ∑ v ∈ V, (w v + δ v) = (∑ v ∈ V, w v) + ∑ v ∈ V, δ v := sum_add_distrib
      have hdel0 : ∑ v ∈ V, δ v = 0 := by
        have h := sum_V_twoBlockDelta3 O da db dc (fun _ r => r) (fun _ => rfl)
        linarith
      dsimp only [w']; rw [hsplit, hdel0, add_zero]
    have hrow_add : ∀ u ∈ V, WeightedSD.row 3 E V w' u =
        WeightedSD.row 3 E V w u + (δ u + 3 * outW E V δ u) := by
      intro u _
      unfold WeightedSD.row outW
      have hsum : (∑ v ∈ V, if E u v = true then w' v else 0) =
          (∑ v ∈ V, if E u v = true then w v else 0) + ∑ v ∈ V, if E u v = true then δ v else 0 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        dsimp only [w']; split_ifs <;> ring
      dsimp only [w']; rw [hsum, Nat.cast_ofNat]; ring
    have hout_delta : ∀ u, outW E V δ u =
        (if E u (f 0 0) = true then -da else 0) + (if E u (f 0 1) = true then -db else 0) +
        (if E u (f 0 2) = true then -dc else 0) + (if E u (f 1 0) = true then da else 0) +
        (if E u (f 1 1) = true then db else 0) + (if E u (f 1 2) = true then dc else 0) := fun u =>
      sum_V_twoBlockDelta3 O da db dc (fun v r => if E u v = true then r else 0)
        (fun v => by split_ifs <;> rfl)
    refine smallRow_erase_zero_contra free small hx₀V hV2 hzero hnn fun u hu => ?_
    have huV : u ∈ V := (mem_erase.mp hu).2
    have hune : u ≠ x₀ := (mem_erase.mp hu).1
    rw [hmass_eq, hrow_add u huV]
    have hbase := hw_strict u huV
    have hnonneg_d : 0 ≤ δ u + 3 * outW E V δ u := by
      rcases O.mem_V_cases huV with ⟨t, ht, i, hi, rfl⟩ | huW
      · dsimp only [δ]
        by_cases ht2 : 2 ≤ t
        · rw [hge2 t ht ht2 i hi, hout_delta]
          have he0 : E (f t i) (f 0 0) = E (f t i) (f 1 0) :=
            (O.cross_sym t ht 0 (by omega) (by omega) i hi 0 (by omega)).trans
              (O.cross_sym t ht 1 (by omega) (by omega) i hi 0 (by omega)).symm
          have he1 : E (f t i) (f 0 1) = E (f t i) (f 1 1) :=
            (O.cross_sym t ht 0 (by omega) (by omega) i hi 1 (by omega)).trans
              (O.cross_sym t ht 1 (by omega) (by omega) i hi 1 (by omega)).symm
          have he2 : E (f t i) (f 0 2) = E (f t i) (f 1 2) :=
            (O.cross_sym t ht 0 (by omega) (by omega) i hi 2 (by omega)).trans
              (O.cross_sym t ht 1 (by omega) (by omega) i hi 2 (by omega)).symm
          rw [he0, he1, he2]; split_ifs <;> linarith
        · interval_cases t
          · interval_cases i
            · rw [h00, hout_delta,
                hchain_f 0 (by omega) 0 (by omega) 0 (by omega) (by omega),
                hchain_t 0 (by omega) 0 (by omega),
                hchain_f 0 (by omega) 0 (by omega) 2 (by omega) (by omega),
                hcross_false 0 (by omega) 1 (by omega) (by omega) 0 (by omega) 0 (by omega) (Or.inl rfl),
                hcross_false 0 (by omega) 1 (by omega) (by omega) 0 (by omega) 1 (by omega) (Or.inl rfl),
                hcross_false 0 (by omega) 1 (by omega) (by omega) 0 (by omega) 2 (by omega) (Or.inl rfl)]
              simp only [bool_ite_t, bool_ite_f]
              have := hr00 hune; linarith
            · rw [h01, hout_delta,
                hchain_f 0 (by omega) 1 (by omega) 0 (by omega) (by omega),
                hchain_f 0 (by omega) 1 (by omega) 1 (by omega) (by omega),
                hchain_t 0 (by omega) 1 (by omega),
                O.bridge_in 0 (by omega) 1 (by omega) (by omega),
                hcross_false 0 (by omega) 1 (by omega) (by omega) 1 (by omega) 1 (by omega) (Or.inr (Or.inl ⟨rfl, by omega⟩)),
                hcross_false 0 (by omega) 1 (by omega) (by omega) 1 (by omega) 2 (by omega) (Or.inr (Or.inl ⟨rfl, by omega⟩))]
              simp only [bool_ite_t, bool_ite_f]
              have := hr01 hune; linarith
            · rw [h02, hout_delta,
                hchain_f 0 (by omega) 2 (by omega) 0 (by omega) (by omega),
                hchain_f 0 (by omega) 2 (by omega) 1 (by omega) (by omega),
                hchain_f 0 (by omega) 2 (by omega) 2 (by omega) (by omega),
                hcross_false 0 (by omega) 1 (by omega) (by omega) 2 (by omega) 0 (by omega) (Or.inr (Or.inr ⟨rfl, by omega⟩)),
                O.bridge_out 0 (by omega) 1 (by omega) (by omega),
                hcross_false 0 (by omega) 1 (by omega) (by omega) 2 (by omega) 2 (by omega) (Or.inr (Or.inr ⟨rfl, by omega⟩))]
              simp only [bool_ite_t, bool_ite_f]
              have := hr02 hune; linarith
          · interval_cases i
            · rw [h10, hout_delta,
                hcross_false 1 (by omega) 0 (by omega) (by omega) 0 (by omega) 0 (by omega) (Or.inl rfl),
                hcross_false 1 (by omega) 0 (by omega) (by omega) 0 (by omega) 1 (by omega) (Or.inl rfl),
                hcross_false 1 (by omega) 0 (by omega) (by omega) 0 (by omega) 2 (by omega) (Or.inl rfl),
                hchain_f 1 (by omega) 0 (by omega) 0 (by omega) (by omega),
                hchain_t 1 (by omega) 0 (by omega),
                hchain_f 1 (by omega) 0 (by omega) 2 (by omega) (by omega)]
              simp only [bool_ite_t, bool_ite_f]
              have := hr10 hune; linarith
            · rw [h11, hout_delta,
                O.bridge_in 1 (by omega) 0 (by omega) (by omega),
                hcross_false 1 (by omega) 0 (by omega) (by omega) 1 (by omega) 1 (by omega) (Or.inr (Or.inl ⟨rfl, by omega⟩)),
                hcross_false 1 (by omega) 0 (by omega) (by omega) 1 (by omega) 2 (by omega) (Or.inr (Or.inl ⟨rfl, by omega⟩)),
                hchain_f 1 (by omega) 1 (by omega) 0 (by omega) (by omega),
                hchain_f 1 (by omega) 1 (by omega) 1 (by omega) (by omega),
                hchain_t 1 (by omega) 1 (by omega)]
              simp only [bool_ite_t, bool_ite_f]
              have := hr11 hune; linarith
            · rw [h12, hout_delta,
                hcross_false 1 (by omega) 0 (by omega) (by omega) 2 (by omega) 0 (by omega) (Or.inr (Or.inr ⟨rfl, by omega⟩)),
                O.bridge_out 1 (by omega) 0 (by omega) (by omega),
                hcross_false 1 (by omega) 0 (by omega) (by omega) 2 (by omega) 2 (by omega) (Or.inr (Or.inr ⟨rfl, by omega⟩)),
                hchain_f 1 (by omega) 2 (by omega) 0 (by omega) (by omega),
                hchain_f 1 (by omega) 2 (by omega) 1 (by omega) (by omega),
                hchain_f 1 (by omega) 2 (by omega) 2 (by omega) (by omega)]
              simp only [bool_ite_t, bool_ite_f]
              have := hr12 hune; linarith
      · dsimp only [δ]
        rw [hW u huW, hout_delta,
          O.inW 1 (by omega) 0 (by omega) u huW,
          O.inW 1 (by omega) 1 (by omega) u huW,
          O.inW 1 (by omega) 2 (by omega) u huW]
        split_ifs <;> linarith
    linarith
  -- Now dispatch the 3 exhaustive cases on (a, b, c) > 0!
  let a := w (f 0 0)
  let b := w (f 0 1)
  let c := w (f 0 2)
  have ha : 0 < a := hw_pos _ (O.f_mem_V (by omega) (by omega))
  have hb : 0 < b := hw_pos _ (O.f_mem_V (by omega) (by omega))
  have hc : 0 < c := hw_pos _ (O.f_mem_V (by omega) (by omega))
  have hw10 : w (f 1 0) = a := hw_sym 1 (by omega) 0 (by omega)
  have hw11 : w (f 1 1) = b := hw_sym 1 (by omega) 1 (by omega)
  have hw12 : w (f 1 2) = c := hw_sym 1 (by omega) 2 (by omega)
  have hnn_helper : ∀ (da db dc : ℚ) (x₀ : ℕ),
      (0 ≤ a - da) → (0 ≤ a + da) → (0 ≤ b - db) → (0 ≤ b + db) →
      (0 ≤ c - dc) → (0 ≤ c + dc) →
      ∀ v ∈ V.erase x₀, 0 ≤ w v + twoBlockDelta3 f da db dc v := by
    intro da db dc x₀ h1 h2 h3 h4 h5 h6 v hv
    have hvV := (mem_erase.mp hv).2
    obtain ⟨e00, e10, e01, e11, e02, e12, ege2, eW⟩ := twoBlockDelta3_eval O da db dc
    rcases O.mem_V_cases hvV with ⟨t, ht, i, hi, rfl⟩ | hvW
    · by_cases ht2 : 2 ≤ t
      · rw [ege2 t ht ht2 i hi, add_zero]; exact (hw_pos _ hvV).le
      · interval_cases t
        · interval_cases i
          · rw [e00]; change 0 ≤ a + -da; linarith
          · rw [e01]; change 0 ≤ b + -db; linarith
          · rw [e02]; change 0 ≤ c + -dc; linarith
        · interval_cases i
          · rw [e10, hw10]; linarith
          · rw [e11, hw11]; linarith
          · rw [e12, hw12]; linarith
    · rw [eW v hvW, add_zero]; exact (hw_pos v hvV).le
  by_cases hcase1 : 3 * a ≤ 10 * b ∧ 9 * a ≤ 10 * c
  · obtain ⟨e00, _, _, _, _, _, _, _⟩ := twoBlockDelta3_eval O a (3 / 10 * a) (9 / 10 * a)
    exact shift_kill a (3 / 10 * a) (9 / 10 * a) (f 0 0) (O.f_mem_V (by omega) (by omega))
      (by rw [e00]; change a + -a = 0; ring)
      (hnn_helper a (3 / 10 * a) (9 / 10 * a) (f 0 0) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (fun h => (h rfl).elim) (fun _ => by linarith) (fun _ => by linarith)
      (fun _ => by linarith) (fun _ => by linarith) (fun _ => by linarith)
  · by_cases hcase2 : 3 * c ≤ 10 * b ∧ 9 * c ≤ 10 * a
    · obtain ⟨_, _, _, _, e02, _, _, _⟩ := twoBlockDelta3_eval O (9 / 10 * c) (-(3 / 10) * c) c
      exact shift_kill (9 / 10 * c) (-(3 / 10) * c) c (f 0 2) (O.f_mem_V (by omega) (by omega))
        (by rw [e02]; change c + -c = 0; ring)
        (hnn_helper (9 / 10 * c) (-(3 / 10) * c) c (f 0 2) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith))
        (fun _ => by linarith) (fun _ => by linarith) (fun _ => by linarith)
        (fun _ => by linarith) (fun h => (h rfl).elim) (fun _ => by linarith)
    · have h3ba : 3 * b ≤ a ∧ 3 * b ≤ c := by
        by_cases h1 : 3 * a ≤ 10 * b
        · have h1b : 10 * c < 9 * a := lt_of_not_ge fun h => hcase1 ⟨h1, h⟩
          have h2a : 10 * b < 3 * c := lt_of_not_ge fun h => hcase2 ⟨h, by linarith⟩
          exact ⟨by linarith, by linarith⟩
        · have h1a : 10 * b < 3 * a := lt_of_not_ge h1
          by_cases h2 : 3 * c ≤ 10 * b
          · have h2b : 10 * a < 9 * c := lt_of_not_ge fun h => hcase2 ⟨h2, h⟩
            exact ⟨by linarith, by linarith⟩
          · have h2a : 10 * b < 3 * c := lt_of_not_ge h2
            exact ⟨by linarith, by linarith⟩
      obtain ⟨_, _, e01, _, _, _, _, _⟩ := twoBlockDelta3_eval O (-(3 * b)) b (3 * b)
      exact shift_kill (-(3 * b)) b (3 * b) (f 0 1) (O.f_mem_V (by omega) (by omega))
        (by rw [e01]; change b + -b = 0; ring)
        (hnn_helper (-(3 * b)) b (3 * b) (f 0 1) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith))
        (fun _ => by linarith) (fun _ => by linarith) (fun h => (h rfl).elim)
        (fun _ => by linarith) (fun _ => by linarith) (fun _ => by linarith)

/-- **TWO-BLOCK SHIFT RATIO FLOOR FOR ALL `q = 3` `P`-PETAL FLOWERS (`P ≥ 3`):**
Applying the exact same 2-block shift on `V.erase (f 0 0)` (`Δ = (a, 3 a)`) and `V.erase (f 0 1)`
(`Δ = (-3 b, b)`) proves `w (f 0 1) < 3 * w (f 0 0) ∧ w (f 0 0) < 3 * w (f 0 1)` on ANY
petal-symmetric positive strict row witness `w`! -/
theorem q3_petal_two_block_ratio_bounds {P : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 P 2 2 0 E V W B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ} (hw_pos : ∀ v ∈ V, 0 < w v)
    (hw_sym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i))
    (hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) :
    w (f 0 1) < 3 * w (f 0 0) ∧ w (f 0 0) < 3 * w (f 0 1) := by
  have hP := O.hP
  have hV2 : 2 ≤ V.card := by have := O.card_V; omega
  have hne : ∀ s t i j, s < P → t < P → i < 2 → j < 2 → (s ≠ t ∨ i ≠ j) → f s i ≠ f t j := by
    intro s t i j hs ht hi hj hdiff heq
    have ⟨hst, hij⟩ := O.f_inj hs ht hi hj heq
    rcases hdiff with h | h <;> exact h (by assumption)
  have deval : ∀ (da db : ℚ),
      twoBlockDelta2 f da db (f 0 0) = -da ∧
      twoBlockDelta2 f da db (f 1 0) = da ∧
      twoBlockDelta2 f da db (f 0 1) = -db ∧
      twoBlockDelta2 f da db (f 1 1) = db ∧
      (∀ t < P, 2 ≤ t → ∀ i < 2, twoBlockDelta2 f da db (f t i) = 0) ∧
      (∀ u ∈ W, twoBlockDelta2 f da db u = 0) := by
    intro da db
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold twoBlockDelta2
      exact ite_eq_true_of rfl _ _
    · unfold twoBlockDelta2
      rw [ite_eq_false_of (hne 1 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))),
          ite_eq_true_of rfl]
    · unfold twoBlockDelta2
      rw [ite_eq_false_of (hne 0 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
          ite_eq_false_of (hne 0 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))),
          ite_eq_true_of rfl]
    · unfold twoBlockDelta2; split_ifs with h1 h2 h3 h4
      · exact (hne 1 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) h1).elim
      · exact (hne 1 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) h2).elim
      · exact (hne 1 0 1 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) h3).elim
      · rfl
      · exact (h4 rfl).elim
    · intro t ht ht2 i hi; unfold twoBlockDelta2; split_ifs with h1 h2 h3 h4
      · exact (hne t 0 i 0 ht (by omega) hi (by omega) (Or.inl (by omega)) h1).elim
      · exact (hne t 1 i 0 ht (by omega) hi (by omega) (Or.inl (by omega)) h2).elim
      · exact (hne t 0 i 1 ht (by omega) hi (by omega) (Or.inl (by omega)) h3).elim
      · exact (hne t 1 i 1 ht (by omega) hi (by omega) (Or.inl (by omega)) h4).elim
      · rfl
    · intro u huW; unfold twoBlockDelta2; split_ifs with h1 h2 h3 h4
      · exact (O.f_not_W (by omega) (by omega) (h1 ▸ huW)).elim
      · exact (O.f_not_W (by omega) (by omega) (h2 ▸ huW)).elim
      · exact (O.f_not_W (by omega) (by omega) (h3 ▸ huW)).elim
      · exact (O.f_not_W (by omega) (by omega) (h4 ▸ huW)).elim
      · rfl
  have sum_d2 : ∀ (da db : ℚ) (g : ℕ → ℚ → ℚ), (∀ v, g v 0 = 0) →
      ∑ v ∈ V, g v (twoBlockDelta2 f da db v) =
        g (f 0 0) (-da) + g (f 0 1) (-db) + g (f 1 0) da + g (f 1 1) db := by
    intro da db g hg0
    obtain ⟨e00, e10, e01, e11, ege2, eW⟩ := deval da db
    rw [O.sum_V_split]
    have hsumW : ∑ u ∈ W, g u (twoBlockDelta2 f da db u) = 0 :=
      sum_eq_zero fun u hu => by rw [eW u hu, hg0]
    rw [hsumW, add_zero]
    have h0mem : 0 ∈ range P := mem_range.mpr (by omega)
    have h1mem : 1 ∈ (range P).erase 0 := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
    rw [← add_sum_erase _ _ h0mem, ← add_sum_erase _ _ h1mem]
    have hrest : ∑ t ∈ ((range P).erase 0).erase 1, ∑ i ∈ range 2, g (f t i) (twoBlockDelta2 f da db (f t i)) = 0 := by
      refine sum_eq_zero fun t ht => sum_eq_zero fun i hi => ?_
      have ht1 : t ≠ 1 := (mem_erase.mp ht).1
      have ht0 : t ≠ 0 := (mem_erase.mp (mem_erase.mp ht).2).1
      have htd : t < P := mem_range.mp (mem_erase.mp (mem_erase.mp ht).2).2
      rw [ege2 t htd (by omega) i (mem_range.mp hi), hg0]
    rw [hrest, add_zero]
    simp only [sum_range_succ, sum_range_zero, zero_add, e00, e10, e01, e11]
    ring
  have hchain_t : ∀ t < P, E (f t 0) (f t 1) = true := fun t ht =>
    ((O.chain t ht).edge 0 ((O.card t ht).symm ▸ (by omega)) 1 ((O.card t ht).symm ▸ (by omega))).mpr rfl
  have hchain_f : ∀ t < P, ∀ i < 2, ∀ j < 2, j ≠ i + 1 → E (f t i) (f t j) = false := by
    intro t ht i hi j hj hne'
    cases h : E (f t i) (f t j)
    · rfl
    · exact (hne' (((O.chain t ht).edge i ((O.card t ht).symm ▸ hi) j ((O.card t ht).symm ▸ hj)).mp h)).elim
  have hcross_false : ∀ s < P, ∀ t < P, s ≠ t → ∀ i < 2, ∀ j < 2,
      (i = 0 ∨ j = 1) → E (f s i) (f t j) = false := by
    intro s hs t ht hst i hi j hj hcase
    cases h : E (f s i) (f t j)
    · rfl
    · exfalso
      have := O.offset_cross_arc_bound free hs ht hst hi hj h
      rcases hcase with rfl | rfl <;> omega
  let a := w (f 0 0)
  let b := w (f 0 1)
  have ha : 0 < a := hw_pos _ (O.f_mem_V (by omega) (by omega))
  have hb : 0 < b := hw_pos _ (O.f_mem_V (by omega) (by omega))
  have hw10 : w (f 1 0) = a := hw_sym 1 (by omega) 0 (by omega)
  have hw11 : w (f 1 1) = b := hw_sym 1 (by omega) 1 (by omega)
  have shift_kill2 : ∀ (da db : ℚ) (x₀ : ℕ), x₀ ∈ V →
      w x₀ + twoBlockDelta2 f da db x₀ = 0 →
      0 ≤ a - da → 0 ≤ a + da → 0 ≤ b - db → 0 ≤ b + db →
      (f 0 0 ≠ x₀ → 0 ≤ -da - 3 * db) →
      (f 1 0 ≠ x₀ → 0 ≤ da + 3 * db) →
      (f 0 1 ≠ x₀ → 0 ≤ -db + 3 * da) →
      (f 1 1 ≠ x₀ → 0 ≤ db - 3 * da) → False := by
    intro da db x₀ hx₀V hzero h1 h2 h3 h4 hr00 hr10 hr01 hr11
    let δ := twoBlockDelta2 f da db
    let w' := fun v => w v + δ v
    obtain ⟨e00, e10, e01, e11, ege2, eW⟩ := deval da db
    have hnn : ∀ v ∈ V.erase x₀, 0 ≤ w' v := by
      intro v hv
      have hvV := (mem_erase.mp hv).2
      dsimp only [w', δ]
      rcases O.mem_V_cases hvV with ⟨t, ht, i, hi, rfl⟩ | hvW
      · by_cases ht2 : 2 ≤ t
        · rw [ege2 t ht ht2 i hi, add_zero]; exact (hw_pos _ hvV).le
        · interval_cases t
          · interval_cases i
            · rw [e00]; change 0 ≤ a + -da; linarith
            · rw [e01]; change 0 ≤ b + -db; linarith
          · interval_cases i
            · rw [e10, hw10]; linarith
            · rw [e11, hw11]; linarith
      · rw [eW v hvW, add_zero]; exact (hw_pos v hvV).le
    have hmass_eq : mass V w' = mass V w := by
      unfold mass
      have hsplit : ∑ v ∈ V, (w v + δ v) = (∑ v ∈ V, w v) + ∑ v ∈ V, δ v := sum_add_distrib
      have hdel0 : ∑ v ∈ V, δ v = 0 := by
        have h := sum_d2 da db (fun _ r => r) (fun _ => rfl); linarith
      dsimp only [w']; rw [hsplit, hdel0, add_zero]
    have hrow_add : ∀ u ∈ V, WeightedSD.row 3 E V w' u =
        WeightedSD.row 3 E V w u + (δ u + 3 * outW E V δ u) := by
      intro u _
      unfold WeightedSD.row outW
      have hsum : (∑ v ∈ V, if E u v = true then w' v else 0) =
          (∑ v ∈ V, if E u v = true then w v else 0) + ∑ v ∈ V, if E u v = true then δ v else 0 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        dsimp only [w']; split_ifs <;> ring
      dsimp only [w']; rw [hsum, Nat.cast_ofNat]; ring
    have hout_delta : ∀ u, outW E V δ u =
        (if E u (f 0 0) = true then -da else 0) + (if E u (f 0 1) = true then -db else 0) +
        (if E u (f 1 0) = true then da else 0) + (if E u (f 1 1) = true then db else 0) := fun u =>
      sum_d2 da db (fun v r => if E u v = true then r else 0) (fun _ => by split_ifs <;> rfl)
    refine smallRow_erase_zero_contra free small hx₀V hV2 hzero hnn fun u hu => ?_
    have huV := (mem_erase.mp hu).2
    have hune := (mem_erase.mp hu).1
    rw [hmass_eq, hrow_add u huV]
    have hbase := hw_strict u huV
    have hnonneg_d : 0 ≤ δ u + 3 * outW E V δ u := by
      rcases O.mem_V_cases huV with ⟨t, ht, i, hi, rfl⟩ | huW
      · dsimp only [δ]
        by_cases ht2 : 2 ≤ t
        · rw [ege2 t ht ht2 i hi, hout_delta]
          have he0 : E (f t i) (f 0 0) = E (f t i) (f 1 0) :=
            (O.cross_sym t ht 0 (by omega) (by omega) i hi 0 (by omega)).trans
              (O.cross_sym t ht 1 (by omega) (by omega) i hi 0 (by omega)).symm
          have he1 : E (f t i) (f 0 1) = E (f t i) (f 1 1) :=
            (O.cross_sym t ht 0 (by omega) (by omega) i hi 1 (by omega)).trans
              (O.cross_sym t ht 1 (by omega) (by omega) i hi 1 (by omega)).symm
          rw [he0, he1]; split_ifs <;> linarith
        · interval_cases t
          · interval_cases i
            · rw [e00, hout_delta,
                hchain_f 0 (by omega) 0 (by omega) 0 (by omega) (by omega),
                hchain_t 0 (by omega),
                hcross_false 0 (by omega) 1 (by omega) (by omega) 0 (by omega) 0 (by omega) (Or.inl rfl),
                hcross_false 0 (by omega) 1 (by omega) (by omega) 0 (by omega) 1 (by omega) (Or.inl rfl)]
              simp only [bool_ite_t, bool_ite_f]
              have := hr00 hune; linarith
            · rw [e01, hout_delta,
                hchain_f 0 (by omega) 1 (by omega) 0 (by omega) (by omega),
                hchain_f 0 (by omega) 1 (by omega) 1 (by omega) (by omega),
                O.bridge_out 0 (by omega) 1 (by omega) (by omega),
                hcross_false 0 (by omega) 1 (by omega) (by omega) 1 (by omega) 1 (by omega) (Or.inr rfl)]
              simp only [bool_ite_t, bool_ite_f]
              have := hr01 hune; linarith
          · interval_cases i
            · rw [e10, hout_delta,
                hcross_false 1 (by omega) 0 (by omega) (by omega) 0 (by omega) 0 (by omega) (Or.inl rfl),
                hcross_false 1 (by omega) 0 (by omega) (by omega) 0 (by omega) 1 (by omega) (Or.inl rfl),
                hchain_f 1 (by omega) 0 (by omega) 0 (by omega) (by omega),
                hchain_t 1 (by omega)]
              simp only [bool_ite_t, bool_ite_f]
              have := hr10 hune; linarith
            · rw [e11, hout_delta,
                O.bridge_out 1 (by omega) 0 (by omega) (by omega),
                hcross_false 1 (by omega) 0 (by omega) (by omega) 1 (by omega) 1 (by omega) (Or.inr rfl),
                hchain_f 1 (by omega) 1 (by omega) 0 (by omega) (by omega),
                hchain_f 1 (by omega) 1 (by omega) 1 (by omega) (by omega)]
              simp only [bool_ite_t, bool_ite_f]
              have := hr11 hune; linarith
      · dsimp only [δ]
        rw [eW u huW, hout_delta,
          O.inW 1 (by omega) 0 (by omega) u huW,
          O.inW 1 (by omega) 1 (by omega) u huW]
        split_ifs <;> linarith
    linarith
  constructor
  · by_contra hle
    have h3ab : 3 * a ≤ b := le_of_not_gt hle
    obtain ⟨e00, _, _, _, _, _⟩ := deval a (3 * a)
    exact shift_kill2 a (3 * a) (f 0 0) (O.f_mem_V (by omega) (by omega))
      (by rw [e00]; change a + -a = 0; ring) (by linarith) (by linarith) (by linarith) (by linarith)
      (fun h => (h rfl).elim) (fun _ => by linarith) (fun _ => by linarith) (fun _ => by linarith)
  · by_contra hle
    have h3ba : 3 * b ≤ a := le_of_not_gt hle
    obtain ⟨_, _, e01, _, _, _⟩ := deval (-(3 * b)) b
    exact shift_kill2 (-(3 * b)) b (f 0 1) (O.f_mem_V (by omega) (by omega))
      (by rw [e01]; change b + -b = 0; ring) (by linarith) (by linarith) (by linarith) (by linarith)
      (fun _ => by linarith) (fun _ => by linarith) (fun h => (h rfl).elim) (fun _ => by linarith)

end TwoBlockPrimalShift

/-! ### 2. `θ = 1` Complete Structural Locking, `BRsub.Sat 3` Connectors & Upgraded `IsoOrbit.q3_k1_sharp_frontier` -/

section Q3OffsetTheta1Locking

/-- Core one-sided `θ = 1` exterior locking helper (`U_a ∪ U_b` disjoint from `V_any`,
sharp exterior mass bound, and unconditional `U_b ≠ ∅` for all `d ≥ 3`), factored so
`O.reverse` immediately delivers `V_b ≠ ∅` in 5 lines. -/
private theorem q3_offset_theta1_core {d : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 d 3 1 1 E V W B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    (hshort : E (f 0 2) (f 1 0) = true) :
    (∀ u ∈ W, (E (f 0 0) u = true ∨ E (f 0 1) u = true) →
      E u (f 0 0) = false ∧ E u (f 0 1) = false ∧ E u (f 0 2) = false) ∧
    (∀ w : ℕ → ℚ, (∀ v ∈ V, 0 < w v) → (∀ t < d, ∀ i < 3, w (f t i) = w (f 0 i)) →
      (∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) →
      (5 * (d : ℚ) - 2) * w (f 0 0) + (5 * (d : ℚ) - 6) * w (f 0 1) + 5 * (d : ℚ) * w (f 0 2) <
        4 * mass W w) ∧
    (¬ WeightedSD.SmallRow 3 E V → (outN E W (f 0 1)).Nonempty) := by
  have hd := O.hP
  have hdisjW_ab : ∀ u ∈ W, (E (f 0 0) u = true ∨ E (f 0 1) u = true) →
      E u (f 0 0) = false ∧ E u (f 0 1) = false ∧ E u (f 0 2) = false := by
    intro u huW hsrc
    have huV : u ∈ V := O.ext_sub_V huW
    have hba : E (f 1 1) (f 0 0) = true := O.bridge_in 1 (by omega) 0 (by omega) (by omega)
    have hcb : E (f 1 2) (f 0 1) = true := O.bridge_out 1 (by omega) 0 (by omega) (by omega)
    have hca : E (f 1 2) (f 0 0) = true :=
      (O.cross_sym 1 (by omega) 0 (by omega) (by omega) 2 (by omega) 0 (by omega)).trans hshort
    have hab0 : E (f 0 0) (f 0 1) = true :=
      ((O.chain 0 (by omega)).edge 0 (by rw [O.card 0 (by omega)]; omega) 1 (by rw [O.card 0 (by omega)]; omega)).mpr rfl
    rcases hsrc with ha0u | hb0u
    · refine ⟨?_, ?_, ?_⟩
      · cases h : E u (f 0 0)
        · rfl
        · exact (free (f 0 0) 2 (by omega) (by omega)
            (Walk.step huV ha0u (Walk.step (O.f_mem_V (by omega) (by omega)) h (Walk.refl _)))).elim
      · cases h : E u (f 0 1)
        · rfl
        · have hu1 : E u (f 1 1) = true := (O.inW 1 (by omega) 1 (by omega) u huW).trans h
          exact (free (f 0 0) 3 (by omega) le_rfl
            (Walk.step huV ha0u (Walk.step (O.f_mem_V (by omega) (by omega)) hu1
              (Walk.step (O.f_mem_V (by omega) (by omega)) hba (Walk.refl _))))).elim
      · cases h : E u (f 0 2)
        · rfl
        · have hu2 : E u (f 1 2) = true := (O.inW 1 (by omega) 2 (by omega) u huW).trans h
          exact (free (f 0 0) 3 (by omega) le_rfl
            (Walk.step huV ha0u (Walk.step (O.f_mem_V (by omega) (by omega)) hu2
              (Walk.step (O.f_mem_V (by omega) (by omega)) hca (Walk.refl _))))).elim
    · refine ⟨?_, ?_, ?_⟩
      · cases h : E u (f 0 0)
        · rfl
        · exact (free (f 0 0) 3 (by omega) le_rfl
            (Walk.step (O.f_mem_V (by omega) (by omega)) hab0 (Walk.step huV hb0u
              (Walk.step (O.f_mem_V (by omega) (by omega)) h (Walk.refl _))))).elim
      · cases h : E u (f 0 1)
        · rfl
        · exact (free (f 0 1) 2 (by omega) (by omega)
            (Walk.step huV hb0u (Walk.step (O.f_mem_V (by omega) (by omega)) h (Walk.refl _)))).elim
      · cases h : E u (f 0 2)
        · rfl
        · have hu2 : E u (f 1 2) = true := (O.inW 1 (by omega) 2 (by omega) u huW).trans h
          exact (free (f 0 1) 3 (by omega) le_rfl
            (Walk.step huV hb0u (Walk.step (O.f_mem_V (by omega) (by omega)) hu2
              (Walk.step (O.f_mem_V (by omega) (by omega)) hcb (Walk.refl _))))).elim
  have hmass_bd : ∀ w : ℕ → ℚ, (∀ v ∈ V, 0 < w v) → (∀ t < d, ∀ i < 3, w (f t i) = w (f 0 i)) →
      (∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) →
      (5 * (d : ℚ) - 2) * w (f 0 0) + (5 * (d : ℚ) - 6) * w (f 0 1) + 5 * (d : ℚ) * w (f 0 2) <
        4 * mass W w := by
    intro w hw_pos hw_sym hw_strict
    let a := w (f 0 0); let b := w (f 0 1); let c := w (f 0 2)
    have hmassV : mass V w = (d : ℚ) * (a + b + c) + mass W w := by
      rw [O.sym_mass hw_sym, sum_range_succ, sum_range_succ, sum_range_one]
    have hUa_ne : (outN E W (f 0 0)).Nonempty := by
      obtain ⟨i, hi, hne⟩ := O.offset_exists_entry_nonempty free hw_pos hw_sym hw_strict
      have hi0 : i = 0 := by omega
      rwa [hi0] at hne
    have hrow0 : mass V w < a + 3 * b + 3 * mass (outN E W (f 0 0)) w := by
      have hst := hw_strict (f 0 0) (O.f_mem_V (by omega) (by omega))
      rw [O.sym_row_lt_L free hw_sym (i := 0) (by decide), Nat.cast_ofNat] at hst
      exact hst
    let Vany := W.filter (fun u => E u (f 0 0) = true ∨ E u (f 0 1) = true ∨ E u (f 0 2) = true)
    let W0 := W \ Vany
    have hUa_sub_W0 : outN E W (f 0 0) ⊆ W0 := by
      intro u hu
      have huW := (mem_outN.mp hu).1
      have ha0u := (mem_outN.mp hu).2
      have ⟨h0, h1, h2⟩ := hdisjW_ab u huW (Or.inl ha0u)
      refine mem_sdiff.mpr ⟨huW, fun hmem => ?_⟩
      rcases (mem_filter.mp hmem).2 with hc | hc | hc
      · exact Bool.noConfusion (hc.symm.trans h0)
      · exact Bool.noConfusion (hc.symm.trans h1)
      · exact Bool.noConfusion (hc.symm.trans h2)
    have hW0_ne : W0.Nonempty := hUa_ne.mono hUa_sub_W0
    have hW0_sub_V : W0 ⊆ V := sdiff_subset.trans O.ext_sub_V
    have hW0_ne_V : W0 ≠ V := fun heq =>
      O.f_not_W (t := 0) (i := 0) (by omega) (by omega)
        (sdiff_subset (heq.symm ▸ O.f_mem_V (t := 0) (i := 0) (by omega) (by omega)))
    obtain ⟨u0, hu0W0, hsmall_u0⟩ := (small.induced free W0 hW0_sub_V hW0_ne_V) w
      (fun v hv => (hw_pos v (hW0_sub_V hv)).le) hW0_ne
    have hu0W : u0 ∈ W := (mem_sdiff.mp hu0W0).1
    have hu0_noM : ∀ t < d, ∀ i < 3, E u0 (f t i) = false := by
      intro t ht i hi
      rw [O.inW t ht i hi u0 hu0W]
      have hnotV : u0 ∉ Vany := (mem_sdiff.mp hu0W0).2
      cases h : E u0 (f 0 i)
      · rfl
      · exfalso; apply hnotV; refine mem_filter.mpr ⟨hu0W, ?_⟩
        interval_cases i
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    have hout_u0_le : outW E V w u0 ≤ outW E W0 w u0 + mass Vany w := by
      have hW_eq : W0 ∪ Vany = W := sdiff_union_of_subset (filter_subset _ W)
      have hW_disj : Disjoint W0 Vany := disjoint_sdiff_self_left
      have hV_out : outW E V w u0 = outW E W w u0 := by
        unfold outW
        rw [O.sum_V_split]
        have hM0 : ∑ t ∈ range d, ∑ i ∈ range 3, (if E u0 (f t i) = true then w (f t i) else 0) = 0 := by
          refine sum_eq_zero fun t ht => sum_eq_zero fun i hi => ?_
          rw [hu0_noM t (mem_range.mp ht) i (mem_range.mp hi), bool_ite_f]
        rw [hM0, zero_add]
      rw [hV_out, outW, ← hW_eq, sum_union hW_disj]
      change outW E W0 w u0 + (∑ v ∈ Vany, if E u0 v = true then w v else 0) ≤ outW E W0 w u0 + mass Vany w
      have hVany_le : (∑ v ∈ Vany, if E u0 v = true then w v else 0) ≤ mass Vany w := by
        unfold mass
        refine sum_le_sum fun v hv => ?_
        split_ifs
        · exact le_rfl
        · exact (hw_pos v (O.ext_sub_V (filter_subset _ W hv))).le
      linarith
    have hmassW_split : mass W0 w + mass Vany w = mass W w := by
      unfold mass
      rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset (filter_subset _ W)]
    have hVany_low : mass V w < mass W w + 2 * mass Vany w := by
      have hst := hw_strict u0 (hW0_sub_V hu0W0)
      unfold WeightedSD.row at hst hsmall_u0
      rw [Nat.cast_ofNat] at hst hsmall_u0
      linarith
    have hUa_le_W0 : mass (outN E W (f 0 0)) w ≤ mass W0 w :=
      mass_mono hUa_sub_W0 fun v hv => (hw_pos v (hW0_sub_V hv)).le
    have h5V : 5 * mass V w < 2 * a + 6 * b + 9 * mass W w := by linarith
    have hring : (5 * (d : ℚ) - 2) * a + (5 * (d : ℚ) - 6) * b + 5 * (d : ℚ) * c =
        5 * ((d : ℚ) * (a + b + c)) - 2 * a - 6 * b := by ring
    linarith
  have hUb_ne : ¬ WeightedSD.SmallRow 3 E V → (outN E W (f 0 1)).Nonempty := by
    intro hbad
    by_contra hemp
    have hUb_eq : outN E W (f 0 1) = ∅ := not_nonempty_iff_eq_empty.mp hemp
    obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
    have hz_pos := strict_positive_of_proper_smallRow (small.induced free) z hz_nn hz_strict
    let w := BalancedOffsetOrbit.symWeight 3 d W f z
    have hw_pos : ∀ v ∈ V, 0 < w v := O.symWeight_pos hz_pos
    have hw_sym : ∀ t < d, ∀ i < 3, w (f t i) = w (f 0 i) := fun t ht i hi => O.symWeight_petal_eq z ht hi
    have hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v := O.symWeight_strict hz_strict
    let a := w (f 0 0); let b := w (f 0 1); let c := w (f 0 2)
    have ha : 0 < a := hw_pos _ (O.f_mem_V (by omega) (by omega))
    have hc : 0 < c := hw_pos _ (O.f_mem_V (by omega) (by omega))
    have hmassV : mass V w = (d : ℚ) * (a + b + c) + mass W w := by
      rw [O.sym_mass hw_sym, sum_range_succ, sum_range_succ, sum_range_one]
    have hWbd := hmass_bd w hw_pos hw_sym hw_strict
    have hrat0 : ((d : ℚ) - 1) * a < 3 * b := by
      have h := O.offset_ratio_lt_L free small hw_pos hw_sym hw_strict (i := 0) (by decide)
      rw [Nat.cast_ofNat] at h
      exact h
    have hrow1 : mass V w < b + 3 * c + 3 * ((d : ℚ) - 1) * a := by
      have hst := hw_strict (f 0 1) (O.f_mem_V (by omega) (by omega))
      rw [O.sym_row_general hw_sym (i := 1) (by omega)] at hst
      have hcross1 : (∑ j ∈ range 3, if E (f 0 1) (f 1 j) = true then w (f 0 j) else 0) = a := by
        rw [sum_range_succ, sum_range_succ, sum_range_one]
        have h10 : E (f 0 1) (f 1 0) = true := O.bridge_in 0 (by omega) 1 (by omega) (by omega)
        have h11 : E (f 0 1) (f 1 1) = false := by
          cases h : E (f 0 1) (f 1 1)
          · rfl
          · have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) (by omega) (by omega) h; omega
        have h12 : E (f 0 1) (f 1 2) = false := by
          cases h : E (f 0 1) (f 1 2)
          · rfl
          · have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) (by omega) (by omega) h; omega
        rw [h10, h11, h12]
        simp only [bool_ite_t, bool_ite_f]
        change a + 0 + 0 = a
        ring
      have hout1_zero : mass (outN E W (f 0 1)) w = 0 := by rw [hUb_eq, mass, sum_empty]
      have hite : (if (1 : ℕ) + 1 < 3 then w (f 0 (1 + 1)) else 0) = c := by
        split_ifs with hlt
        · rfl
        · omega
      rw [hite, hcross1, hout1_zero, add_zero, Nat.cast_ofNat] at hst
      have hring1 : b + 3 * (c + ((d : ℚ) - 1) * a) = b + 3 * c + 3 * ((d : ℚ) - 1) * a := by ring
      linarith
    have hcomb_ring :
        (9 * (d : ℚ) - 10) * b + (9 * (d : ℚ) - 12) * c - (3 * (d : ℚ) - 10) * a =
        4 * ((d : ℚ) * (a + b + c) - (b + 3 * c + 3 * ((d : ℚ) - 1) * a)) +
        ((5 * (d : ℚ) - 2) * a + (5 * (d : ℚ) - 6) * b + 5 * (d : ℚ) * c) := by ring
    have hcomb : (9 * (d : ℚ) - 10) * b + (9 * (d : ℚ) - 12) * c < (3 * (d : ℚ) - 10) * a := by linarith
    have hdQ : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have h9d_pos : (0 : ℚ) < 9 * (d : ℚ) - 10 := by linarith
    have hc_term : (0 : ℚ) ≤ (9 * (d : ℚ) - 12) * c := mul_nonneg (by linarith) hc.le
    have hmul_b : (9 * (d : ℚ) - 10) * (((d : ℚ) - 1) * a) < (9 * (d : ℚ) - 10) * (3 * b) :=
      mul_lt_mul_of_pos_left hrat0 h9d_pos
    have hlt_a : ((9 * (d : ℚ) - 10) * ((d : ℚ) - 1)) * a < (3 * (3 * (d : ℚ) - 10)) * a := by
      have h1 : (9 * (d : ℚ) - 10) * (((d : ℚ) - 1) * a) = ((9 * (d : ℚ) - 10) * ((d : ℚ) - 1)) * a := by ring
      have h2 : (9 * (d : ℚ) - 10) * (3 * b) = 3 * ((9 * (d : ℚ) - 10) * b) := by ring
      have h3 : 3 * ((3 * (d : ℚ) - 10) * a) = (3 * (3 * (d : ℚ) - 10)) * a := by ring
      linarith
    have hcoef_lt : (9 * (d : ℚ) - 10) * ((d : ℚ) - 1) < 3 * (3 * (d : ℚ) - 10) :=
      lt_of_mul_lt_mul_right hlt_a ha.le
    have hsq_nn : (0 : ℚ) ≤ ((d : ℚ) - 2) * ((d : ℚ) - 2) := mul_nonneg (by linarith) (by linarith)
    have hident : (9 * (d : ℚ) - 10) * ((d : ℚ) - 1) - 3 * (3 * (d : ℚ) - 10) =
        9 * (((d : ℚ) - 2) * ((d : ℚ) - 2)) + 8 * ((d : ℚ) - 2) + 20 := by ring
    linarith
  exact ⟨hdisjW_ab, hmass_bd, hUb_ne⟩

/-- **PRONG 9A (`θ = 1`) DISJOINT EXTERIOR, MASS BOUND, & UNCONDITIONAL `U_b ≠ ∅, V_b ≠ ∅`:**
On ANY `BalancedOffsetOrbit 3 d 3 1 1` with `E (f 0 2) (f 1 0) = true` (`θ = 1`),
1. `U_a ∪ U_b` is completely disjoint from `V_a ∪ V_b ∪ V_c` (pure `QFree 3`).
2. On any symmetric positive strict row witness `w`:
   `(5 * d - 2) * w (f 0 0) + (5 * d - 6) * w (f 0 1) + 5 * d * w (f 0 2) < 4 * mass W w`.
3. Under `¬SmallRow 3 E V`: BOTH **`(outN E W (f 0 1)).Nonempty`** (`U_b ≠ ∅`) AND
   **`(inN E W (f 0 1)).Nonempty`** (`V_b ≠ ∅`) hold unconditionally for ALL `d ≥ 3`! -/
theorem q3_offset_theta1_disjoint_W_and_mass_bound {d : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 d 3 1 1 E V W B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    (hshort : E (f 0 2) (f 1 0) = true) :
    (∀ u ∈ W, (E (f 0 0) u = true ∨ E (f 0 1) u = true) →
      E u (f 0 0) = false ∧ E u (f 0 1) = false ∧ E u (f 0 2) = false) ∧
    (∀ w : ℕ → ℚ, (∀ v ∈ V, 0 < w v) → (∀ t < d, ∀ i < 3, w (f t i) = w (f 0 i)) →
      (∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) →
      (5 * (d : ℚ) - 2) * w (f 0 0) + (5 * (d : ℚ) - 6) * w (f 0 1) + 5 * (d : ℚ) * w (f 0 2) <
        4 * mass W w) ∧
    (¬ WeightedSD.SmallRow 3 E V →
      (outN E W (f 0 1)).Nonempty ∧ (inN E W (f 0 1)).Nonempty) := by
  have hd := O.hP
  obtain ⟨hdisjW_ab, hmass_bd, hUb_ne⟩ := q3_offset_theta1_core O free small hshort
  refine ⟨hdisjW_ab, hmass_bd, fun hbad => ⟨hUb_ne hbad, ?_⟩⟩
  have hbad_rev : ¬ WeightedSD.SmallRow 3 (fun u v => E v u) V := fun hsr =>
    hbad (WeightedSD.smallRow_reverse_of_smaller small free.reverse hsr)
  have hshort_rev : (fun u v => E v u) (f 0 (3 - 1 - 2)) (f 1 (3 - 1 - 0)) = true :=
    (O.cross_sym 1 (by omega) 0 (by omega) (by omega) 2 (by omega) 0 (by omega)).trans hshort
  obtain ⟨u, hu⟩ := (q3_offset_theta1_core O.reverse free.reverse small hshort_rev).2.2 hbad_rev
  exact ⟨u, mem_inN.mpr (mem_outN.mp hu)⟩

/-- **`BRsub.Sat 3` DIRECTED CONNECTOR LAWS AT `θ = 1` (`BalancedOffsetOrbit 3 d 3 1 1`):**
Under `BRsub.Sat 3 E V` (proved unconditionally in Capstone by `capstone_all_iso_saturated`!):
- Every `w ∈ U_a \ U_b` has an out-arc to some `z ∈ V_b \ V_a`,
- Every `w ∈ U_a \ U_c` has an out-arc to some `z ∈ V_c \ V_a`,
- Every `w ∈ V_c \ V_b` has an in-arc from some `z ∈ U_b \ U_c`,
- Every `w ∈ V_c \ V_a` has an in-arc from some `z ∈ U_a \ U_c`! -/
theorem q3_offset_theta1_sat_connectors {d : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 d 3 1 1 E V W B f)
    (free : QFree E V 3) (sat : BRsub.Sat 3 E V)
    (hshort : E (f 0 2) (f 1 0) = true) {w : ℕ} (hw : w ∈ W) :
    (E (f 0 0) w = true → E (f 0 1) w = false →
      ∃ z ∈ W, E w z = true ∧ E z (f 0 1) = true ∧ E z (f 0 0) = false) ∧
    (E (f 0 0) w = true → E (f 0 2) w = false →
      ∃ z ∈ W, E w z = true ∧ E z (f 0 2) = true ∧ E z (f 0 0) = false) ∧
    (E w (f 0 2) = true → E w (f 0 1) = false →
      ∃ z ∈ W, E z w = true ∧ E (f 0 1) z = true ∧ E (f 0 2) z = false) ∧
    (E w (f 0 2) = true → E w (f 0 0) = false →
      ∃ z ∈ W, E z w = true ∧ E (f 0 0) z = true ∧ E (f 0 2) z = false) := by
  have hd := O.hP
  have hwV : w ∈ V := O.ext_sub_V hw
  have sat_len2 : ∀ {a b : ℕ}, a ∈ V → b ∈ V → a ≠ b →
      E a b = false → E b a = false → ∃ z ∈ V, E b z = true ∧ E z a = true := by
    intro a b ha hb hne hab hba
    have hball := sat b hb a ha (by rw [hab]; decide)
    obtain ⟨_, j, hj, walk⟩ := BRq2.mem_ball.mp hball
    cases walk with
    | refl => exact (hne rfl).elim
    | step hc hbc rest =>
      cases rest with
      | refl => exact Bool.noConfusion (hbc.symm.trans hba)
      | step _ hca rest2 =>
        cases rest2 with
        | refl => exact ⟨_, hc, hbc, hca⟩
        | step _ _ _ => omega
  have hba : E (f 1 1) (f 0 0) = true := O.bridge_in 1 (by omega) 0 (by omega) (by omega)
  have hcb : E (f 1 2) (f 0 1) = true := O.bridge_out 1 (by omega) 0 (by omega) (by omega)
  have hca : E (f 1 2) (f 0 0) = true :=
    (O.cross_sym 1 (by omega) 0 (by omega) (by omega) 2 (by omega) 0 (by omega)).trans hshort
  have hno_in_of_a : E (f 0 0) w = true → ∀ t < d, ∀ i < 3, E w (f t i) = false := by
    intro ha0w t ht i hi
    rw [O.inW t ht i hi w hw]
    cases h : E w (f 0 i)
    · rfl
    · exfalso
      interval_cases i
      · exact free (f 0 0) 2 (by omega) (by omega)
          (Walk.step hwV ha0w (Walk.step (O.f_mem_V (by omega) (by omega)) h (Walk.refl _)))
      · have h1 := (O.inW 1 (by omega) 1 (by omega) w hw).trans h
        exact free (f 0 0) 3 (by omega) le_rfl
          (Walk.step hwV ha0w (Walk.step (O.f_mem_V (by omega) (by omega)) h1
            (Walk.step (O.f_mem_V (by omega) (by omega)) hba (Walk.refl _))))
      · have h2 := (O.inW 1 (by omega) 2 (by omega) w hw).trans h
        exact free (f 0 0) 3 (by omega) le_rfl
          (Walk.step hwV ha0w (Walk.step (O.f_mem_V (by omega) (by omega)) h2
            (Walk.step (O.f_mem_V (by omega) (by omega)) hca (Walk.refl _))))
  have hno_out_of_c : E w (f 0 2) = true → ∀ t < d, ∀ i < 3, E (f t i) w = false := by
    intro hwc0 t ht i hi
    rw [O.outW t ht i hi w hw]
    cases h : E (f 0 i) w
    · rfl
    · exfalso
      interval_cases i
      · have h2 := (O.inW 1 (by omega) 2 (by omega) w hw).trans hwc0
        exact free (f 0 0) 3 (by omega) le_rfl
          (Walk.step hwV h (Walk.step (O.f_mem_V (by omega) (by omega)) h2
            (Walk.step (O.f_mem_V (by omega) (by omega)) hca (Walk.refl _))))
      · have h2 := (O.inW 1 (by omega) 2 (by omega) w hw).trans hwc0
        exact free (f 0 1) 3 (by omega) le_rfl
          (Walk.step hwV h (Walk.step (O.f_mem_V (by omega) (by omega)) h2
            (Walk.step (O.f_mem_V (by omega) (by omega)) hcb (Walk.refl _))))
      · exact free (f 0 2) 2 (by omega) (by omega)
          (Walk.step hwV h (Walk.step (O.f_mem_V (by omega) (by omega)) hwc0 (Walk.refl _)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ha0w hb0w
    have hwb : E w (f 0 1) = false := hno_in_of_a ha0w 0 (by omega) 1 (by omega)
    have hne : f 0 1 ≠ w := fun heq => O.f_not_W (by omega) (by omega) (heq ▸ hw)
    obtain ⟨z, hzV, hwz, hzb⟩ := sat_len2 (O.f_mem_V (by omega) (by omega)) hwV hne hb0w hwb
    rcases O.mem_V_cases hzV with ⟨t, ht, i, hi, rfl⟩ | hzW
    · exact Bool.noConfusion (hwz.symm.trans (hno_in_of_a ha0w t ht i hi))
    · refine ⟨z, hzW, hwz, hzb, ?_⟩
      cases hza : E z (f 0 0)
      · rfl
      · exact (free (f 0 0) 3 (by omega) le_rfl
          (Walk.step hwV ha0w (Walk.step hzV hwz (Walk.step (O.f_mem_V (by omega) (by omega)) hza (Walk.refl _))))).elim
  · intro ha0w hc0w
    have hwc : E w (f 0 2) = false := hno_in_of_a ha0w 0 (by omega) 2 (by omega)
    have hne : f 0 2 ≠ w := fun heq => O.f_not_W (by omega) (by omega) (heq ▸ hw)
    obtain ⟨z, hzV, hwz, hzc⟩ := sat_len2 (O.f_mem_V (by omega) (by omega)) hwV hne hc0w hwc
    rcases O.mem_V_cases hzV with ⟨t, ht, i, hi, rfl⟩ | hzW
    · exact Bool.noConfusion (hwz.symm.trans (hno_in_of_a ha0w t ht i hi))
    · refine ⟨z, hzW, hwz, hzc, ?_⟩
      cases hza : E z (f 0 0)
      · rfl
      · exact (free (f 0 0) 3 (by omega) le_rfl
          (Walk.step hwV ha0w (Walk.step hzV hwz (Walk.step (O.f_mem_V (by omega) (by omega)) hza (Walk.refl _))))).elim
  · intro hwc0 hwb0
    have hbw : E (f 0 1) w = false := hno_out_of_c hwc0 0 (by omega) 1 (by omega)
    have hne : w ≠ f 0 1 := fun heq => O.f_not_W (by omega) (by omega) (heq.symm ▸ hw)
    obtain ⟨z, hzV, hbz, hzw⟩ := sat_len2 hwV (O.f_mem_V (by omega) (by omega)) hne hwb0 hbw
    rcases O.mem_V_cases hzV with ⟨t, ht, i, hi, rfl⟩ | hzW
    · exact Bool.noConfusion (hzw.symm.trans (hno_out_of_c hwc0 t ht i hi))
    · refine ⟨z, hzW, hzw, hbz, ?_⟩
      cases hcz : E (f 0 2) z
      · rfl
      · exact (free (f 0 2) 3 (by omega) le_rfl
          (Walk.step hzV hcz (Walk.step hwV hzw (Walk.step (O.f_mem_V (by omega) (by omega)) hwc0 (Walk.refl _))))).elim
  · intro hwc0 hwa0
    have haw : E (f 0 0) w = false := hno_out_of_c hwc0 0 (by omega) 0 (by omega)
    have hne : w ≠ f 0 0 := fun heq => O.f_not_W (by omega) (by omega) (heq.symm ▸ hw)
    obtain ⟨z, hzV, haz, hzw⟩ := sat_len2 hwV (O.f_mem_V (by omega) (by omega)) hne hwa0 haw
    rcases O.mem_V_cases hzV with ⟨t, ht, i, hi, rfl⟩ | hzW
    · exact Bool.noConfusion (hzw.symm.trans (hno_out_of_c hwc0 t ht i hi))
    · refine ⟨z, hzW, hzw, haz, ?_⟩
      cases hcz : E (f 0 2) z
      · rfl
      · exact (free (f 0 2) 3 (by omega) le_rfl
          (Walk.step hzV hcz (Walk.step hwV hzw (Walk.step (O.f_mem_V (by omega) (by omega)) hwc0 (Walk.refl _))))).elim

end Q3OffsetTheta1Locking

end LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure

namespace LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation
open CapstoneTradeAndQ3SatClosure AllOddQPetalAndOffsetOrbitClosure CapstoneQ3AllIsoAndTradeClosure

section Q3K1SharpFrontier

variable {P : ℕ} {E : CH.Digraph} {V : Finset ℕ}
variable {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}

private theorem shiftBy22 {q' P' m' k' : ℕ} {E' : CH.Digraph} {V' : Finset ℕ}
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

private theorem twin_range22 {q' P' m' k' : ℕ} {E' : CH.Digraph} {V' : Finset ℕ}
    {C' B' I' : ℕ → Finset ℕ} {f' : ℕ → ℕ → ℕ} {r' : ℕ → ℕ}
    (O : IsoOrbit q' P' m' k' E' V' C' B' I' f' r')
    {z : ℕ} (hzV : z ∈ V') {a b : ℕ} (hab : a ≤ b)
    (hout : ∀ s, a ≤ s → s ≤ b → z ∉ B' s) :
    ∀ i < m', E' (f' a i) z = E' (f' b i) z ∧ E' z (f' a i) = E' z (f' b i) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]; intro _ _; exact ⟨rfl, rfl⟩
  | succ b ih =>
    intro i hi
    by_cases heq : a = b + 1
    · rw [heq]; exact ⟨rfl, rfl⟩
    · have hprev := ih (by omega) (fun s hs1 hs2 => hout s hs1 (by omega)) i hi
      have hstep := O.twin b z hzV (hout b (by omega) (by omega)) (hout (b + 1) (by omega) le_rfl) i hi
      exact ⟨hprev.1.trans hstep.1, hprev.2.trans hstep.2⟩

/-- **DIRECT LIFT FROM `IsoOrbit 3 P 3 1` TO `BalancedOffsetOrbit 3 d 3 1 1`:**
Every `q = 3, (3, 1)` `IsoOrbit` with minimal equal-block return `3 ≤ d, B d = B 0` is
unconditionally a `BalancedOffsetOrbit 3 d 3 1 1` with exterior `W = V \ (range d).biUnion B`! -/
theorem q3_k1_to_balancedOffsetOrbit (O : IsoOrbit 3 P 3 1 E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hBd : B d = B 0) :
    BalancedOffsetOrbit 3 d 3 1 1 E V (V \ (range d).biUnion B) B f := by
  have hdisj_d : ∀ s < d, ∀ t < d, s ≠ t → Disjoint (B s) (B t) := by
    intro s hs t ht hne
    by_cases hlt : s < t
    · simpa only [Nat.add_sub_cancel' hlt.le] using hmin s (t - s) (by omega) (by omega)
    · have h := hmin t (s - t) (by omega) (by omega)
      rw [Nat.add_sub_cancel' (by omega : t ≤ s)] at h
      exact h.symm
  have harcs := (O.q3_k1_d3_eq_block_arcs hd3 hmin hBd).2
  have hfd_eq : ∀ i < 3, f d i = f 0 i := fun i hi =>
    chain_unique (O.chain d) (hBd.symm ▸ O.chain 0) i (by rw [O.B_card d]; exact hi)
  have hMsub : (range d).biUnion B ⊆ V := by
    intro x hx
    obtain ⟨t, _, hxt⟩ := mem_biUnion.mp hx
    exact O.B_sub_V t hxt
  -- Prove E (f s 1) (f t 1) = false for all s ≠ t < d (3-cycle b_s → b_t → a_s → b_s)
  have hb11 : ∀ s < d, ∀ t < d, s ≠ t → E (f s 1) (f t 1) = false := by
    intro s hs t ht hne
    cases h : E (f s 1) (f t 1)
    · rfl
    · exfalso
      have hbt_as : E (f t 1) (f s 0) = true := (harcs t ht s hs hne.symm).2.1
      have has_bs : E (f s 0) (f s 1) = true :=
        ((O.chain s).edge 0 (by rw [O.B_card s]; omega) 1 (by rw [O.B_card s]; omega)).mpr rfl
      exact O.free (f s 1) 3 (by omega) le_rfl
        (Walk.step (O.f_mem_V t (by omega)) h
          (Walk.step (O.f_mem_V s (by omega)) hbt_as
            (Walk.step (O.f_mem_V s (by omega)) has_bs (Walk.refl _))))
  -- Prove cross-symmetry of E (f s 2) (f t 0) across ALL s ≠ t < d via twin_range22!
  have hca_lt : ∀ s < d, ∀ t < d, s < t → E (f s 2) (f t 0) = E (f 0 2) (f 1 0) := by
    intro s hs t ht hst
    have h0t : E (f 0 2) (f t 0) = E (f 0 2) (f 1 0) := by
      have hout : ∀ u, 1 ≤ u → u ≤ t → f 0 2 ∉ B u := fun u hu1 hu2 =>
        disjoint_left.mp (hdisj_d 0 (by omega) u (by omega) (by omega)) (O.f_mem 0 (by omega))
      exact ((twin_range22 O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ t) hout 0 (by omega)).2).symm
    have hst_eq : E (f s 2) (f t 0) = E (f 0 2) (f t 0) := by
      have hout : ∀ u, 0 ≤ u → u ≤ s → f t 0 ∉ B u := fun u _ hus =>
        disjoint_left.mp (hdisj_d u (by omega) t ht (by omega)).symm (O.f_mem t (by omega))
      exact ((twin_range22 O (O.f_mem_V t (by omega)) (Nat.zero_le s) hout 2 (by omega)).1).symm
    exact hst_eq.trans h0t
  have hca_10 : E (f 1 2) (f 0 0) = E (f 0 2) (f 1 0) := by
    have hout : ∀ u, 2 ≤ u → u ≤ d → f 1 2 ∉ B u := by
      intro u hu1 hu2
      by_cases hud : u = d
      · rw [hud, hBd]; exact disjoint_left.mp (hdisj_d 1 (by omega) 0 (by omega) (by omega)) (O.f_mem 1 (by omega))
      · exact disjoint_left.mp (hdisj_d 1 (by omega) u (by omega) (by omega)) (O.f_mem 1 (by omega))
    have h2d : E (f 1 2) (f 2 0) = E (f 1 2) (f d 0) :=
      (twin_range22 O (O.f_mem_V 1 (by omega)) (by omega : 2 ≤ d) hout 0 (by omega)).2
    rw [hfd_eq 0 (by omega)] at h2d
    exact h2d.symm.trans (hca_lt 1 (by omega) 2 (by omega) (by omega))
  have hca_gt : ∀ s < d, ∀ t < d, t < s → E (f s 2) (f t 0) = E (f 0 2) (f 1 0) := by
    intro s hs t ht hts
    have hout1 : ∀ u, t + 1 ≤ u → u ≤ s → f t 0 ∉ B u := fun u hu1 hu2 =>
      disjoint_left.mp (hdisj_d t ht u (by omega) (by omega)) (O.f_mem t (by omega))
    have h1 : E (f s 2) (f t 0) = E (f (t + 1) 2) (f t 0) :=
      ((twin_range22 O (O.f_mem_V t (by omega)) (by omega : t + 1 ≤ s) hout1 2 (by omega)).1).symm
    have hout2 : ∀ u, 0 ≤ u → u ≤ t → f (t + 1) 2 ∉ B u := fun u _ hut =>
      disjoint_left.mp (hdisj_d u (by omega) (t + 1) (by omega) (by omega)).symm (O.f_mem (t + 1) (by omega))
    have h2 : E (f (t + 1) 2) (f t 0) = E (f (t + 1) 2) (f 0 0) :=
      ((twin_range22 O (O.f_mem_V (t + 1) (by omega)) (Nat.zero_le t) hout2 0 (by omega)).2).symm
    have hout3 : ∀ u, 1 ≤ u → u ≤ t + 1 → f 0 0 ∉ B u := fun u hu1 hu2 =>
      disjoint_left.mp (hdisj_d 0 (by omega) u (by omega) (by omega)) (O.f_mem 0 (by omega))
    have h3 : E (f (t + 1) 2) (f 0 0) = E (f 1 2) (f 0 0) :=
      ((twin_range22 O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ t + 1) hout3 2 (by omega)).1).symm
    exact h1.trans (h2.trans (h3.trans hca_10))
  refine {
    hq := le_rfl
    hP := hd3
    hk := le_rfl
    hrk := rfl
    hsum := rfl
    disj := hdisj_d
    disjW := fun t ht => disjoint_left.mpr fun x hxt hxW =>
      (mem_sdiff.mp hxW).2 (mem_biUnion.mpr ⟨t, mem_range.mpr ht, hxt⟩)
    cover := union_sdiff_of_subset hMsub
    chain := fun t _ => O.chain t
    card := fun t _ => O.B_card t
    bridge_out := fun s hs t ht hne => (harcs s hs t ht hne).1
    bridge_in := fun s hs t ht hne => (harcs s hs t ht hne).2.1
    cross_sym := fun s hs t ht hne i hi j hj => by
      have hst := harcs s hs t ht hne
      have h01 := harcs 0 (by omega) 1 (by omega) (by omega)
      interval_cases i <;> interval_cases j
      · rw [hst.2.2.1, h01.2.2.1]
      · rw [hst.2.2.2.1, h01.2.2.2.1]
      · rw [hst.2.2.2.2.1, h01.2.2.2.2.1]
      · rw [hst.2.1, h01.2.1]
      · rw [hb11 s hs t ht hne, hb11 0 (by omega) 1 (by omega) (by omega)]
      · rw [hst.2.2.2.2.2.1, h01.2.2.2.2.2.1]
      · by_cases hlt : s < t
        · exact hca_lt s hs t ht hlt
        · exact hca_gt s hs t ht (by omega)
      · rw [hst.1, h01.1]
      · rw [hst.2.2.2.2.2.2, h01.2.2.2.2.2.2]
    outW := fun t ht i hi w hw => by
      have hwV := (mem_sdiff.mp hw).1
      have hwNotM := (mem_sdiff.mp hw).2
      have hout : ∀ u, 0 ≤ u → u ≤ t → w ∉ B u := fun u _ hut hmem =>
        hwNotM (mem_biUnion.mpr ⟨u, mem_range.mpr (by omega), hmem⟩)
      exact ((twin_range22 O hwV (Nat.zero_le t) hout i hi).1).symm
    inW := fun t ht i hi w hw => by
      have hwV := (mem_sdiff.mp hw).1
      have hwNotM := (mem_sdiff.mp hw).2
      have hout : ∀ u, 0 ≤ u → u ≤ t → w ∉ B u := fun u _ hut hmem =>
        hwNotM (mem_biUnion.mpr ⟨u, mem_range.mpr (by omega), hmem⟩)
      exact ((twin_range22 O hwV (Nat.zero_le t) hout i hi).2).symm }

/-- **HEADLINE THEOREM 2 (SHARP `q = 3, (3, 1)` FRONTIER — `θ = 0` KILLED, `3 ≤ d ≤ 20`, ALL 4 CLASSES NONEMPTY!):**
Upgrades Module #21's `IsoOrbit.q3_k1_frontier`: on EVERY `O : IsoOrbit 3 P 3 1 E V C B I f r`,
EITHER `WeightedSD.SmallRow 3 E V`, OR there exist `d` (`3 ≤ d ≤ 20`) and `t₀` such that:
- `∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ))`, `B (t₀ + d) = B t₀`, `∀ s < d, r (s + t₀) = 1`,
- **`θ = 1` is forced** (`∀ s < d, ∀ t < d, s ≠ t → E (f (s + t₀) 2) (f (t + t₀) 0) = true`), AND
- **ALL FOUR** exterior classes (`U_a, U_b, V_b, V_c`) are nonempty in `W = V \ ⋃_{s<d} B (s + t₀)`! -/
theorem q3_k1_sharp_frontier (O : IsoOrbit 3 P 3 1 E V C B I f r)
    (small : WeightedSD.SmallerSmallRow 3 V.card) :
    WeightedSD.SmallRow 3 E V ∨
      ∃ d, 3 ≤ d ∧ d ≤ 20 ∧ (∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ))) ∧
        ∃ t₀, B (t₀ + d) = B t₀ ∧ (∀ s < d, r (s + t₀) = 1) ∧
          (∀ s < d, ∀ t < d, s ≠ t → E (f (s + t₀) 2) (f (t + t₀) 0) = true) ∧
          let W := V \ (range d).biUnion (fun s => B (s + t₀))
          (∃ w₁ ∈ W, E (f t₀ 0) w₁ = true) ∧
          (∃ w₂ ∈ W, E (f t₀ 1) w₂ = true) ∧
          (∃ w₃ ∈ W, E w₃ (f t₀ 1) = true) ∧
          (∃ w₄ ∈ W, E w₄ (f t₀ 2) = true) := by
  by_cases hsr : WeightedSD.SmallRow 3 E V
  · exact Or.inl hsr
  · rcases O.q3_k1_frontier small with hsr' | ⟨d, hd3, hmin, t₀, hBd, hr_eq, ⟨w₁, hw₁W, hw₁⟩, ⟨w₄, hw₄W, hw₄⟩⟩
    · exact Or.inl hsr'
    · let O' := shiftBy22 O t₀
      have hmin' : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + t₀)) (B (s + Δ + t₀)) := by
        intro s Δ h1 h2
        simpa only [show s + Δ + t₀ = s + t₀ + Δ by omega] using hmin (s + t₀) Δ h1 h2
      have hBd' : B (d + t₀) = B (0 + t₀) := by simpa only [Nat.zero_add, Nat.add_comm d t₀] using hBd
      let BO := O'.q3_k1_to_balancedOffsetOrbit hd3 hmin' hBd'
      have hd20 : d ≤ 20 := BO.offset_q3_r1_period_le_20 O.free small hsr
      have hshort : E (f (0 + t₀) 2) (f (1 + t₀) 0) = true := by
        cases h : E (f (0 + t₀) 2) (f (1 + t₀) 0)
        · exact (hsr (q3_offset_no_shortcut_smallRow BO O.free small h)).elim
        · rfl
      have hshort_all : ∀ s < d, ∀ t < d, s ≠ t → E (f (s + t₀) 2) (f (t + t₀) 0) = true :=
        fun s hs t ht hne => (BO.cross_sym s hs t ht hne 2 (by omega) 0 (by omega)).trans hshort
      obtain ⟨⟨w₂, hw₂⟩, ⟨w₃, hw₃⟩⟩ :=
        (q3_offset_theta1_disjoint_W_and_mass_bound BO O.free small hshort).2.2 hsr
      have hw₂' : w₂ ∈ V \ (range d).biUnion (fun s => B (s + t₀)) ∧ E (f t₀ 1) w₂ = true := by
        have h := mem_outN.mp hw₂; rw [Nat.zero_add] at h; exact h
      have hw₃' : w₃ ∈ V \ (range d).biUnion (fun s => B (s + t₀)) ∧ E w₃ (f t₀ 1) = true := by
        have h := mem_inN.mp hw₃; rw [Nat.zero_add] at h; exact h
      exact Or.inr ⟨d, hd3, hd20, hmin, t₀, hBd, hr_eq, hshort_all,
        ⟨w₁, hw₁W, hw₁⟩, ⟨w₂, hw₂'.1, hw₂'.2⟩, ⟨w₃, hw₃'.1, hw₃'.2⟩, ⟨w₄, hw₄W, hw₄⟩⟩

/-- **DIRECT LIFT FROM `IsoOrbit 3 3 2 2` TO `BalancedOffsetOrbit 3 3 2 2 0`:**
Every `q = 3, P = 3, (m, k) = (2, 2)` `IsoOrbit` has pairwise-disjoint petals (`B 0, B 1, B 2`),
constant offset `r ≡ 0`, complete cross-petal bridges `f s 1 → f t 0` (`s ≠ t`), and lifts
directly to `BalancedOffsetOrbit 3 3 2 2 0` with exterior `W = V \ (range 3).biUnion B`! -/
theorem q3_m2_to_balancedOffsetOrbit (O : IsoOrbit 3 3 2 2 E V C B I f r) :
    BalancedOffsetOrbit 3 3 2 2 0 E V (V \ (range 3).biUnion B) B f := by
  have hdisj := O.pairwise_disjoint_P3
  have hr0 : ∀ t, r t = 0 := fun t => by have := O.r_bound t; omega
  have hbr : ∀ s < 3, ∀ t < 3, s ≠ t → E (f s 1) (f t 0) = true := by
    intro s hs t ht hne
    interval_cases s <;> interval_cases t
    · exact (hne rfl).elim
    · have h := O.bridge_out 0; rw [hr0 0] at h; exact h
    · have h := O.bridge_in 2; rw [hr0 2, show (2 + 1 : ℕ) = 0 + 3 by rfl, O.f_per 0] at h; exact h
    · have h := O.bridge_in 0; rw [hr0 0] at h; exact h
    · exact (hne rfl).elim
    · have h := O.bridge_out 1; rw [hr0 1] at h; exact h
    · have h := O.bridge_out 2; rw [hr0 2, show (2 + 1 : ℕ) = 0 + 3 by rfl, O.f_per 0] at h; exact h
    · have h := O.bridge_in 1; rw [hr0 1] at h; exact h
    · exact (hne rfl).elim
  have hcross_f : ∀ s < 3, ∀ t < 3, s ≠ t → ∀ i < 2, ∀ j < 2,
      (i = 0 ∨ j = 1) → E (f s i) (f t j) = false := by
    intro s hs t ht hne i hi j hj hcase
    cases h : E (f s i) (f t j)
    · rfl
    · exfalso
      have hbr_ts := hbr t ht s hs hne.symm
      interval_cases i <;> interval_cases j
      · have ht01 : E (f t 0) (f t 1) = true :=
          ((O.chain t).edge 0 (by rw [O.B_card t]; omega) 1 (by rw [O.B_card t]; omega)).mpr rfl
        exact O.free (f s 0) 3 (by omega) le_rfl
          (Walk.step (O.f_mem_V t (by omega)) h
            (Walk.step (O.f_mem_V t (by omega)) ht01
              (Walk.step (O.f_mem_V s (by omega)) hbr_ts (Walk.refl _))))
      · exact O.free (f s 0) 2 (by omega) (by omega)
          (Walk.step (O.f_mem_V t (by omega)) h
            (Walk.step (O.f_mem_V s (by omega)) hbr_ts (Walk.refl _)))
      · rcases hcase with h0 | h1 <;> omega
      · have hs01 : E (f s 0) (f s 1) = true :=
          ((O.chain s).edge 0 (by rw [O.B_card s]; omega) 1 (by rw [O.B_card s]; omega)).mpr rfl
        exact O.free (f s 1) 3 (by omega) le_rfl
          (Walk.step (O.f_mem_V t (by omega)) h
            (Walk.step (O.f_mem_V s (by omega)) hbr_ts
              (Walk.step (O.f_mem_V s (by omega)) hs01 (Walk.refl _))))
  have hMsub : (range 3).biUnion B ⊆ V := by
    intro x hx
    obtain ⟨t, _, hxt⟩ := mem_biUnion.mp hx
    exact O.B_sub_V t hxt
  refine {
    hq := le_rfl
    hP := le_rfl
    hk := by omega
    hrk := rfl
    hsum := rfl
    disj := hdisj
    disjW := fun t ht => disjoint_left.mpr fun x hxt hxW =>
      (mem_sdiff.mp hxW).2 (mem_biUnion.mpr ⟨t, mem_range.mpr ht, hxt⟩)
    cover := union_sdiff_of_subset hMsub
    chain := fun t _ => O.chain t
    card := fun t _ => O.B_card t
    bridge_out := hbr
    bridge_in := hbr
    cross_sym := fun s hs t ht hne i hi j hj => by
      interval_cases i <;> interval_cases j
      · rw [hcross_f s hs t ht hne 0 (by omega) 0 (by omega) (Or.inl rfl),
          hcross_f 0 (by omega) 1 (by omega) (by omega) 0 (by omega) 0 (by omega) (Or.inl rfl)]
      · rw [hcross_f s hs t ht hne 0 (by omega) 1 (by omega) (Or.inl rfl),
          hcross_f 0 (by omega) 1 (by omega) (by omega) 0 (by omega) 1 (by omega) (Or.inl rfl)]
      · rw [hbr s hs t ht hne, hbr 0 (by omega) 1 (by omega) (by omega)]
      · rw [hcross_f s hs t ht hne 1 (by omega) 1 (by omega) (Or.inr rfl),
          hcross_f 0 (by omega) 1 (by omega) (by omega) 1 (by omega) 1 (by omega) (Or.inr rfl)]
    outW := fun t ht i hi w hw => by
      have hwV := (mem_sdiff.mp hw).1
      have hwNotM := (mem_sdiff.mp hw).2
      have hout : ∀ u, 0 ≤ u → u ≤ t → w ∉ B u := fun u _ hut hmem =>
        hwNotM (mem_biUnion.mpr ⟨u, mem_range.mpr (by omega), hmem⟩)
      exact ((twin_range22 O hwV (Nat.zero_le t) hout i hi).1).symm
    inW := fun t ht i hi w hw => by
      have hwV := (mem_sdiff.mp hw).1
      have hwNotM := (mem_sdiff.mp hw).2
      have hout : ∀ u, 0 ≤ u → u ≤ t → w ∉ B u := fun u _ hut hmem =>
        hwNotM (mem_biUnion.mpr ⟨u, mem_range.mpr (by omega), hmem⟩)
      exact ((twin_range22 O hwV (Nat.zero_le t) hout i hi).2).symm }

end Q3K1SharpFrontier

end LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit

namespace LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open FlatChildExchange FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation
open CapstoneIsoOrbitBridge CapstoneAllIsoSatAndEvenQClosure CapstoneTradeAndQ3SatClosure
open AllOddQPetalAndOffsetOrbitClosure

/-! ### 3. `q = 3` `P`-Petal `BRsub.Sat 3` Role-Locking, Unconditional `4 ≤ |W|`,
        All-Odd-`q` Half-Block Period-3 Pinning & Capstone `q = 3` Master Dichotomy -/

section Q3PetalSatAndCapstoneDichotomy

/-- **LEGAL EXTERIOR ROLES ON `q = 3` `P`-PETAL FLOWERS (`9 / 16` ELIMINATED):**
Under `QFree 3`, every exterior vertex `w ∈ W` has disjoint entry and exit contacts:
`E (f 0 0) w = true ∨ E (f 0 1) w = true → E w (f 0 0) = false ∧ E w (f 0 1) = false`,
eliminating 9 of the 16 4-bit roles and leaving only `{N, U0\U1, U1\U0, U01, V0\V1, V1\V0, V01}`. -/
theorem q3_petal_legal_roles {P : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 P 2 2 0 E V W B f)
    (free : QFree E V 3) {w : ℕ} (hw : w ∈ W) :
    (E (f 0 0) w = true → E w (f 0 0) = false ∧ E w (f 0 1) = false) ∧
    (E (f 0 1) w = true → E w (f 0 0) = false ∧ E w (f 0 1) = false) := by
  have hP := O.hP
  have hwV : w ∈ V := O.ext_sub_V hw
  have hbr10 : E (f 1 1) (f 0 0) = true := O.bridge_out 1 (by omega) 0 (by omega) (by omega)
  have h01 : E (f 0 0) (f 0 1) = true :=
    ((O.chain 0 (by omega)).edge 0 (by rw [O.card 0 (by omega)]; omega) 1 (by rw [O.card 0 (by omega)]; omega)).mpr rfl
  constructor
  · intro hf0w
    refine ⟨?_, ?_⟩
    · cases h : E w (f 0 0)
      · rfl
      · exact (free (f 0 0) 2 (by omega) (by omega)
          (Walk.step hwV hf0w (Walk.step (O.f_mem_V (by omega) (by omega)) h (Walk.refl _)))).elim
    · cases h : E w (f 0 1)
      · rfl
      · have hw11 : E w (f 1 1) = true := (O.inW 1 (by omega) 1 (by omega) w hw).trans h
        exact (free (f 0 0) 3 (by omega) le_rfl
          (Walk.step hwV hf0w (Walk.step (O.f_mem_V (by omega) (by omega)) hw11
            (Walk.step (O.f_mem_V (by omega) (by omega)) hbr10 (Walk.refl _))))).elim
  · intro hf1w
    refine ⟨?_, ?_⟩
    · cases h : E w (f 0 0)
      · rfl
      · exact (free (f 0 0) 3 (by omega) le_rfl
          (Walk.step (O.f_mem_V (by omega) (by omega)) h01 (Walk.step hwV hf1w
            (Walk.step (O.f_mem_V (by omega) (by omega)) h (Walk.refl _))))).elim
    · cases h : E w (f 0 1)
      · rfl
      · exact (free (f 0 1) 2 (by omega) (by omega)
          (Walk.step hwV hf1w (Walk.step (O.f_mem_V (by omega) (by omega)) h (Walk.refl _)))).elim

/-- **PRONG 9B (`BRsub.Sat 3` STRICT BIPARTITE LOOPS & `U01–V01` NEUTRAL-BYPASS LAW):**
Combining Module #18's unconditional `BRsub.Sat 3` (`q3_petal_sat_role_forcing`) with `QFree 3` on
ANY `BalancedOffsetOrbit 3 P 2 2 0`:
1. Inter-role prohibitions: no `W`-arc goes from `U0` to `V0` or from `U1` to `V1`.
2. Strict bipartite `Sat 3` loops:
   `U0\U1 → V1\V0`, `V1\V0 ← U0\U1`, `U1\U0 → V0\V1`, and `V0\V1 ← U1\U0`.
3. `U01–V01` neutral-bypass law: for every `u ∈ U0 ∩ U1` and `v ∈ V0 ∩ V1`, EITHER `E v u = true`
   OR there exists a neutral vertex `z ∈ W` (`z ∉ U0 ∪ U1 ∪ V0 ∪ V1`) with `E u z = true ∧ E z v = true`! -/
theorem q3_petal_sat_strict_bipartite_loops {P : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 P 2 2 0 E V W B f)
    (free : QFree E V 3) (sat : BRsub.Sat 3 E V) :
    (∀ a ∈ W, ∀ b ∈ W, E a b = true →
      ¬ (E (f 0 0) a = true ∧ E b (f 0 0) = true) ∧
      ¬ (E (f 0 1) a = true ∧ E b (f 0 1) = true)) ∧
    (∀ w ∈ W, E (f 0 0) w = true → E (f 0 1) w = false →
      ∃ z ∈ W, E w z = true ∧ E z (f 0 1) = true ∧ E z (f 0 0) = false) ∧
    (∀ w ∈ W, E w (f 0 1) = true → E w (f 0 0) = false →
      ∃ z ∈ W, E z w = true ∧ E (f 0 0) z = true ∧ E (f 0 1) z = false) ∧
    (∀ w ∈ W, E (f 0 1) w = true → E (f 0 0) w = false →
      ∃ z ∈ W, E w z = true ∧ E z (f 0 0) = true ∧ E z (f 0 1) = false) ∧
    (∀ w ∈ W, E w (f 0 0) = true → E w (f 0 1) = false →
      ∃ z ∈ W, E z w = true ∧ E (f 0 1) z = true ∧ E (f 0 0) z = false) ∧
    (∀ u ∈ W, ∀ v ∈ W,
      E (f 0 0) u = true → E (f 0 1) u = true →
      E v (f 0 0) = true → E v (f 0 1) = true →
      E v u = true ∨
        ∃ z ∈ W, E u z = true ∧ E z v = true ∧
          E (f 0 0) z = false ∧ E (f 0 1) z = false ∧
          E z (f 0 0) = false ∧ E z (f 0 1) = false) := by
  have hP := O.hP
  have hprohib : ∀ a ∈ W, ∀ b ∈ W, E a b = true →
      ¬ (E (f 0 0) a = true ∧ E b (f 0 0) = true) ∧
      ¬ (E (f 0 1) a = true ∧ E b (f 0 1) = true) := by
    intro a ha b hb hab
    exact ⟨fun ⟨h0a, hb0⟩ => free (f 0 0) 3 (by omega) le_rfl
        (Walk.step (O.ext_sub_V ha) h0a (Walk.step (O.ext_sub_V hb) hab
          (Walk.step (O.f_mem_V (by omega) (by omega)) hb0 (Walk.refl _)))),
      fun ⟨h1a, hb1⟩ => free (f 0 1) 3 (by omega) le_rfl
        (Walk.step (O.ext_sub_V ha) h1a (Walk.step (O.ext_sub_V hb) hab
          (Walk.step (O.f_mem_V (by omega) (by omega)) hb1 (Walk.refl _))))⟩
  have hno_00 : ∀ s < P, ∀ t < P, E (f s 0) (f t 0) = false := by
    intro s hs t ht
    cases h : E (f s 0) (f t 0)
    · rfl
    · exfalso
      by_cases hst : s = t
      · rw [hst] at h
        have := ((O.chain t ht).edge 0 ((O.card t ht).symm ▸ (by omega))
          0 ((O.card t ht).symm ▸ (by omega))).mp h
        omega
      · have := O.offset_cross_arc_bound free hs ht hst (by omega) (by omega) h
        omega
  have hno_11 : ∀ s < P, ∀ t < P, E (f s 1) (f t 1) = false := by
    intro s hs t ht
    cases h : E (f s 1) (f t 1)
    · rfl
    · exfalso
      by_cases hst : s = t
      · rw [hst] at h
        have := ((O.chain t ht).edge 1 ((O.card t ht).symm ▸ (by omega))
          1 ((O.card t ht).symm ▸ (by omega))).mp h
        omega
      · have := O.offset_cross_arc_bound free hs ht hst (by omega) (by omega) h
        omega
  have hrole := fun w (hw : w ∈ W) =>
    q3_petal_sat_role_forcing (P := P) (E := E) (V := V) (W := W) (f := f)
      (by omega) sat O.ext_sub_V
      (fun t ht => ⟨O.f_mem_V ht (by omega), O.f_mem_V ht (by omega)⟩)
      (fun v hv => by
        rcases O.mem_V_cases hv with ⟨t, ht, i, hi, rfl⟩ | hvW
        · right; refine ⟨t, ht, ?_⟩; interval_cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact Or.inl hvW)
      (fun u hu t ht => ⟨fun heq => O.f_not_W ht (by omega) (heq ▸ hu),
        fun heq => O.f_not_W ht (by omega) (heq ▸ hu)⟩)
      hno_00 hno_11
      (fun u hu t ht => ⟨O.inW t ht 0 (by omega) u hu, O.outW t ht 0 (by omega) u hu,
        O.inW t ht 1 (by omega) u hu, O.outW t ht 1 (by omega) u hu⟩) hw
  refine ⟨hprohib, ?_, ?_, ?_, ?_, ?_⟩
  · -- U0\U1 → V1\V0
    intro w hw hf0w hf1w
    obtain ⟨hwf0, hwf1⟩ := (q3_petal_legal_roles O free hw).1 hf0w
    obtain ⟨z, hzW, hwz, hzf1⟩ := (hrole w hw).2.2.2 hwf1 hf1w hwf0
    refine ⟨z, hzW, hwz, hzf1, ?_⟩
    cases hzf0 : E z (f 0 0)
    · rfl
    · exact ((hprohib w hw z hzW hwz).1 ⟨hf0w, hzf0⟩).elim
  · -- V1\V0 ← U0\U1
    intro w hw hwf1 hwf0
    have hf0w : E (f 0 0) w = false := by
      cases h : E (f 0 0) w
      · rfl
      · exact Bool.noConfusion (hwf1.symm.trans ((q3_petal_legal_roles O free hw).1 h).2)
    have hf1w : E (f 0 1) w = false := by
      cases h : E (f 0 1) w
      · rfl
      · exact Bool.noConfusion (hwf1.symm.trans ((q3_petal_legal_roles O free hw).2 h).2)
    obtain ⟨z, hzW, hf0z, hzw⟩ := (hrole w hw).2.1 hwf0 hf0w hf1w
    refine ⟨z, hzW, hzw, hf0z, ?_⟩
    cases hf1z : E (f 0 1) z
    · rfl
    · exact ((hprohib z hzW w hw hzw).2 ⟨hf1z, hwf1⟩).elim
  · -- U1\U0 → V0\V1
    intro w hw hf1w hf0w
    obtain ⟨hwf0, hwf1⟩ := (q3_petal_legal_roles O free hw).2 hf1w
    obtain ⟨z, hzW, hwz, hzf0⟩ := (hrole w hw).1 hwf0 hf0w hwf1
    refine ⟨z, hzW, hwz, hzf0, ?_⟩
    cases hzf1 : E z (f 0 1)
    · rfl
    · exact ((hprohib w hw z hzW hwz).2 ⟨hf1w, hzf1⟩).elim
  · -- V0\V1 ← U1\U0
    intro w hw hwf0 hwf1
    have hf0w : E (f 0 0) w = false := by
      cases h : E (f 0 0) w
      · rfl
      · exact Bool.noConfusion (hwf0.symm.trans ((q3_petal_legal_roles O free hw).1 h).1)
    have hf1w : E (f 0 1) w = false := by
      cases h : E (f 0 1) w
      · rfl
      · exact Bool.noConfusion (hwf0.symm.trans ((q3_petal_legal_roles O free hw).2 h).1)
    obtain ⟨z, hzW, hf1z, hzw⟩ := (hrole w hw).2.2.1 hwf1 hf1w hf0w
    refine ⟨z, hzW, hzw, hf1z, ?_⟩
    cases hf0z : E (f 0 0) z
    · rfl
    · exact ((hprohib z hzW w hw hzw).1 ⟨hf0z, hwf0⟩).elim
  · -- U01–V01 neutral-bypass law
    intro u hu v hv hf0u hf1u hvf0 hvf1
    cases hvu : E v u
    · right
      have huv_f : E u v = false := by
        cases h : E u v
        · rfl
        · exact ((hprohib u hu v hv h).1 ⟨hf0u, hvf0⟩).elim
      have hne : u ≠ v := fun heq => by
        rw [heq] at hf0u
        exact Bool.noConfusion (hvf0.symm.trans ((q3_petal_legal_roles O free hv).1 hf0u).1)
      have hball := sat u (O.ext_sub_V hu) v (O.ext_sub_V hv) (by rw [hvu]; decide)
      obtain ⟨_, j, hj, walk⟩ := BRq2.mem_ball.mp hball
      have hexz : ∃ z ∈ V, E u z = true ∧ E z v = true := by
        cases walk with
        | refl => exact (hne rfl).elim
        | step hz huz rest =>
          cases rest with
          | refl => exact Bool.noConfusion (huz.symm.trans huv_f)
          | step _ hzv rest2 =>
            cases rest2 with
            | refl => exact ⟨_, hz, huz, hzv⟩
            | step _ _ _ => omega
      obtain ⟨z, hzV, huz, hzv⟩ := hexz
      have hzW : z ∈ W := by
        rcases O.mem_V_cases hzV with ⟨t, ht, i, hi, rfl⟩ | hzW
        · exfalso
          rw [O.inW t ht i hi u hu] at huz
          have ⟨hu0, hu1⟩ := (q3_petal_legal_roles O free hu).1 hf0u
          interval_cases i
          · exact Bool.noConfusion (huz.symm.trans hu0)
          · exact Bool.noConfusion (huz.symm.trans hu1)
        · exact hzW
      refine ⟨z, hzW, huz, hzv, ?_, ?_, ?_, ?_⟩
      · cases h : E (f 0 0) z
        · rfl
        · exact ((hprohib z hzW v hv hzv).1 ⟨h, hvf0⟩).elim
      · cases h : E (f 0 1) z
        · rfl
        · exact ((hprohib z hzW v hv hzv).2 ⟨h, hvf1⟩).elim
      · cases h : E z (f 0 0)
        · rfl
        · exact ((hprohib u hu z hzW huz).1 ⟨hf0u, h⟩).elim
      · cases h : E z (f 0 1)
        · rfl
        · exact ((hprohib u hu z hzW huz).2 ⟨hf1u, h⟩).elim
    · exact Or.inl rfl

private theorem q3_petal_mass_and_U1_nonempty {P : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 P 2 2 0 E V W B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card) :
    (∀ w : ℕ → ℚ, (∀ v ∈ V, 0 < w v) → (∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i)) →
      (∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) →
      (5 * (P : ℚ) - 2) * w (f 0 0) + (5 * (P : ℚ) - 6) * w (f 0 1) < 4 * mass W w) ∧
    (¬ WeightedSD.SmallRow 3 E V → (outN E W (f 0 1)).Nonempty) := by
  have hP := O.hP
  have hmass_bd : ∀ w : ℕ → ℚ, (∀ v ∈ V, 0 < w v) → (∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i)) →
      (∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) →
      (5 * (P : ℚ) - 2) * w (f 0 0) + (5 * (P : ℚ) - 6) * w (f 0 1) < 4 * mass W w := by
    intro w hw_pos hw_sym hw_strict
    let a := w (f 0 0); let b := w (f 0 1)
    have hmassV : mass V w = (P : ℚ) * (a + b) + mass W w := by
      rw [O.sym_mass hw_sym, sum_range_succ, sum_range_one]
    have hrow0 : mass V w < a + 3 * b + 3 * mass (outN E W (f 0 0)) w := by
      have hst := hw_strict (f 0 0) (O.f_mem_V (by omega) (by omega))
      rw [O.sym_row_lt_L free hw_sym (i := 0) (by decide), Nat.cast_ofNat] at hst
      exact hst
    have hexit : (P : ℚ) * (a + b) < 2 * mass (BalancedOffsetOrbit.exitSet 2 W f E) w := by
      have h := O.all_odd_q_exit_mass_floor free small hw_pos hw_sym hw_strict
      rw [sum_range_succ, sum_range_one] at h
      norm_num at h
      exact h
    have hU0_sub_ent : outN E W (f 0 0) ⊆ BalancedOffsetOrbit.entrySet 2 W f E := fun u hu =>
      mem_biUnion.mpr ⟨0, mem_range.mpr (by decide), hu⟩
    have hdisj_ue : Disjoint (outN E W (f 0 0)) (BalancedOffsetOrbit.exitSet 2 W f E) :=
      (O.all_odd_q_entry_exit_disjoint free).mono_left hU0_sub_ent
    have hexit_sub_W : BalancedOffsetOrbit.exitSet 2 W f E ⊆ W := by
      intro x hx
      obtain ⟨j, _, hxj⟩ := mem_biUnion.mp hx
      exact (mem_inN.mp hxj).1
    have hsum_le : mass (outN E W (f 0 0)) w + mass (BalancedOffsetOrbit.exitSet 2 W f E) w ≤ mass W w := by
      have hu : mass (outN E W (f 0 0) ∪ BalancedOffsetOrbit.exitSet 2 W f E) w =
          mass (outN E W (f 0 0)) w + mass (BalancedOffsetOrbit.exitSet 2 W f E) w := sum_union hdisj_ue
      rw [← hu]
      exact mass_mono (union_subset outN_subset hexit_sub_W) fun x hx => (hw_pos x (O.ext_sub_V hx)).le
    have hring : (5 * (P : ℚ) - 2) * a + (5 * (P : ℚ) - 6) * b =
        2 * ((P : ℚ) * (a + b) - (a + 3 * b)) + 3 * ((P : ℚ) * (a + b)) := by ring
    linarith
  refine ⟨hmass_bd, fun hbad => ?_⟩
  by_contra hemp
  have hU1_eq : outN E W (f 0 1) = ∅ := not_nonempty_iff_eq_empty.mp hemp
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  have hz_pos := strict_positive_of_proper_smallRow (small.induced free) z hz_nn hz_strict
  let w := BalancedOffsetOrbit.symWeight 2 P W f z
  have hw_pos : ∀ v ∈ V, 0 < w v := O.symWeight_pos hz_pos
  have hw_sym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i) := fun t ht i hi => O.symWeight_petal_eq z ht hi
  have hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v := O.symWeight_strict hz_strict
  let a := w (f 0 0); let b := w (f 0 1)
  have ha : 0 < a := hw_pos _ (O.f_mem_V (by omega) (by omega))
  have hb : 0 < b := hw_pos _ (O.f_mem_V (by omega) (by omega))
  have hmassV : mass V w = (P : ℚ) * (a + b) + mass W w := by
    rw [O.sym_mass hw_sym, sum_range_succ, sum_range_one]
  have h5W := hmass_bd w hw_pos hw_sym hw_strict
  have hrow1 : mass V w < b + 3 * ((P : ℚ) - 1) * a := by
    have hst := hw_strict (f 0 1) (O.f_mem_V (by omega) (by omega))
    rw [O.sym_row_general hw_sym (i := 1) (by omega)] at hst
    have hcross1 : (∑ j ∈ range 2, if E (f 0 1) (f 1 j) = true then w (f 0 j) else 0) = a := by
      rw [sum_range_succ, sum_range_one]
      have h10 : E (f 0 1) (f 1 0) = true := O.bridge_out 0 (by omega) 1 (by omega) (by omega)
      have h11 : E (f 0 1) (f 1 1) = false := by
        cases h : E (f 0 1) (f 1 1)
        · rfl
        · have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) (by omega) (by omega) h; omega
      rw [h10, h11]
      simp only [bool_ite_t, bool_ite_f]
      change a + 0 = a
      ring
    have hout1_zero : mass (outN E W (f 0 1)) w = 0 := by rw [hU1_eq, mass, sum_empty]
    have hite : (if (1 : ℕ) + 1 < 2 then w (f 0 (1 + 1)) else 0) = 0 := by
      split_ifs with hlt
      · omega
      · rfl
    rw [hite, hcross1, hout1_zero, zero_add, add_zero, Nat.cast_ofNat] at hst
    have hring1 : b + 3 * (((P : ℚ) - 1) * a) = b + 3 * ((P : ℚ) - 1) * a := by ring
    linarith
  have hcomb_ring : (9 * (P : ℚ) - 10) * b - (3 * (P : ℚ) - 10) * a =
      4 * ((P : ℚ) * (a + b) - (b + 3 * ((P : ℚ) - 1) * a)) +
      ((5 * (P : ℚ) - 2) * a + (5 * (P : ℚ) - 6) * b) := by ring
  have hcomb : (9 * (P : ℚ) - 10) * b < (3 * (P : ℚ) - 10) * a := by linarith
  have ha_lt_3b : a < 3 * b := (q3_petal_two_block_ratio_bounds O free small hw_pos hw_sym hw_strict).2
  by_cases hP3 : P = 3
  · rw [hP3] at hcomb; norm_num at hcomb; linarith
  · have hP4 : (4 : ℚ) ≤ (P : ℚ) := by exact_mod_cast (by omega : 4 ≤ P)
    have hmul := mul_lt_mul_of_pos_left ha_lt_3b (by linarith : (0 : ℚ) < 3 * (P : ℚ) - 10)
    have hring2 : (3 * (P : ℚ) - 10) * (3 * b) = (9 * (P : ℚ) - 30) * b := by ring
    have h20 : (9 * (P : ℚ) - 10) * b - (9 * (P : ℚ) - 30) * b = 20 * b := by ring
    linarith

/-- **HEADLINE THEOREM 3 (100% UNCONDITIONAL ALL-`P ≥ 3` `q = 3` `P`-PETAL ROLE NONEMPTINESS & `4 ≤ |W|` — ZERO `Sat`!):**
On EVERY `BalancedOffsetOrbit 3 P 2 2 0` (`q = 3`, ALL `P ≥ 3`, ZERO `Sat`!),
1. `(5 * P - 2) * w (f 0 0) + (5 * P - 6) * w (f 0 1) < 4 * mass W w` on every symmetric witness.
2. Under `¬ SmallRow 3 E V`: ALL FOUR roles `U0\U1`, `U1`, `V0`, `V1\V0` are nonempty, and
   therefore **`4 ≤ W.card`** unconditionally (tight, matching Probe 1's `w = 2, 3` INFEASIBLE / `w = 4` threshold)! -/
theorem q3_petal_nonempty_roles_and_min_exterior_card {P : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 P 2 2 0 E V W B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card) :
    (∀ w : ℕ → ℚ, (∀ v ∈ V, 0 < w v) → (∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i)) →
      (∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) →
      (5 * (P : ℚ) - 2) * w (f 0 0) + (5 * (P : ℚ) - 6) * w (f 0 1) < 4 * mass W w) ∧
    (¬ WeightedSD.SmallRow 3 E V →
      (∃ u0 ∈ W, E (f 0 0) u0 = true ∧ E (f 0 1) u0 = false) ∧
      (∃ u1 ∈ W, E (f 0 1) u1 = true) ∧
      (∃ v0 ∈ W, E v0 (f 0 0) = true) ∧
      (∃ v1 ∈ W, E v1 (f 0 1) = true ∧ E v1 (f 0 0) = false) ∧
      4 ≤ W.card) := by
  obtain ⟨hmass_bd, hU1_ne⟩ := q3_petal_mass_and_U1_nonempty O free small
  refine ⟨hmass_bd, fun hbad => ?_⟩
  have hbad_rev : ¬ WeightedSD.SmallRow 3 (fun u v => E v u) V := fun hsr =>
    hbad (WeightedSD.smallRow_reverse_of_smaller small free.reverse hsr)
  have hu0_ex : ∃ u0 ∈ W, E (f 0 0) u0 = true ∧ E (f 0 1) u0 = false := by
    by_contra hnone
    apply hbad
    refine O.offset_no_uniform_entry free small fun i hi u hu => ?_
    have hi0 : i = 0 := by omega
    rw [hi0] at hu
    have ⟨huW, hf0u⟩ := mem_outN.mp hu
    have hf1u : E (f 0 1) u = true := by
      cases h : E (f 0 1) u
      · exact (hnone ⟨u, huW, hf0u, h⟩).elim
      · rfl
    refine mem_filter.mpr ⟨huW, fun j hj => ?_⟩
    have hj2 : j < 2 := mem_range.mp hj
    interval_cases j
    · exact hf0u
    · exact hf1u
  have hv1_ex : ∃ v1 ∈ W, E v1 (f 0 1) = true ∧ E v1 (f 0 0) = false := by
    by_contra hnone
    apply hbad
    refine O.offset_no_uniform_exit free small fun i hi u hu => ?_
    have hi0 : i = 0 := by omega
    rw [hi0] at hu
    have ⟨huW, huf1⟩ := mem_inN.mp hu
    have huf0 : E u (f 0 0) = true := by
      cases h : E u (f 0 0)
      · exact (hnone ⟨u, huW, huf1, h⟩).elim
      · rfl
    refine mem_filter.mpr ⟨huW, fun j hj => ?_⟩
    have hj2 : j < 2 := mem_range.mp hj
    interval_cases j
    · exact huf0
    · exact huf1
  obtain ⟨u0, hu0W, hf0u0, hf1u0⟩ := hu0_ex
  obtain ⟨v1, hv1W, hv1f1, hv1f0⟩ := hv1_ex
  obtain ⟨u1, hu1_mem⟩ := hU1_ne hbad
  have ⟨hu1W, hf1u1⟩ := mem_outN.mp hu1_mem
  obtain ⟨v0, hv0_mem⟩ := (q3_petal_mass_and_U1_nonempty O.reverse free.reverse small).2 hbad_rev
  have ⟨hv0W, hv0f0⟩ : v0 ∈ W ∧ E v0 (f 0 0) = true := mem_outN.mp hv0_mem
  have hne_u0_u1 : u0 ≠ u1 := fun h => by rw [h] at hf1u0; exact Bool.noConfusion (hf1u1.symm.trans hf1u0)
  have hne_u0_v0 : u0 ≠ v0 := fun h => by
    rw [h] at hf0u0
    exact Bool.noConfusion (hv0f0.symm.trans ((q3_petal_legal_roles O free hv0W).1 hf0u0).1)
  have hne_u0_v1 : u0 ≠ v1 := fun h => by
    rw [h] at hf0u0
    exact Bool.noConfusion (hv1f1.symm.trans ((q3_petal_legal_roles O free hv1W).1 hf0u0).2)
  have hne_u1_v0 : u1 ≠ v0 := fun h => by
    rw [h] at hf1u1
    exact Bool.noConfusion (hv0f0.symm.trans ((q3_petal_legal_roles O free hv0W).2 hf1u1).1)
  have hne_u1_v1 : u1 ≠ v1 := fun h => by
    rw [h] at hf1u1
    exact Bool.noConfusion (hv1f1.symm.trans ((q3_petal_legal_roles O free hv1W).2 hf1u1).2)
  have hne_v0_v1 : v0 ≠ v1 := fun h => by rw [h] at hv0f0; exact Bool.noConfusion (hv0f0.symm.trans hv1f0)
  have hsub4 : ({u0, u1, v0, v1} : Finset ℕ) ⊆ W := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({u0, u1, v0, v1} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem (fun h => by
          simp only [mem_insert, mem_singleton] at h
          rcases h with h | h | h
          · exact hne_u0_u1 h
          · exact hne_u0_v0 h
          · exact hne_u0_v1 h),
      card_insert_of_notMem (fun h => by
          simp only [mem_insert, mem_singleton] at h
          rcases h with h | h
          · exact hne_u1_v0 h
          · exact hne_u1_v1 h),
      card_insert_of_notMem (by simp only [mem_singleton]; exact hne_v0_v1),
      card_singleton]
  have hW4 : 4 ≤ W.card := by
    have := card_le_card hsub4
    omega
  exact ⟨⟨u0, hu0W, hf0u0, hf1u0⟩, ⟨u1, hu1W, hf1u1⟩, ⟨v0, hv0W, hv0f0⟩, ⟨v1, hv1W, hv1f1, hv1f0⟩, hW4⟩

/-- **HEADLINE THEOREM 4 (ALL-ODD-`q` HALF-BLOCK PERIOD-3 PINNING IN CAPSTONE):**
For EVERY odd `q ≥ 3` (`2 * m = q + 1`), ANY all-`Iso` periodic orbit of `go` with `hCycle`,
`hConst`, `hStep`, and `hMark` along the orbit MUST have **`Function.minimalPeriod go a.val = 3`**! -/
theorem capstone_half_block_period_three {F : MarkedCyclePeeling.Family} {q m : ℕ}
    {E : CH.Digraph} {V : Finset ℕ}
    (free : QFree E V q)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (a : Function.periodicPts go)
    (hHalf : 2 * m = q + 1)
    (hCycle : ∀ t, Cycle E V q (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hStep : ∀ t,
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧
      (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧
      (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E V (B \ C) (A \ B)))
    (hMark : ∀ t, Marked E (PairedFamilyLoop.previous (go^[t] a.val))
      (PairedFamilyLoop.current (go^[t] a.val)) (PairedFamilyLoop.current (go^[t + 1] a.val))) :
    Function.minimalPeriod go a.val = 3 := by
  let s : ℕ → PairedFamilyLoop.State F := fun t => go^[t] a.val
  have hs_succ : ∀ t, s (t + 1) = go (s t) := fun t => Function.iterate_succ_apply' go t a.val
  have hprev : ∀ t, PairedFamilyLoop.previous (s (t + 1)) = PairedFamilyLoop.current (s t) := fun t => by
    rw [hs_succ t, join]
  have hCyc_curr : ∀ t, Cycle E V q (PairedFamilyLoop.current (s t)) := fun t => by
    rw [← hprev t]; exact hCycle (t + 1)
  have hPkt : ∀ t, Packet E V (PairedFamilyLoop.previous (s t))
      (PairedFamilyLoop.current (s t)) (PairedFamilyLoop.current (s (t + 1))) := by
    intro t
    obtain ⟨hdisj, hlive, hchA, hchI, hcopy⟩ := hStep t
    let A := PairedFamilyLoop.previous (s t)
    let B := PairedFamilyLoop.current (s t)
    let C := PairedFamilyLoop.current (s (t + 1))
    have hsub : A ∩ B ⊆ B \ C := fun x hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hxC =>
        disjoint_left.mp hdisj hx (mem_inter.mpr ⟨(mem_inter.mp hx).2, hxC⟩)⟩
    have hcntA := card_sdiff_add_card_inter A B
    have hcardA : A.card = q + 1 := (hCycle t).size
    have hcardAB : (A \ B).card = m := hConst t
    have hcardBC : (B \ C).card = m := by
      have h := hConst (t + 1)
      dsimp only [RawRepairAlternative.gone] at h
      rwa [hprev t] at h
    have hov : A ∩ B = B \ C := eq_of_subset_of_card_le hsub (by omega)
    exact {
      overlap := hov
      live := hov ▸ hlive
      copy := hcopy
      leftPath := hov ▸ hchI
      rightPath := hchA }
  have hp : PairedFamilyLoop.current (s 2) = PairedFamilyLoop.previous (s 0) :=
    FlatExchangeTriangle.scheduled_return free (hCycle 0) (hCyc_curr 0) (hCyc_curr 1) (hCyc_curr 2)
      (hprev 0) (hMark 0) (hMark 1) (hPkt 0) (hPkt 1)
  have ht : PairedFamilyLoop.current (s 3) = PairedFamilyLoop.previous (s 1) :=
    FlatExchangeTriangle.scheduled_return free (hCycle 1) (hCyc_curr 1) (hCyc_curr 2) (hCyc_curr 3)
      (hprev 1) (hMark 1) (hMark 2) (hPkt 1) (hPkt 2)
  have ret : Function.IsPeriodicPt go 3 a.val := by
    change s 3 = s 0
    apply Subtype.ext
    exact Prod.ext ((hprev 2).trans hp) (ht.trans (hprev 0))
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ret.minimalPeriod_dvd with h1 | h3
  · have hfix : go a.val = a.val := by
      have h := Function.isPeriodicPt_minimalPeriod go a.val
      rw [h1] at h
      simpa only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one] using h
    have hdiff : PairedFamilyLoop.previous a.val ≠ PairedFamilyLoop.current a.val :=
      (mem_filter.mp a.val.property).2
    exact (hdiff ((congrArg PairedFamilyLoop.previous hfix).symm.trans (join a.val))).elim
  · exact h3

private theorem firstPacketBarrier_free {q n : ℕ} (X : ShortestCycleWeights.Model q n)
    (F : MarkedCyclePeeling.Family) : QFree (FirstPacketBarrier.graph X.D F) X.V q := by
  intro v l hl1 hlq walk
  have lift : ∀ {a b k}, Walk (FirstPacketBarrier.graph X.D F) X.V a b k → Walk X.D X.V a b k := by
    intro a b k p
    induction p with
    | refl => exact .refl _
    | step hv e _ ih =>
      obtain ⟨_, hC⟩ := FirstPacketBarrier.active.mp e
      exact .step hv (MarkedCyclePeeling.mem_col.mp hC).2.2.2 ih
  exact X.free v l hl1 hlq (lift walk)

/-- **HEADLINE THEOREM 5 (CAPSTONE `q = 3` ALL-`Iso` MASTER DICHOTOMY):**
On EVERY all-`Iso` periodic orbit of `go` in Capstone at `q = 3`:
1. **`BRsub.Sat 3 E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v`** holds 100% unconditionally!
2. EITHER **`WeightedSD.SmallRow 3 E X.V`**,
3. OR **`m = 3`** (`(3, 1)` sharp frontier: `3 ≤ d ≤ 20`, `B (t₀ + d) = B t₀`, `r ≡ 1`, `θ = 1`,
   ALL FOUR classes `U_a, U_b, V_b, V_c` nonempty in `W = X.V \ ⋃_{s < d} B (s + t₀)`),
4. OR **`m = 2`** (`(2, 2)` 3-petal lock: **`Function.minimalPeriod go a.val = 3`**, pairwise-disjoint
   `BalancedOffsetOrbit 3 3 2 2 0`, **`4 ≤ W.card`**, ALL FOUR roles `U0\U1, U1, V0, V1\V0` nonempty)! -/
theorem capstone_q3_all_iso_master_dichotomy {n m : ℕ} (X : ShortestCycleWeights.Model 3 n)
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
          (∃ w₁ ∈ W, E (f t₀ 0) w₁ = true) ∧
          (∃ w₂ ∈ W, E (f t₀ 1) w₂ = true) ∧
          (∃ w₃ ∈ W, E w₃ (f t₀ 1) = true) ∧
          (∃ w₄ ∈ W, E w₄ (f t₀ 2) = true)) ∨
      (m = 2 ∧ Function.minimalPeriod go a.val = 3 ∧
        ∃ f, BalancedOffsetOrbit 3 3 2 2 0 E X.V (X.V \ (range 3).biUnion B) B f ∧
          let W := X.V \ (range 3).biUnion B
          (∃ u0 ∈ W, E (f 0 0) u0 = true ∧ E (f 0 1) u0 = false) ∧
          (∃ u1 ∈ W, E (f 0 1) u1 = true) ∧
          (∃ v0 ∈ W, E v0 (f 0 0) = true) ∧
          (∃ v1 ∈ W, E v1 (f 0 1) = true ∧ E v1 (f 0 0) = false) ∧
          4 ≤ W.card)) := by
  intro E B
  have hfree : QFree E X.V 3 := firstPacketBarrier_free X F
  have hm23 : m = 2 ∨ m = 3 := by
    have hcnt := card_sdiff_add_card_inter (PairedFamilyLoop.previous a.val) (PairedFamilyLoop.current a.val)
    have hcardA : (PairedFamilyLoop.previous a.val).card = 4 := (hCycle 0).size
    have hcardG : (PairedFamilyLoop.previous a.val \ PairedFamilyLoop.current a.val).card = m := hConst 0
    have hIpos : 0 < (PairedFamilyLoop.previous a.val ∩ PairedFamilyLoop.current a.val).card :=
      card_pos.mpr (hStep 0).2.1
    omega
  rcases hm23 with rfl | rfl
  · obtain ⟨f, r, O⟩ := isoOrbit_of_capstone (F := F) (q := 3) (m := 2) (by omega) hfree
      go join a hCycle hConst hLarge hStep
    have hsat := capstone_all_iso_saturated X go join sat a O
    refine ⟨hsat, ?_⟩
    by_cases hsr : WeightedSD.SmallRow 3 E X.V
    · exact Or.inl hsr
    · right; right
      have hP3 : Function.minimalPeriod go a.val = 3 :=
        capstone_half_block_period_three hfree go join a rfl hCycle hConst hStep hMark
      have O3 : IsoOrbit 3 3 2 2 E X.V
          (fun t => PairedFamilyLoop.previous (go^[t] a.val)) B
          (fun t => PairedFamilyLoop.previous (go^[t] a.val) ∩
            PairedFamilyLoop.previous (go^[t + 1] a.val)) f r :=
        Eq.mp (congrArg (fun P' => IsoOrbit 3 P' 2 2 E X.V
          (fun t => PairedFamilyLoop.previous (go^[t] a.val)) B
          (fun t => PairedFamilyLoop.previous (go^[t] a.val) ∩
            PairedFamilyLoop.previous (go^[t + 1] a.val)) f r) hP3) O
      let BO := O3.q3_m2_to_balancedOffsetOrbit
      obtain ⟨hu0, hu1, hv0, hv1, hW4⟩ := (q3_petal_nonempty_roles_and_min_exterior_card BO hfree small).2 hsr
      exact ⟨rfl, hP3, f, BO, hu0, hu1, hv0, hv1, hW4⟩
  · obtain ⟨f, r, O⟩ := isoOrbit_of_capstone (F := F) (q := 3) (m := 3) (by omega) hfree
      go join a hCycle hConst hLarge hStep
    have hsat := capstone_all_iso_saturated X go join sat a O
    refine ⟨hsat, ?_⟩
    rcases O.q3_k1_sharp_frontier small with hsr | hfr
    · exact Or.inl hsr
    · exact Or.inr (Or.inl ⟨rfl, f, r, hfr⟩)

end Q3PetalSatAndCapstoneDichotomy

/-! ### 4. Prong 9C — `m = 1` `Trade` Saturation + Period `≥ 3` + Contact & `Sat` Return Rigidity -/

section SingletonTradeSatRigidity

/-- **`m = 1` (`singleton_trade`) NONEMPTY CONTACTS + `BRsub.Sat q` TWO-WAY RETURN RIGIDITY:**
Combining `singleton_trade_exact_margins` (Module #21) with `BRsub.Sat q E V` (proved unconditionally
on every `m = 1` `Trade` orbit by `capstone_singleton_trade_saturated`!) forces:
1. Both `a` and `b` have strictly nonempty in- AND out-neighborhoods in `S = V \ {a}` and `T = V \ {b}`.
2. Every non-adjacent vertex `u ∈ S` has directed return walks of length `2 ≤ L ≤ q - 1` BOTH
   `u →* a` AND `a →* u` in `V` (and identically for `b` and every `v ∈ T`).
3. Both `b` and `a` have explicit private non-twin contacts in `V \ {a, b}`. -/
theorem singleton_trade_nonempty_contacts_and_sat_return {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {a b : ℕ} {pS zS pT zT x t : ℕ → ℝ} {c : ℝ}
    (hq : 2 ≤ q) (free : QFree E V q) (sat : BRsub.Sat q E V)
    (haV : a ∈ V) (hbV : b ∈ V) (hab : a ≠ b)
    (high : 1 < c)
    (xp : ∀ i ∈ V, 0 < x i) (tp : ∀ i ∈ V, 0 < t i)
    (xm : realMass V x = 1) (tm : realMass V t = 1)
    (rows : ∀ i ∈ V, realRow q E V x i = c) (cols : ∀ i ∈ V, realCol q E V t i = c)
    (hpmS : realMass (V \ {a}) pS = 1) (hzmS : realMass (V \ {a}) zS = 1)
    (hpmT : realMass (V \ {b}) pT = 1) (hzmT : realMass (V \ {b}) zT = 1)
    (hpS : ∀ i ∈ V \ {a}, 0 < pS i ∧ realCol q E (V \ {a}) pS i = 1)
    (hzS : ∀ i ∈ V \ {a}, 0 < zS i ∧ realRow q E (V \ {a}) zS i = 1)
    (hpT : ∀ i ∈ V \ {b}, 0 < pT i ∧ realCol q E (V \ {b}) pT i = 1)
    (hzT : ∀ i ∈ V \ {b}, 0 < zT i ∧ realRow q E (V \ {b}) zT i = 1) :
    let S := V \ {a}
    let T := V \ {b}
    (inN E S a).Nonempty ∧ (outN E S a).Nonempty ∧
    (inN E T b).Nonempty ∧ (outN E T b).Nonempty ∧
    (∀ u ∈ S, E a u = true ∨ E u a = true ∨
      ((∃ L₁, 2 ≤ L₁ ∧ L₁ ≤ q - 1 ∧ Walk E V u a L₁) ∧
       (∃ L₂, 2 ≤ L₂ ∧ L₂ ≤ q - 1 ∧ Walk E V a u L₂))) ∧
    (∀ v ∈ T, E b v = true ∨ E v b = true ∨
      ((∃ L₁, 2 ≤ L₁ ∧ L₁ ≤ q - 1 ∧ Walk E V v b L₁) ∧
       (∃ L₂, 2 ≤ L₂ ∧ L₂ ≤ q - 1 ∧ Walk E V b v L₂))) ∧
    (∃ u ∈ V \ {a, b}, (E b u = true ∧ E a u = false) ∨ (E u b = true ∧ E u a = false)) ∧
    (∃ v ∈ V \ {a, b}, (E a v = true ∧ E b v = false) ∨ (E v a = true ∧ E v b = false)) := by
  intro S T
  obtain ⟨hinS, houtS, hinT, houtT, _, hloss, hgain⟩ :=
    singleton_trade_exact_margins hq free haV hbV hab high xp tp xm tm rows cols
      hpmS hzmS hpmT hzmT hpS hzS hpT hzT
  have hne_in : ∀ (U : Finset ℕ) (p : ℕ → ℝ) (v : ℕ), 1 < (q : ℝ) * realInW E U p v → (inN E U v).Nonempty := by
    intro U p v hgt
    by_contra hemp
    have hzero : realInW E U p v = 0 := by
      unfold realInW
      refine sum_eq_zero fun u hu => ?_
      have hf : E u v = false := by
        cases h : E u v
        · rfl
        · exact (hemp ⟨u, mem_inN.mpr ⟨hu, h⟩⟩).elim
      rw [hf, bool_ite_f]
    rw [hzero, mul_zero] at hgt
    linarith
  have hne_out : ∀ (U : Finset ℕ) (z : ℕ → ℝ) (v : ℕ), 1 < (q : ℝ) * realOutW E U z v → (outN E U v).Nonempty := by
    intro U z v hgt
    by_contra hemp
    have hzero : realOutW E U z v = 0 := by
      change realInW (fun x y => E y x) U z v = 0
      unfold realInW
      refine sum_eq_zero fun u hu => ?_
      have hf : E v u = false := by
        cases h : E v u
        · rfl
        · exact (hemp ⟨u, mem_outN.mpr ⟨hu, h⟩⟩).elim
      dsimp only
      split_ifs with h
      · exact Bool.noConfusion (h.symm.trans hf)
      · rfl
    rw [hzero, mul_zero] at hgt
    linarith
  have hsat_pair : ∀ {x₀ u : ℕ}, x₀ ∈ V → u ∈ V → x₀ ≠ u →
      E x₀ u = true ∨ E u x₀ = true ∨
      ((∃ L₁, 2 ≤ L₁ ∧ L₁ ≤ q - 1 ∧ Walk E V u x₀ L₁) ∧
       (∃ L₂, 2 ≤ L₂ ∧ L₂ ≤ q - 1 ∧ Walk E V x₀ u L₂)) := by
    intro x₀ u hx₀ hu hne
    cases h1 : E x₀ u
    · cases h2 : E u x₀
      · right; right
        have hb1 := sat u hu x₀ hx₀ (by rw [h1]; decide)
        obtain ⟨_, L₁, hL1_le, w₁⟩ := BRq2.mem_ball.mp hb1
        have hL1_ge : 2 ≤ L₁ := by
          cases w₁ with
          | refl => exact (hne rfl).elim
          | step _ hux rest =>
            cases rest with
            | refl => exact Bool.noConfusion (hux.symm.trans h2)
            | step _ _ _ => omega
        have hb2 := sat x₀ hx₀ u hu (by rw [h2]; decide)
        obtain ⟨_, L₂, hL2_le, w₂⟩ := BRq2.mem_ball.mp hb2
        have hL2_ge : 2 ≤ L₂ := by
          cases w₂ with
          | refl => exact (hne rfl).elim
          | step _ hxu rest =>
            cases rest with
            | refl => exact Bool.noConfusion (hxu.symm.trans h1)
            | step _ _ _ => omega
        exact ⟨⟨L₁, hL1_ge, hL1_le, w₁⟩, ⟨L₂, hL2_ge, hL2_le, w₂⟩⟩
      · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  refine ⟨hne_in S pS a hinS, hne_out S zS a houtS, hne_in T pT b hinT, hne_out T zT b houtT,
    ?_, ?_, hloss, hgain⟩
  · intro u hu
    have ⟨huV, hnea⟩ := mem_sdiff.mp hu
    exact hsat_pair haV huV fun heq => hnea (mem_singleton.mpr heq.symm)
  · intro v hv
    have ⟨hvV, hneb⟩ := mem_sdiff.mp hv
    exact hsat_pair hbV hvV fun heq => hneb (mem_singleton.mpr heq.symm)

/-- **COMBINED `m = 1` CAPSTONE `Trade` LOCK:**
On EVERY `m = 1` (`|gone a| = 1`, `|gone (go a)| = 1`) periodic orbit of `go` in Capstone
(ALL `q ≥ 2`), BOTH unconditional saturation (`BRsub.Sat q E X.V ∧ E = X.D`) AND minimal period
`3 ≤ Function.minimalPeriod go a.val` hold simultaneously! -/
theorem capstone_singleton_trade_saturated_period_ge_three {q n : ℕ}
    (X : ShortestCycleWeights.Model q n) (hq : 1 ≤ q)
    {F : MarkedCyclePeeling.Family}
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
    (hOneA : (RawRepairAlternative.gone a.val).card = 1)
    (hOneB : (RawRepairAlternative.gone (go a.val)).card = 1) :
    let E := FirstPacketBarrier.graph X.D F
    BRsub.Sat q E X.V ∧ (∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v) ∧
      3 ≤ Function.minimalPeriod go a.val := by
  intro E
  obtain ⟨hsat, heq⟩ := capstone_singleton_trade_saturated X hq go join sat hCycle hMark a hOneA hOneB
  exact ⟨hsat, heq, marked_minimalPeriod_ge_three go join hMark a⟩

end SingletonTradeSatRigidity

end LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure

#print axioms LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure.q3_offset_no_shortcut_smallRow
#print axioms LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure.q3_petal_two_block_ratio_bounds
#print axioms LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure.q3_offset_theta1_disjoint_W_and_mass_bound
#print axioms LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure.q3_offset_theta1_sat_connectors
#print axioms LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit.q3_k1_to_balancedOffsetOrbit
#print axioms LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit.q3_k1_sharp_frontier
#print axioms LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit.q3_m2_to_balancedOffsetOrbit
#print axioms LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure.q3_petal_legal_roles
#print axioms LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure.q3_petal_sat_strict_bipartite_loops
#print axioms LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure.q3_petal_nonempty_roles_and_min_exterior_card
#print axioms LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure.capstone_half_block_period_three
#print axioms LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure.capstone_q3_all_iso_master_dichotomy
#print axioms LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure.singleton_trade_nonempty_contacts_and_sat_return
#print axioms LeanCH.BR.Closure.CapstoneQ3AllIsoAndTradeClosure.capstone_singleton_trade_saturated_period_ge_three
