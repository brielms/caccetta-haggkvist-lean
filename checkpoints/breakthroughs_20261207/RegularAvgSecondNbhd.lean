import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Regular Average Second Neighborhood (`∑ d⁺⁺ ≥ r n`), All-`r` Clean-Bridge Surplus,
Global Discharging Master Law, and Unconditional Regular `CH(4, r)` for `r ≤ 4`

Self-contained, zero-table, Fourier-free, eigenvalue-free combinatorial theorems for the
regular average second neighborhood hinge `∑ u, d⁺⁺(u) ≥ r |V|` on `r`-diregular 3-free
digraphs, compiling under CI strict flags with strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.

## Contents

1. **Pointwise Sink Bound (`pointwise_sink_bound`) & `r ≤ 3` Pointwise Closure (`avg_second_nbhd_r_le_3`)**:
   - For EVERY `r`-diregular 3-free digraph and EVERY `x ∈ N⁺(u)`:
     `d⁺⁺(u) + |N⁺(x) ∩ N⁺(u)| ≥ r`.
   - For ALL `r ≤ 3`, EVERY vertex `u` satisfies `d⁺⁺(u) ≥ r` pointwise (hence `∑ d⁺⁺ ≥ r |V|`).

2. **All-`r` Clean-Bridge Surplus Theorem (`clean_bridge_surplus_all_r`)**:
   - For EVERY `r`-diregular 3-free digraph and EVERY deficit vertex `u` (`d⁺⁺(u) = r - k`, `k ≥ 1`),
     letting `Δ(u) := e(D[N⁺(u)]) - k r ≥ 0`: whenever `2 Δ(u) < r - k`, there exists a
     100%-saturated clean bridge vertex `p* ∈ N⁺⁺(u)` with `N⁻(p*) = N⁺(u)` and
     `N⁺(p*) ∩ (N⁺(u) ∪ N⁺⁺(u)) = ∅`, forcing EVERY `x ∈ N⁺(u)` to satisfy:
       `d⁺⁺(x) ≥ r + |N⁺⁺(x) ∩ N⁺(u)|`!

3. **Zero-Casework Discharging Proof of `∑ d⁺⁺(u) ≥ 4 |V|` (`avg_second_nbhd_r4`)**:
   - Proves that for EVERY 4-diregular 3-free digraph on ANY finite vertex set `V`:
     1. Every deficit vertex `u` (`d⁺⁺(u) < 4`) has `D[N⁺(u)] ≅ C₄` (`Δ(u) = 0`),
     2. By `clean_bridge_surplus_all_r`, EVERY `x ∈ N⁺(u)` satisfies `d⁺⁺(x) ≥ 5` and has an
        in-neighbor in `N⁺(u)` (hence at most `3` deficit in-neighbors),
     3. Double-counting `4 |S₋| = e(S₋, S₊) ≤ 3 |S₊|` yields `∑ u, d⁺⁺(u) ≥ 4 |V|`!

4. **All-`r` Global Discharging Master Theorem (`discharging_master_all_r`)**:
   - General fractional discharging criterion for `∑ d⁺⁺(u) ≥ r |V|` at arbitrary `r ≥ 1`.

5. **Regular `CH(4, r)` Bridge (`regular_CH4_of_avg_second_nbhd`, `regular_CH4_r_le_4`)**:
   - Proves that ANY `r`-diregular **4-free** digraph satisfying `∑ d⁺⁺(u) ≥ r |V|` has
     `4 * r + 1 ≤ |V|` (`∃ v, d⁺⁺(v) + d⁻⁻(v) ≥ 2 r`, and `{v}, N⁺, N⁻, N⁺⁺, N⁻⁻` are pairwise
     disjoint in a 4-free digraph!).
   - Corollary: unconditional regular `CH(4, r)` for ALL `r ≤ 4`!
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd

open scoped BigOperators
open Finset

section DigraphDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Out-neighborhood `N⁺(u)`. -/
def outN (A : V → V → Prop) [DecidableRel A] (u : V) : Finset V :=
  Finset.univ.filter (fun v => A u v)

/-- In-neighborhood `N⁻(u)`. -/
def inN (A : V → V → Prop) [DecidableRel A] (u : V) : Finset V :=
  Finset.univ.filter (fun v => A v u)

/-- Strict second out-neighborhood `N⁺⁺(u) = N⁺(N⁺(u)) \ ({u} ∪ N⁺(u))`. -/
def secOutN (A : V → V → Prop) [DecidableRel A] (u : V) : Finset V :=
  Finset.univ.filter (fun z => z ≠ u ∧ ¬ A u z ∧ ∃ y : V, A u y ∧ A y z)

/-- Strict second in-neighborhood `N⁻⁻(u) = N⁻(N⁻(u)) \ ({u} ∪ N⁻(u))`. -/
def secInN (A : V → V → Prop) [DecidableRel A] (u : V) : Finset V :=
  Finset.univ.filter (fun z => z ≠ u ∧ ¬ A z u ∧ ∃ y : V, A z y ∧ A y u)

omit [DecidableEq V] in
lemma mem_outN {A : V → V → Prop} [DecidableRel A] {u v : V} :
    v ∈ outN A u ↔ A u v := by
  simp [outN]

omit [DecidableEq V] in
lemma mem_inN {A : V → V → Prop} [DecidableRel A] {u v : V} :
    v ∈ inN A u ↔ A v u := by
  simp [inN]

lemma mem_secOutN {A : V → V → Prop} [DecidableRel A] {u z : V} :
    z ∈ secOutN A u ↔ z ≠ u ∧ ¬ A u z ∧ ∃ y : V, A u y ∧ A y z := by
  simp [secOutN]

lemma mem_secInN {A : V → V → Prop} [DecidableRel A] {u z : V} :
    z ∈ secInN A u ↔ z ≠ u ∧ ¬ A z u ∧ ∃ y : V, A z y ∧ A y u := by
  simp [secInN]

/-- Out-neighbors of any `x ∈ N⁺(u)` split disjointly into `N⁺(u)` and `N⁺⁺(u)`. -/
lemma outN_split_of_mem_outN {A : V → V → Prop} [DecidableRel A]
    (hasym : ∀ a b : V, A a b → ¬ A b a)
    {u x : V} (hx : A u x) :
    outN A x = (outN A x ∩ outN A u) ∪ (outN A x ∩ secOutN A u) ∧
      Disjoint (outN A x ∩ outN A u) (outN A x ∩ secOutN A u) := by
  constructor
  · ext z
    simp only [Finset.mem_union, Finset.mem_inter, mem_outN, mem_secOutN]
    constructor
    · intro hxz
      by_cases huz : A u z
      · exact Or.inl ⟨hxz, huz⟩
      · refine Or.inr ⟨hxz, ?_, huz, x, hx, hxz⟩
        intro hzu; rw [hzu] at hxz; exact hasym u x hx hxz
    · rintro (⟨hxz, _⟩ | ⟨hxz, _⟩) <;> exact hxz
  · rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_inter, mem_outN, mem_secOutN] at hz1 hz2
    exact hz2.2.2.1 hz1.2

/-- **Theorem 1A (Pointwise Sink Bound, ALL `r`):**
For every `r`-out-regular oriented graph and every `x ∈ N⁺(u)`:
  `r ≤ d⁺⁺(u) + |N⁺(x) ∩ N⁺(u)|`. -/
theorem pointwise_sink_bound {A : V → V → Prop} [DecidableRel A]
    (hasym : ∀ a b : V, A a b → ¬ A b a)
    {r : ℕ} (hout : ∀ v : V, (outN A v).card = r)
    {u x : V} (hx : A u x) :
    r ≤ (secOutN A u).card + (outN A x ∩ outN A u).card := by
  obtain ⟨hunion, hdisj⟩ := outN_split_of_mem_outN hasym hx
  have hcard : r = (outN A x ∩ outN A u).card + (outN A x ∩ secOutN A u).card := by
    have hc := congrArg Finset.card hunion
    rw [hout x, Finset.card_union_of_disjoint hdisj] at hc
    exact hc
  have hle : (outN A x ∩ secOutN A u).card ≤ (secOutN A u).card :=
    Finset.card_le_card Finset.inter_subset_right
  omega

/-- Any 3-free digraph on a finite set `S` with `|S| ≤ 3` has a sink (`∃ x ∈ S, N⁺(x) ∩ S = ∅`). -/
lemma exists_sink_of_card_le_three {A : V → V → Prop} [DecidableRel A]
    (hirrefl : ∀ a : V, ¬ A a a)
    (hasym : ∀ a b : V, A a b → ¬ A b a)
    (htri : ∀ a b c : V, A a b → A b c → ¬ A c a)
    (S : Finset V) (hS_ne : S.Nonempty) (hS_card : S.card ≤ 3) :
    ∃ x ∈ S, (outN A x ∩ S).card = 0 := by
  by_contra hno
  push Not at hno
  have hall : ∀ x ∈ S, ∃ y ∈ S, A x y := by
    intro x hx
    have hpos : 0 < (outN A x ∩ S).card := Nat.pos_of_ne_zero (hno x hx)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_inter, mem_outN] at hy
    exact ⟨y, hy.2, hy.1⟩
  obtain ⟨a, ha⟩ := hS_ne
  obtain ⟨b, hb, hab⟩ := hall a ha
  have hba : b ≠ a := fun h => hirrefl a (h ▸ hab)
  obtain ⟨c, hc, hbc⟩ := hall b hb
  have hcb : c ≠ b := fun h => hirrefl b (h ▸ hbc)
  have hca : c ≠ a := fun h => hasym a b hab (h ▸ hbc)
  obtain ⟨d, hd, hcd⟩ := hall c hc
  have hdc : d ≠ c := fun h => hirrefl c (h ▸ hcd)
  have hdb : d ≠ b := fun h => hasym b c hbc (h ▸ hcd)
  have hda : d ≠ a := fun h => htri a b c hab hbc (h ▸ hcd)
  have hsub : ({a, b, c, d} : Finset V) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hdc.symm]
    · simp [hcb.symm, hdb.symm]
    · simp [hba.symm, hca.symm, hda.symm]
  have hle := Finset.card_le_card hsub
  omega

/-- **Theorem 1B (`r ≤ 3` Pointwise Second Neighborhood & Average Law):**
For EVERY `r`-out-regular 3-free digraph with `r ≤ 3`, EVERY vertex `u` satisfies `r ≤ d⁺⁺(u)`
pointwise, hence `r * |V| ≤ ∑ u, d⁺⁺(u)`! -/
theorem avg_second_nbhd_r_le_3 {A : V → V → Prop} [DecidableRel A]
    (hirrefl : ∀ a : V, ¬ A a a)
    (hasym : ∀ a b : V, A a b → ¬ A b a)
    (htri : ∀ a b c : V, A a b → A b c → ¬ A c a)
    {r : ℕ} (hr : r ≤ 3) (hout : ∀ v : V, (outN A v).card = r) :
    (∀ u : V, r ≤ (secOutN A u).card) ∧ r * Fintype.card V ≤ ∑ u : V, (secOutN A u).card := by
  have hpt : ∀ u : V, r ≤ (secOutN A u).card := by
    intro u
    by_cases hr0 : r = 0
    · omega
    · have hne : (outN A u).Nonempty := Finset.card_pos.mp (by rw [hout u]; omega)
      obtain ⟨x, hx, hx0⟩ := exists_sink_of_card_le_three hirrefl hasym htri
        (outN A u) hne (by rw [hout u]; exact hr)
      have hbd := pointwise_sink_bound hasym hout (mem_outN.mp hx)
      omega
  refine ⟨hpt, ?_⟩
  calc
    r * Fintype.card V = ∑ _u : V, r := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ u : V, (secOutN A u).card := Finset.sum_le_sum (fun u _ => hpt u)

/-! ### Part 2: All-`r` Clean-Bridge Surplus Theorem -/

/-- **Theorem 2A (All-`r` Clean-Bridge Surplus Theorem):**
For EVERY `r`-diregular 3-free digraph and EVERY deficit vertex `u` with `d⁺⁺(u) = r - k`
(`1 ≤ k`, `k < r`), letting `H := N⁺(u)`, `M := N⁺⁺(u)`, and `eH := ∑ x ∈ H, |N⁺(x) ∩ H|`:
1. `k * r ≤ eH`, and
2. Whenever `2 * (eH - k * r) < r - k`, there exists a 100%-saturated clean bridge vertex
   `p* ∈ M` with `N⁻(p*) = H` and `N⁺(p*) ∩ (H ∪ M) = ∅`, forcing EVERY `x ∈ H` to satisfy:
     `r + |N⁺⁺(x) ∩ H| ≤ d⁺⁺(x)`! -/
theorem clean_bridge_surplus_all_r {A : V → V → Prop} [DecidableRel A]
    (hasym : ∀ a b : V, A a b → ¬ A b a)
    {r : ℕ} (hout : ∀ v : V, (outN A v).card = r) (hin : ∀ v : V, (inN A v).card = r)
    {u : V} {k : ℕ} (hkr : k < r) (hdef : (secOutN A u).card = r - k) :
    let H := outN A u
    let eH := ∑ x ∈ H, (outN A x ∩ H).card
    k * r ≤ eH ∧
      (2 * (eH - k * r) < r - k →
        ∀ x ∈ H, r + (secOutN A x ∩ H).card ≤ (secOutN A x).card) := by
  intro H eH
  let M := secOutN A u
  have hH_card : H.card = r := hout u
  have hH_deg : ∀ x ∈ H, k ≤ (outN A x ∩ H).card := by
    intro x hx
    have hbd := pointwise_sink_bound hasym hout (mem_outN.mp hx)
    dsimp [H] at hbd ⊢; omega
  have heH_ge : k * r ≤ eH := by
    calc
      k * r = ∑ _x ∈ H, k := by rw [Finset.sum_const, hH_card, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ H, (outN A x ∩ H).card := Finset.sum_le_sum (fun x hx => hH_deg x hx)
  refine ⟨heH_ge, fun hslack x hx => ?_⟩
  have hHM_disj : Disjoint H M := by
    rw [Finset.disjoint_left]
    intro z hzH hzM
    exact (mem_secOutN.mp hzM).2.1 (mem_outN.mp hzH)
  -- Double count edges from H to M
  have hHM_out : ∑ y ∈ H, (outN A y ∩ M).card + eH = r * r := by
    have hpt : ∀ y ∈ H, (outN A y ∩ M).card + (outN A y ∩ H).card = r := by
      intro y hy
      obtain ⟨hunion, hdisj⟩ := outN_split_of_mem_outN hasym (mem_outN.mp hy)
      have hc := congrArg Finset.card hunion
      rw [hout y, Finset.card_union_of_disjoint hdisj] at hc
      dsimp [H, M] at hc ⊢; omega
    rw [← Finset.sum_add_distrib]
    calc
      ∑ y ∈ H, ((outN A y ∩ M).card + (outN A y ∩ H).card) = ∑ _y ∈ H, r :=
        Finset.sum_congr rfl hpt
      _ = r * r := by rw [Finset.sum_const, hH_card, smul_eq_mul]
  have hHM_swap : ∑ y ∈ H, (outN A y ∩ M).card = ∑ p ∈ M, (inN A p ∩ H).card := by
    have hL : ∀ y ∈ H, (outN A y ∩ M).card = ∑ p ∈ M, if A y p then 1 else 0 := by
      intro y _
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp [mem_outN, and_comm]
    have hR : ∀ p ∈ M, (inN A p ∩ H).card = ∑ y ∈ H, if A y p then 1 else 0 := by
      intro p _
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp [mem_inN, and_comm]
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
  -- Define external in-degree slack s(p) = r - |N⁻(p) ∩ H| and internal out-degree dMp(p) = |N⁺(p) ∩ M|
  let s : V → ℕ := fun p => r - (inN A p ∩ H).card
  let dMp : V → ℕ := fun p => (outN A p ∩ M).card
  have hs_le : ∀ p : V, (inN A p ∩ H).card ≤ r := fun p => by
    calc
      (inN A p ∩ H).card ≤ (inN A p).card := Finset.card_le_card Finset.inter_subset_left
      _ = r := hin p
  have hsum_s : ∑ p ∈ M, s p = eH - k * r := by
    have hadd : ∑ p ∈ M, s p + ∑ p ∈ M, (inN A p ∩ H).card = (r - k) * r := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ p ∈ M, s p + (inN A p ∩ H).card = r := fun p _ => by
        dsimp [s]; have := hs_le p; omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, hdef, smul_eq_mul]
    have hmul : (r - k) * r + k * r = r * r := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hkr)]
    omega
  have hM_swap : ∑ p ∈ M, dMp p = ∑ q ∈ M, (inN A q ∩ M).card := by
    have hL : ∀ p ∈ M, dMp p = ∑ q ∈ M, if A p q then 1 else 0 := by
      intro p _
      dsimp [dMp]
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext q; simp [mem_outN, and_comm]
    have hR : ∀ q ∈ M, (inN A q ∩ M).card = ∑ p ∈ M, if A p q then 1 else 0 := by
      intro q _
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp [mem_inN, and_comm]
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
  have hsum_dMp : ∑ p ∈ M, dMp p ≤ ∑ p ∈ M, s p := by
    rw [hM_swap]
    refine Finset.sum_le_sum (fun q _ => ?_)
    have hdisj_q : Disjoint (inN A q ∩ H) (inN A q ∩ M) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hHM_disj
    have hsub_q : (inN A q ∩ H) ∪ (inN A q ∩ M) ⊆ inN A q :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hc := Finset.card_le_card hsub_q
    rw [Finset.card_union_of_disjoint hdisj_q, hin q] at hc
    dsimp [s]; omega
  have hsum_bad : ∑ p ∈ M, (s p + dMp p) < M.card := by
    rw [Finset.sum_add_distrib, hdef]
    omega
  -- Pigeonhole: ∃ p* ∈ M with s(p*) = 0 and dMp(p*) = 0
  have hex : ∃ p ∈ M, s p + dMp p = 0 := by
    by_contra hno
    push Not at hno
    have hge : M.card ≤ ∑ p ∈ M, (s p + dMp p) := by
      calc
        M.card = ∑ _p ∈ M, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ p ∈ M, (s p + dMp p) := Finset.sum_le_sum (fun p hp => Nat.pos_of_ne_zero (hno p hp))
    omega
  obtain ⟨p, hpM, hp0⟩ := hex
  have hsp0 : s p = 0 := by omega
  have hdMp0 : dMp p = 0 := by omega
  have hHp_eq : inN A p ∩ H = H := by
    refine Finset.eq_of_subset_of_card_le Finset.inter_subset_right ?_
    have := hs_le p; dsimp [s] at hsp0; omega
  have hall_to_p : ∀ y ∈ H, A y p := by
    intro y hy
    rw [← hHp_eq] at hy
    exact mem_inN.mp (Finset.mem_inter.mp hy).1
  have hAxp : A x p := hall_to_p x hx
  -- Every z ∈ outN A p is disjoint from H and M, hence lies in secOutN A x \ H!
  have hdisj_H : Disjoint (outN A p) H := by
    rw [Finset.disjoint_left]
    intro z hzp hzH
    exact hasym z p (hall_to_p z hzH) (mem_outN.mp hzp)
  have hdisj_M : Disjoint (outN A p) M := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.card_eq_zero.mp hdMp0
  have houtp_sub : outN A p ⊆ secOutN A x := by
    intro z hzp
    rw [mem_secOutN]
    refine ⟨?_, ?_, p, hAxp, mem_outN.mp hzp⟩
    · intro hzx; subst hzx
      exact Finset.disjoint_left.mp hdisj_H hzp hx
    · intro hAxz
      obtain ⟨hunion, _⟩ := outN_split_of_mem_outN hasym (mem_outN.mp hx)
      have hz_mem : z ∈ outN A x := mem_outN.mpr hAxz
      rw [hunion, Finset.mem_union] at hz_mem
      rcases hz_mem with hzH | hzM
      · exact Finset.disjoint_left.mp hdisj_H hzp (Finset.mem_inter.mp hzH).2
      · exact Finset.disjoint_left.mp hdisj_M hzp (Finset.mem_inter.mp hzM).2
  have hdisj_sec : Disjoint (outN A p) (secOutN A x ∩ H) :=
    Disjoint.mono_right Finset.inter_subset_right hdisj_H
  have hunion_sub : outN A p ∪ (secOutN A x ∩ H) ⊆ secOutN A x :=
    Finset.union_subset houtp_sub Finset.inter_subset_left
  have hcard_le := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj_sec, hout p] at hcard_le
  exact hcard_le

/-! ### Part 3: Zero-Casework Discharging Proof of `∑ d⁺⁺(u) ≥ 4 |V|` (`r = 4`) -/

/-- Any 3-free digraph on a 4-element set `H` with `δ⁺(H) ≥ 1` is a chordless directed 4-cycle:
every `x ∈ H` has `|N⁺(x) ∩ H| = 1`, has an in-neighbor in `H`, and has `|N⁺⁺(x) ∩ H| ≥ 1`! -/
lemma four_vertex_c4_structure {A : V → V → Prop} [DecidableRel A]
    (hirrefl : ∀ a : V, ¬ A a a)
    (hasym : ∀ a b : V, A a b → ¬ A b a)
    (htri : ∀ a b c : V, A a b → A b c → ¬ A c a)
    (H : Finset V) (hH_card : H.card = 4)
    (hmin : ∀ x ∈ H, 1 ≤ (outN A x ∩ H).card) :
    ∀ x ∈ H, (outN A x ∩ H).card = 1 ∧ (∃ y ∈ H, A y x) ∧ 1 ≤ (secOutN A x ∩ H).card := by
  have hall : ∀ x ∈ H, ∃ y ∈ H, A x y := by
    intro x hx
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hmin x hx))
    simp only [Finset.mem_inter, mem_outN] at hy
    exact ⟨y, hy.2, hy.1⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  obtain ⟨b, hb, hab⟩ := hall a ha
  have hba : b ≠ a := fun h => hirrefl a (h ▸ hab)
  obtain ⟨c, hc, hbc⟩ := hall b hb
  have hcb : c ≠ b := fun h => hirrefl b (h ▸ hbc)
  have hca : c ≠ a := fun h => hasym a b hab (h ▸ hbc)
  obtain ⟨d, hd, hcd⟩ := hall c hc
  have hdc : d ≠ c := fun h => hirrefl c (h ▸ hcd)
  have hdb : d ≠ b := fun h => hasym b c hbc (h ▸ hcd)
  have hda : d ≠ a := fun h => htri a b c hab hbc (h ▸ hcd)
  have h4_sub : ({a, b, c, d} : Finset V) ⊆ H := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have h4_card : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hdc.symm]
    · simp [hcb.symm, hdb.symm]
    · simp [hba.symm, hca.symm, hda.symm]
  have hH_eq : H = {a, b, c, d} :=
    (Finset.eq_of_subset_of_card_le h4_sub (by omega)).symm
  obtain ⟨e, he, hde⟩ := hall d hd
  have hda_arc : A d a := by
    rw [hH_eq] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with hea | heb | hec | hed
    · exact hea ▸ hde
    · exact absurd (heb ▸ hde) (htri b c d hbc hcd)
    · exact absurd (hec ▸ hde) (hasym c d hcd)
    · exact absurd (hed ▸ hde) (hirrefl d)
  -- No chords or reverses among {a, b, c, d}
  have hnac : ¬ A a c := fun h => htri a c d h hcd hda_arc
  have hnca : ¬ A c a := fun h => htri c a b h hab hbc
  have hnbd : ¬ A b d := fun h => htri b d a h hda_arc hab
  have hndb : ¬ A d b := fun h => htri d b c h hbc hcd
  -- Verify all three claims on each of a, b, c, d
  have hcheck : ∀ p q r s : V,
      p ∈ H → q ∈ H → r ∈ H → s ∈ H →
      (∀ z ∈ H, z = p ∨ z = q ∨ z = r ∨ z = s) →
      A p q → A q r → A r s → A s p →
      ¬ A p r → r ≠ p →
      (outN A p ∩ H).card = 1 ∧ (∃ y ∈ H, A y p) ∧ 1 ≤ (secOutN A p ∩ H).card := by
    intro p q r s hp hq hr hs hmem hpq hqr hrs hsp hnpr hrp
    have hout_eq : outN A p ∩ H = {q} := by
      ext z
      simp only [Finset.mem_inter, mem_outN, Finset.mem_singleton]
      constructor
      · rintro ⟨hpz, hzH⟩
        rcases hmem z hzH with hzp | hzq | hzr | hzs
        · exact absurd (hzp ▸ hpz) (hirrefl p)
        · exact hzq
        · exact absurd (hzr ▸ hpz) hnpr
        · exact absurd (hzs ▸ hpz) (hasym s p hsp)
      · rintro rfl; exact ⟨hpq, hq⟩
    have hr_sec : r ∈ secOutN A p ∩ H := by
      rw [Finset.mem_inter, mem_secOutN]
      exact ⟨⟨hrp, hnpr, q, hpq, hqr⟩, hr⟩
    exact ⟨by rw [hout_eq, Finset.card_singleton], ⟨s, hs, hsp⟩,
      Finset.card_pos.mpr ⟨r, hr_sec⟩⟩
  intro x hx
  have hx' := hx
  rw [hH_eq] at hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  have hmem_all : ∀ z ∈ H, z = a ∨ z = b ∨ z = c ∨ z = d := by
    intro z hz; rw [hH_eq] at hz; simpa using hz
  rcases hx' with hxa | hxb | hxc | hxd
  · rw [hxa]
    exact hcheck a b c d ha hb hc hd hmem_all hab hbc hcd hda_arc hnac hca
  · rw [hxb]
    exact hcheck b c d a hb hc hd ha
      (fun z hz => by rcases hmem_all z hz with h | h | h | h <;> tauto)
      hbc hcd hda_arc hab hnbd hdb
  · rw [hxc]
    exact hcheck c d a b hc hd ha hb
      (fun z hz => by rcases hmem_all z hz with h | h | h | h <;> tauto)
      hcd hda_arc hab hbc hnca hca.symm
  · rw [hxd]
    exact hcheck d a b c hd ha hb hc
      (fun z hz => by rcases hmem_all z hz with h | h | h | h <;> tauto)
      hda_arc hab hbc hcd hndb hdb.symm

/-- **Theorem 3A (Global Discharging Proof of `∑ d⁺⁺(u) ≥ 4 |V|` for ALL 4-Diregular 3-Free Digraphs):**
For EVERY 4-diregular 3-free digraph on ANY finite vertex set `V`:
  `4 * |V| ≤ ∑ u, d⁺⁺(u)`! -/
theorem avg_second_nbhd_r4 {A : V → V → Prop} [DecidableRel A]
    (hirrefl : ∀ a : V, ¬ A a a)
    (hasym : ∀ a b : V, A a b → ¬ A b a)
    (htri : ∀ a b c : V, A a b → A b c → ¬ A c a)
    (hout : ∀ v : V, (outN A v).card = 4) (hin : ∀ v : V, (inN A v).card = 4) :
    4 * Fintype.card V ≤ ∑ u : V, (secOutN A u).card := by
  let Sminus : Finset V := Finset.univ.filter (fun u => (secOutN A u).card < 4)
  let Splus : Finset V := Finset.univ.filter (fun u => 5 ≤ (secOutN A u).card)
  -- Every u ∈ Sminus has d⁺⁺(u) = 3, and every x ∈ N⁺(u) lies in Splus AND has an in-neighbor in Splus!
  have hdef_prop : ∀ u ∈ Sminus, (secOutN A u).card = 3 ∧
      ∀ x ∈ outN A u, x ∈ Splus ∧ ∃ y ∈ outN A u, A y x ∧ y ∈ Splus := by
    intro u hu
    have hlt : (secOutN A u).card < 4 := (Finset.mem_filter.mp hu).2
    have hmin : ∀ x ∈ outN A u, 1 ≤ (outN A x ∩ outN A u).card := by
      intro x hx
      have hbd := pointwise_sink_bound hasym hout (mem_outN.mp hx)
      omega
    have hc4 := four_vertex_c4_structure hirrefl hasym htri (outN A u) (hout u) hmin
    have hcard3 : (secOutN A u).card = 3 := by
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hout u]; norm_num : 0 < (outN A u).card)
      have hbd := pointwise_sink_bound hasym hout (mem_outN.mp hx₀)
      have h1 := (hc4 x₀ hx₀).1
      omega
    have heH : ∑ x ∈ outN A u, (outN A x ∩ outN A u).card = 4 := by
      calc
        ∑ x ∈ outN A u, (outN A x ∩ outN A u).card = ∑ _x ∈ outN A u, 1 :=
          Finset.sum_congr rfl (fun x hx => (hc4 x hx).1)
        _ = 4 := by rw [Finset.sum_const, hout u, smul_eq_mul, mul_one]
    have hbridge := (clean_bridge_surplus_all_r hasym hout hin (k := 1) (by omega)
      (by omega : (secOutN A u).card = 4 - 1)).2
    have hge5 : ∀ x ∈ outN A u, x ∈ Splus := by
      intro x hx
      have h1 := hbridge (by dsimp; omega) x hx
      have h2 := (hc4 x hx).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
    refine ⟨hcard3, fun x hx => ⟨hge5 x hx, ?_⟩⟩
    obtain ⟨y, hyH, hyx⟩ := (hc4 x hx).2.1
    exact ⟨y, hyH, hyx, hge5 y hyH⟩
  -- Double count arcs from Sminus into Splus: 4 |Sminus| = e(Sminus, Splus) ≤ 3 |Splus|!
  have hLHS : ∑ u ∈ Sminus, (outN A u ∩ Splus).card = 4 * Sminus.card := by
    have hpt : ∀ u ∈ Sminus, (outN A u ∩ Splus).card = 4 := by
      intro u hu
      have hsub : outN A u ⊆ Splus := fun x hx => ((hdef_prop u hu).2 x hx).1
      rw [Finset.inter_eq_left.mpr hsub, hout u]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  have hswap : ∑ u ∈ Sminus, (outN A u ∩ Splus).card = ∑ x ∈ Splus, (inN A x ∩ Sminus).card := by
    have hL : ∀ u ∈ Sminus, (outN A u ∩ Splus).card = ∑ x ∈ Splus, if A u x then 1 else 0 := by
      intro u _
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp [mem_outN, and_comm]
    have hR : ∀ x ∈ Splus, (inN A x ∩ Sminus).card = ∑ u ∈ Sminus, if A u x then 1 else 0 := by
      intro x _
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u; simp [mem_inN, and_comm]
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
  have hRHS : ∑ x ∈ Splus, (inN A x ∩ Sminus).card ≤ 3 * Splus.card := by
    calc
      ∑ x ∈ Splus, (inN A x ∩ Sminus).card ≤ ∑ _x ∈ Splus, 3 := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        by_cases hne : (inN A x ∩ Sminus).Nonempty
        · obtain ⟨u, hu⟩ := hne
          simp only [Finset.mem_inter, mem_inN] at hu
          obtain ⟨y, _, hyx, hySplus⟩ := ((hdef_prop u hu.2).2 x (mem_outN.mpr hu.1)).2
          have hy_in : y ∈ inN A x := mem_inN.mpr hyx
          have hy_not : y ∉ Sminus := by
            intro hcontr
            have h1 := (Finset.mem_filter.mp hcontr).2
            have h2 := (Finset.mem_filter.mp hySplus).2
            omega
          have hsub : inN A x ∩ Sminus ⊆ (inN A x).erase y := by
            intro z hz
            simp only [Finset.mem_inter] at hz
            exact Finset.mem_erase.mpr ⟨fun hzy => hy_not (hzy ▸ hz.2), hz.1⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hy_in, hin x] at hc
          exact hc
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
      _ = 3 * Splus.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_ineq : Sminus.card ≤ Splus.card := by omega
  -- Convert Sminus.card ≤ Splus.card directly to 4 * |V| ≤ ∑ d⁺⁺(u)
  have hsum_ge : ∑ u : V, (4 : ℕ) + Splus.card ≤ ∑ u : V, (secOutN A u).card + Sminus.card := by
    have hpt : ∀ u : V, 4 + (if 5 ≤ (secOutN A u).card then 1 else 0) ≤
        (secOutN A u).card + (if (secOutN A u).card < 4 then 1 else 0) := by
      intro u
      by_cases hlt : (secOutN A u).card < 4
      · have h3 := (hdef_prop u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)).1
        simp [h3]
      · by_cases h5 : 5 ≤ (secOutN A u).card
        · simp [hlt, h5]
        · simp [hlt, h5]; omega
    have hsum := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => hpt u)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hSp : ∑ u : V, (if 5 ≤ (secOutN A u).card then 1 else 0) = Splus.card := by
      dsimp [Splus]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hSm : ∑ u : V, (if (secOutN A u).card < 4 then 1 else 0) = Sminus.card := by
      dsimp [Sminus]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hSp, hSm] at hsum
    exact hsum
  have h4V : ∑ _u : V, (4 : ℕ) = 4 * Fintype.card V := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  omega

/-- **Out-Regular Sink-Bridge Lemma (ZERO In-Regularity Needed!):**
If every `y ∈ H := N⁺(u)` sends arcs to every `p ∈ M := N⁺⁺(u)` and `D[M]` has a sink
`p* ∈ M` (`N⁺(p*) ∩ M = ∅`), then ALL `r` out-arcs of `p*` land in `N⁺⁺(x) \ H` for every
`x ∈ H`, forcing `r + |N⁺⁺(x) ∩ H| ≤ d⁺⁺(x)` with ZERO in-regularity assumption! -/
lemma outreg_sink_bridge {A : V → V → Prop} [DecidableRel A]
    (hasym : ∀ a b : V, A a b → ¬ A b a)
    {r : ℕ} (hout : ∀ v : V, (outN A v).card = r)
    {u : V}
    (hcomplete : ∀ y ∈ outN A u, ∀ p ∈ secOutN A u, A y p)
    (hsink : ∃ p ∈ secOutN A u, (outN A p ∩ secOutN A u).card = 0) :
    ∀ x ∈ outN A u, r + (secOutN A x ∩ outN A u).card ≤ (secOutN A x).card := by
  obtain ⟨p, hpM, hp0⟩ := hsink
  intro x hx
  have hAxp : A x p := hcomplete x hx p hpM
  have hdisj_H : Disjoint (outN A p) (outN A u) := by
    rw [Finset.disjoint_left]
    intro z hzp hzH
    exact hasym z p (hcomplete z hzH p hpM) (mem_outN.mp hzp)
  have hdisj_M : Disjoint (outN A p) (secOutN A u) := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.card_eq_zero.mp hp0
  have houtp_sub : outN A p ⊆ secOutN A x := by
    intro z hzp
    rw [mem_secOutN]
    refine ⟨?_, ?_, p, hAxp, mem_outN.mp hzp⟩
    · intro hzx; subst hzx
      exact Finset.disjoint_left.mp hdisj_H hzp hx
    · intro hAxz
      obtain ⟨hunion, _⟩ := outN_split_of_mem_outN hasym (mem_outN.mp hx)
      have hz_mem : z ∈ outN A x := mem_outN.mpr hAxz
      rw [hunion, Finset.mem_union] at hz_mem
      rcases hz_mem with hzH | hzM
      · exact Finset.disjoint_left.mp hdisj_H hzp (Finset.mem_inter.mp hzH).2
      · exact Finset.disjoint_left.mp hdisj_M hzp (Finset.mem_inter.mp hzM).2
  have hdisj_sec : Disjoint (outN A p) (secOutN A x ∩ outN A u) :=
    Disjoint.mono_right Finset.inter_subset_right hdisj_H
  have hunion_sub : outN A p ∪ (secOutN A x ∩ outN A u) ⊆ secOutN A x :=
    Finset.union_subset houtp_sub Finset.inter_subset_left
  have hcard_le := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj_sec, hout p] at hcard_le
  exact hcard_le

/-- **Theorem 3B (Exact 2-Valued Proof of `OR-SPEC-SEY` for ALL 4-OUT-REGULAR 3-Free Digraphs!):**
ZERO in-regularity needed! Setting `x u = 3` if `u ∈ ⋃_{v : d⁺⁺(v) < 4} N⁺(v)` and `x u = 4`
otherwise yields an explicit strictly positive Collatz–Wielandt sub-eigenvector satisfying
  `∑ v ∈ N⁺(u), x v ≤ d⁺⁺(u) * x u`  for EVERY vertex `u : V`
(proving `ρ_spec(diag(1 / d⁺⁺) A) ≤ 1` for EVERY 4-out-regular 3-free digraph!). -/
theorem or_spec_sey_r4 {A : V → V → Prop} [DecidableRel A]
    (hirrefl : ∀ a : V, ¬ A a a)
    (hasym : ∀ a b : V, A a b → ¬ A b a)
    (htri : ∀ a b c : V, A a b → A b c → ¬ A c a)
    (hout : ∀ v : V, (outN A v).card = 4) :
    ∃ x : V → ℝ, (∀ u : V, 0 < x u) ∧
      ∀ u : V, ∑ v ∈ outN A u, x v ≤ ((secOutN A u).card : ℝ) * x u := by
  classical
  let Sminus : Finset V := Finset.univ.filter (fun u => (secOutN A u).card < 4)
  let Hall : Finset V := Finset.univ.filter (fun y => ∃ u ∈ Sminus, A u y)
  have hdef_prop : ∀ u ∈ Sminus, (secOutN A u).card = 3 ∧
      ∀ y ∈ outN A u, 5 ≤ (secOutN A y).card ∧ ∃ z ∈ outN A u, A y z := by
    intro u hu
    have hlt : (secOutN A u).card < 4 := (Finset.mem_filter.mp hu).2
    have hmin : ∀ y ∈ outN A u, 1 ≤ (outN A y ∩ outN A u).card := by
      intro y hy
      have hbd := pointwise_sink_bound hasym hout (mem_outN.mp hy)
      omega
    have hc4 := four_vertex_c4_structure hirrefl hasym htri (outN A u) (hout u) hmin
    have hcard3 : (secOutN A u).card = 3 := by
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by rw [hout u]; norm_num : 0 < (outN A u).card)
      have hbd := pointwise_sink_bound hasym hout (mem_outN.mp hy₀)
      have h1 := (hc4 y₀ hy₀).1
      omega
    have hcomplete : ∀ y ∈ outN A u, ∀ p ∈ secOutN A u, A y p := by
      intro y hy p hp
      obtain ⟨hunion, hdisj⟩ := outN_split_of_mem_outN hasym (mem_outN.mp hy)
      have hc := congrArg Finset.card hunion
      rw [hout y, Finset.card_union_of_disjoint hdisj, (hc4 y hy).1] at hc
      have heq : outN A y ∩ secOutN A u = secOutN A u :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← heq] at hp
      exact mem_outN.mp (Finset.mem_inter.mp hp).1
    have hsink : ∃ p ∈ secOutN A u, (outN A p ∩ secOutN A u).card = 0 :=
      exists_sink_of_card_le_three hirrefl hasym htri (secOutN A u)
        (Finset.card_pos.mp (by omega)) (by omega)
    have hbridge := outreg_sink_bridge hasym hout hcomplete hsink
    refine ⟨hcard3, fun y hy => ?_⟩
    have h1 := hbridge y hy
    have h2 := (hc4 y hy).2.2
    have hpos : 0 < (outN A y ∩ outN A u).card := by have := hmin y hy; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_inter, mem_outN] at hz
    exact ⟨by omega, z, mem_outN.mpr hz.2, hz.1⟩
  let x : V → ℝ := fun u => if u ∈ Hall then (3 : ℝ) else 4
  refine ⟨x, fun u => by dsimp [x]; split_ifs <;> norm_num, fun u => ?_⟩
  by_cases huM : u ∈ Sminus
  · have hu_not_Hall : u ∉ Hall := by
      intro huH
      obtain ⟨u₀, hu₀, hu₀u⟩ := (Finset.mem_filter.mp huH).2
      have hge5 := ((hdef_prop u₀ hu₀).2 u (mem_outN.mpr hu₀u)).1
      have hlt := (Finset.mem_filter.mp huM).2
      omega
    have hx_u : x u = 4 := by dsimp [x]; simp [hu_not_Hall]
    have h3 : (secOutN A u).card = 3 := (hdef_prop u huM).1
    have hall_v : ∀ v ∈ outN A u, x v = 3 := by
      intro v hv
      have hvH : v ∈ Hall := Finset.mem_filter.mpr ⟨Finset.mem_univ v, u, huM, mem_outN.mp hv⟩
      dsimp [x]; simp [hvH]
    rw [Finset.sum_congr rfl hall_v, Finset.sum_const, hout u, nsmul_eq_mul, h3, hx_u]
    norm_num
  · by_cases huH : u ∈ Hall
    · obtain ⟨u₀, hu₀, hu₀u⟩ := (Finset.mem_filter.mp huH).2
      obtain ⟨hge5, z, hzH, huz⟩ := (hdef_prop u₀ hu₀).2 u (mem_outN.mpr hu₀u)
      have hz_out : z ∈ outN A u := mem_outN.mpr huz
      have hz_Hall : z ∈ Hall := Finset.mem_filter.mpr ⟨Finset.mem_univ z, u₀, hu₀, mem_outN.mp hzH⟩
      have hx_u : x u = 3 := by dsimp [x]; simp [huH]
      have hx_z : x z = 3 := by dsimp [x]; simp [hz_Hall]
      have hx_le4 : ∀ v : V, x v ≤ 4 := fun v => by dsimp [x]; split_ifs <;> norm_num
      have hsum : ∑ v ∈ outN A u, x v ≤ 15 := by
        rw [← Finset.add_sum_erase _ _ hz_out, hx_z]
        have hrest : ∑ v ∈ (outN A u).erase z, x v ≤ 12 := by
          calc
            ∑ v ∈ (outN A u).erase z, x v ≤ ∑ _v ∈ (outN A u).erase z, (4 : ℝ) :=
              Finset.sum_le_sum (fun v _ => hx_le4 v)
            _ = (((outN A u).erase z).card : ℝ) * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = 12 := by rw [Finset.card_erase_of_mem hz_out, hout u]; norm_num
        linarith
      have hge5' : (5 : ℝ) ≤ ((secOutN A u).card : ℝ) := by exact_mod_cast hge5
      rw [hx_u]; nlinarith
    · have hge4 : 4 ≤ (secOutN A u).card := by
        by_contra hlt
        exact huM (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩)
      have hx_u : x u = 4 := by dsimp [x]; simp [huH]
      have hx_le4 : ∀ v : V, x v ≤ 4 := fun v => by dsimp [x]; split_ifs <;> norm_num
      have hsum : ∑ v ∈ outN A u, x v ≤ 16 := by
        calc
          ∑ v ∈ outN A u, x v ≤ ∑ _v ∈ outN A u, (4 : ℝ) :=
            Finset.sum_le_sum (fun v _ => hx_le4 v)
          _ = ((outN A u).card : ℝ) * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = 16 := by rw [hout u]; norm_num
      have hge4' : (4 : ℝ) ≤ ((secOutN A u).card : ℝ) := by exact_mod_cast hge4
      rw [hx_u]; nlinarith

/-- Any oriented graph on a 3-element set `H` with `δ⁺(H) ≥ 1` is a directed 3-cycle `T₃`:
every `x ∈ H` has `|N⁺(x) ∩ H| = 1` and `|N⁺⁺(x) ∩ H| ≥ 1` (ZERO 3-free assumption!). -/
lemma three_vertex_c3_structure {A : V → V → Prop} [DecidableRel A]
    (hirrefl : ∀ a : V, ¬ A a a)
    (hasym : ∀ a b : V, A a b → ¬ A b a)
    (H : Finset V) (hH_card : H.card = 3)
    (hmin : ∀ x ∈ H, 1 ≤ (outN A x ∩ H).card) :
    ∀ x ∈ H, (outN A x ∩ H).card = 1 ∧ 1 ≤ (secOutN A x ∩ H).card := by
  have hall : ∀ x ∈ H, ∃ y ∈ H, A x y := by
    intro x hx
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hmin x hx))
    simp only [Finset.mem_inter, mem_outN] at hy
    exact ⟨y, hy.2, hy.1⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  obtain ⟨b, hb, hab⟩ := hall a ha
  have hba : b ≠ a := fun h => hirrefl a (h ▸ hab)
  obtain ⟨c, hc, hbc⟩ := hall b hb
  have hcb : c ≠ b := fun h => hirrefl b (h ▸ hbc)
  have hca : c ≠ a := fun h => hasym a b hab (h ▸ hbc)
  have h3_sub : ({a, b, c} : Finset V) ⊆ H := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h3_card : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hcb.symm]
    · simp [hba.symm, hca.symm]
  have hH_eq : H = {a, b, c} :=
    (Finset.eq_of_subset_of_card_le h3_sub (by omega)).symm
  obtain ⟨e, he, hce⟩ := hall c hc
  have hca_arc : A c a := by
    rw [hH_eq] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with hea | heb | hec
    · exact hea ▸ hce
    · exact absurd (heb ▸ hce) (hasym b c hbc)
    · exact absurd (hec ▸ hce) (hirrefl c)
  have hcheck : ∀ p q r : V,
      p ∈ H → q ∈ H → r ∈ H →
      (∀ z ∈ H, z = p ∨ z = q ∨ z = r) →
      A p q → A q r → A r p → r ≠ p →
      (outN A p ∩ H).card = 1 ∧ 1 ≤ (secOutN A p ∩ H).card := by
    intro p q r hp hq hr hmem hpq hqr hrp hne
    have hout_eq : outN A p ∩ H = {q} := by
      ext z
      simp only [Finset.mem_inter, mem_outN, Finset.mem_singleton]
      constructor
      · rintro ⟨hpz, hzH⟩
        rcases hmem z hzH with hzp | hzq | hzr
        · exact absurd (hzp ▸ hpz) (hirrefl p)
        · exact hzq
        · exact absurd (hzr ▸ hpz) (hasym r p hrp)
      · rintro rfl; exact ⟨hpq, hq⟩
    have hr_sec : r ∈ secOutN A p ∩ H := by
      rw [Finset.mem_inter, mem_secOutN]
      exact ⟨⟨hne, hasym r p hrp, q, hpq, hqr⟩, hr⟩
    exact ⟨by rw [hout_eq, Finset.card_singleton], Finset.card_pos.mpr ⟨r, hr_sec⟩⟩
  intro x hx
  have hx' := hx
  rw [hH_eq] at hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  have hmem_all : ∀ z ∈ H, z = a ∨ z = b ∨ z = c := by
    intro z hz; rw [hH_eq] at hz; simpa using hz
  rcases hx' with hxa | hxb | hxc
  · rw [hxa]; exact hcheck a b c ha hb hc hmem_all hab hbc hca_arc hca
  · rw [hxb]
    exact hcheck b c a hb hc ha (fun z hz => by rcases hmem_all z hz with h | h | h <;> tauto)
      hbc hca_arc hab hba.symm
  · rw [hxc]
    exact hcheck c a b hc ha hb (fun z hz => by rcases hmem_all z hz with h | h | h <;> tauto)
      hca_arc hab hbc hcb.symm

/-- **Theorem 3C (Exact 2-Valued Proof of `OR-SPEC-SEY` for ALL 3-OUT-REGULAR ORIENTED Graphs!):**
ZERO 3-free assumption AND ZERO in-regularity needed! For EVERY 3-out-regular oriented graph
(3-cycles ALLOWED, arbitrary in-degrees!), setting `x u = 2` on `H_all := ⋃_{v : d⁺⁺(v) < 3} N⁺(v)`
and `x u = 3` outside yields `∑ v ∈ N⁺(u), x v ≤ d⁺⁺(u) * x u` for EVERY vertex `u : V`! -/
theorem or_spec_sey_oriented_r3 {A : V → V → Prop} [DecidableRel A]
    (hirrefl : ∀ a : V, ¬ A a a)
    (hasym : ∀ a b : V, A a b → ¬ A b a)
    (hout : ∀ v : V, (outN A v).card = 3) :
    ∃ x : V → ℝ, (∀ u : V, 0 < x u) ∧
      ∀ u : V, ∑ v ∈ outN A u, x v ≤ ((secOutN A u).card : ℝ) * x u := by
  classical
  let Sminus : Finset V := Finset.univ.filter (fun u => (secOutN A u).card < 3)
  let Hall : Finset V := Finset.univ.filter (fun y => ∃ u ∈ Sminus, A u y)
  have hdef_prop : ∀ u ∈ Sminus, (secOutN A u).card = 2 ∧
      ∀ y ∈ outN A u, 4 ≤ (secOutN A y).card ∧ ∃ z ∈ outN A u, A y z := by
    intro u hu
    have hlt : (secOutN A u).card < 3 := (Finset.mem_filter.mp hu).2
    have hmin : ∀ y ∈ outN A u, 1 ≤ (outN A y ∩ outN A u).card := by
      intro y hy
      have hbd := pointwise_sink_bound hasym hout (mem_outN.mp hy)
      omega
    have hc3 := three_vertex_c3_structure hirrefl hasym (outN A u) (hout u) hmin
    have hcard2 : (secOutN A u).card = 2 := by
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by rw [hout u]; norm_num : 0 < (outN A u).card)
      have hbd := pointwise_sink_bound hasym hout (mem_outN.mp hy₀)
      have h1 := (hc3 y₀ hy₀).1
      omega
    have hcomplete : ∀ y ∈ outN A u, ∀ p ∈ secOutN A u, A y p := by
      intro y hy p hp
      obtain ⟨hunion, hdisj⟩ := outN_split_of_mem_outN hasym (mem_outN.mp hy)
      have hc := congrArg Finset.card hunion
      rw [hout y, Finset.card_union_of_disjoint hdisj, (hc3 y hy).1] at hc
      have heq : outN A y ∩ secOutN A u = secOutN A u :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← heq] at hp
      exact mem_outN.mp (Finset.mem_inter.mp hp).1
    have hsink : ∃ p ∈ secOutN A u, (outN A p ∩ secOutN A u).card = 0 := by
      obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < (secOutN A u).card)
      by_cases h1 : (outN A p₁ ∩ secOutN A u).card = 0
      · exact ⟨p₁, hp₁, h1⟩
      · obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h1)
        simp only [Finset.mem_inter, mem_outN] at hp₂
        have hp21 : p₂ ≠ p₁ := fun h => hirrefl p₁ (h ▸ hp₂.1)
        have hpair : ({p₁, p₂} : Finset V) = secOutN A u := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hp₁
            · exact hp₂.2
          · rw [Finset.card_pair hp21.symm]; omega
        refine ⟨p₂, hp₂.2, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)⟩
        intro z hz
        simp only [Finset.mem_inter, mem_outN] at hz
        have hz2 := hz.2
        rw [← hpair] at hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with hz_p1 | hz_p2
        · exact hasym p₁ p₂ hp₂.1 (hz_p1 ▸ hz.1)
        · exact hirrefl p₂ (hz_p2 ▸ hz.1)
    have hbridge := outreg_sink_bridge hasym hout hcomplete hsink
    refine ⟨hcard2, fun y hy => ?_⟩
    have h1 := hbridge y hy
    have h2 := (hc3 y hy).2
    have hpos : 0 < (outN A y ∩ outN A u).card := by have := hmin y hy; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_inter, mem_outN] at hz
    exact ⟨by omega, z, mem_outN.mpr hz.2, hz.1⟩
  let x : V → ℝ := fun u => if u ∈ Hall then (2 : ℝ) else 3
  refine ⟨x, fun u => by dsimp [x]; split_ifs <;> norm_num, fun u => ?_⟩
  by_cases huM : u ∈ Sminus
  · have hu_not_Hall : u ∉ Hall := by
      intro huH
      obtain ⟨u₀, hu₀, hu₀u⟩ := (Finset.mem_filter.mp huH).2
      have hge4 := ((hdef_prop u₀ hu₀).2 u (mem_outN.mpr hu₀u)).1
      have hlt := (Finset.mem_filter.mp huM).2
      omega
    have hx_u : x u = 3 := by dsimp [x]; simp [hu_not_Hall]
    have h2 : (secOutN A u).card = 2 := (hdef_prop u huM).1
    have hall_v : ∀ v ∈ outN A u, x v = 2 := by
      intro v hv
      have hvH : v ∈ Hall := Finset.mem_filter.mpr ⟨Finset.mem_univ v, u, huM, mem_outN.mp hv⟩
      dsimp [x]; simp [hvH]
    rw [Finset.sum_congr rfl hall_v, Finset.sum_const, hout u, nsmul_eq_mul, h2, hx_u]
    norm_num
  · by_cases huH : u ∈ Hall
    · obtain ⟨u₀, hu₀, hu₀u⟩ := (Finset.mem_filter.mp huH).2
      obtain ⟨hge4, z, hzH, huz⟩ := (hdef_prop u₀ hu₀).2 u (mem_outN.mpr hu₀u)
      have hz_out : z ∈ outN A u := mem_outN.mpr huz
      have hz_Hall : z ∈ Hall := Finset.mem_filter.mpr ⟨Finset.mem_univ z, u₀, hu₀, mem_outN.mp hzH⟩
      have hx_u : x u = 2 := by dsimp [x]; simp [huH]
      have hx_z : x z = 2 := by dsimp [x]; simp [hz_Hall]
      have hx_le3 : ∀ v : V, x v ≤ 3 := fun v => by dsimp [x]; split_ifs <;> norm_num
      have hsum : ∑ v ∈ outN A u, x v ≤ 8 := by
        rw [← Finset.add_sum_erase _ _ hz_out, hx_z]
        have hrest : ∑ v ∈ (outN A u).erase z, x v ≤ 6 := by
          calc
            ∑ v ∈ (outN A u).erase z, x v ≤ ∑ _v ∈ (outN A u).erase z, (3 : ℝ) :=
              Finset.sum_le_sum (fun v _ => hx_le3 v)
            _ = (((outN A u).erase z).card : ℝ) * 3 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = 6 := by rw [Finset.card_erase_of_mem hz_out, hout u]; norm_num
        linarith
      have hge4' : (4 : ℝ) ≤ ((secOutN A u).card : ℝ) := by exact_mod_cast hge4
      rw [hx_u]; nlinarith
    · have hge3 : 3 ≤ (secOutN A u).card := by
        by_contra hlt
        exact huM (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩)
      have hx_u : x u = 3 := by dsimp [x]; simp [huH]
      have hx_le3 : ∀ v : V, x v ≤ 3 := fun v => by dsimp [x]; split_ifs <;> norm_num
      have hsum : ∑ v ∈ outN A u, x v ≤ 9 := by
        calc
          ∑ v ∈ outN A u, x v ≤ ∑ _v ∈ outN A u, (3 : ℝ) :=
            Finset.sum_le_sum (fun v _ => hx_le3 v)
          _ = ((outN A u).card : ℝ) * 3 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = 9 := by rw [hout u]; norm_num
      have hge3' : (3 : ℝ) ≤ ((secOutN A u).card : ℝ) := by exact_mod_cast hge3
      rw [hx_u]; nlinarith

omit [DecidableEq V] in
/-- **Theorem 3D (7-Line Master Implication: `OR-SPEC-SEY ⟹ μ_statᵀ B₂ w ≥ ρ` & `OutReg-S2CH₂`!):**
For ANY out-regular weighted digraph (`A w = ρ 1`, `ρ > 0`, `w > 0`) with stationary distribution
`μ ∈ Δ_V` (`(Aᵀ μ)_v * w_v = ρ * μ_v`), if `OR-SPEC-SEY` holds via a Collatz–Wielandt vector
`x > 0` (`∀ u, ∑ v, A u v * w v * x v ≤ b₂ u * x u`, where `b₂ u := w(N⁺⁺(u)) > 0`), then:
1. **Weighted Geometric-Mean Seymour:** `0 ≤ ∑ u, μ u * log (b₂ u / ρ)`, AND
2. **Stationary Second-Neighborhood Law:** `ρ ≤ ∑ u, μ u * b₂ u`!
Combined with `stationary_markov_At_boost` (`ρ ≤ μᵀ Aᵀ w`), this closes `OutReg-S2CH₂` and
therefore full `CH(3, ∀r)` (and at uniform `w = 1/n`, `r |V| ≤ ∑ d⁺⁺(u)`)! -/
theorem mu_B2_w_of_or_spec_sey
    {A : V → V → ℝ} (hAnn : ∀ u v : V, 0 ≤ A u v)
    {w μ b₂ x : V → ℝ} {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hw_pos : ∀ v : V, 0 < w v)
    (hμ0 : ∀ v : V, 0 ≤ μ v) (hμ1 : ∑ v : V, μ v = 1)
    (hb₂_pos : ∀ u : V, 0 < b₂ u)
    (hx_pos : ∀ u : V, 0 < x u)
    (hAw : ∀ u : V, ∑ v : V, A u v * w v = ρ)
    (hstat : ∀ v : V, (∑ u : V, μ u * A u v) * w v = ρ * μ v)
    (hspec : ∀ u : V, ∑ v : V, A u v * w v * x v ≤ b₂ u * x u) :
    0 ≤ ∑ u : V, μ u * Real.log (b₂ u / ρ) ∧ ρ ≤ ∑ u : V, μ u * b₂ u := by
  have hlog_ge : 0 ≤ ∑ u : V, μ u * Real.log (b₂ u / ρ) := by
    have hpt : ∀ u : V,
        ∑ v : V, (A u v * w v / ρ) * (Real.log (x v) - Real.log (x u)) ≤
          Real.log (b₂ u / ρ) := by
      intro u
      have hterm : ∀ v : V,
          (A u v * w v / ρ) * (1 + Real.log (x v) - Real.log (x u) - Real.log (b₂ u / ρ)) ≤
            (A u v * w v * x v) / (b₂ u * x u) := by
        intro v
        have hexp := Real.add_one_le_exp (Real.log (x v) - Real.log (x u) - Real.log (b₂ u / ρ))
        have hpos_br : 0 < b₂ u / ρ := div_pos (hb₂_pos u) hρ_pos
        rw [Real.exp_sub, Real.exp_sub, Real.exp_log (hx_pos v), Real.exp_log (hx_pos u),
          Real.exp_log hpos_br] at hexp
        have hcoeff : 0 ≤ A u v * w v / ρ :=
          div_nonneg (mul_nonneg (hAnn u v) (hw_pos v).le) hρ_pos.le
        have hmul := mul_le_mul_of_nonneg_left hexp hcoeff
        have heq : (A u v * w v / ρ) * (x v / x u / (b₂ u / ρ)) =
            (A u v * w v * x v) / (b₂ u * x u) := by
          have hρne : ρ ≠ 0 := hρ_pos.ne'
          have hxu : x u ≠ 0 := (hx_pos u).ne'
          have hbu : b₂ u ≠ 0 := (hb₂_pos u).ne'
          field_simp [hρne, hxu, hbu]
        linarith [hmul, heq]
      have hsum_le : ∑ v : V,
            (A u v * w v / ρ) * (1 + Real.log (x v) - Real.log (x u) - Real.log (b₂ u / ρ)) ≤
          ∑ v : V, (A u v * w v * x v) / (b₂ u * x u) :=
        Finset.sum_le_sum (fun v _ => hterm v)
      have hrhs_le : ∑ v : V, (A u v * w v * x v) / (b₂ u * x u) ≤ 1 := by
        rw [← Finset.sum_div, div_le_one (mul_pos (hb₂_pos u) (hx_pos u))]
        exact hspec u
      have hrow1 : ∑ v : V, A u v * w v / ρ = 1 := by
        rw [← Finset.sum_div, hAw u, div_self hρ_pos.ne']
      have hlhs_eq : ∑ v : V,
            (A u v * w v / ρ) * (1 + Real.log (x v) - Real.log (x u) - Real.log (b₂ u / ρ)) =
          1 - Real.log (b₂ u / ρ) +
            ∑ v : V, (A u v * w v / ρ) * (Real.log (x v) - Real.log (x u)) := by
        have h1 : ∀ v : V,
            (A u v * w v / ρ) * (1 + Real.log (x v) - Real.log (x u) - Real.log (b₂ u / ρ)) =
            (1 - Real.log (b₂ u / ρ)) * (A u v * w v / ρ) +
              (A u v * w v / ρ) * (Real.log (x v) - Real.log (x u)) := fun v => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hrow1, mul_one]
      linarith [hsum_le, hrhs_le, hlhs_eq]
    have hsum_mu : ∑ u : V, μ u * ∑ v : V, (A u v * w v / ρ) * (Real.log (x v) - Real.log (x u)) ≤
        ∑ u : V, μ u * Real.log (b₂ u / ρ) :=
      Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hpt u) (hμ0 u))
    have hzero : ∑ u : V, μ u * ∑ v : V, (A u v * w v / ρ) * (Real.log (x v) - Real.log (x u)) = 0 := by
      have hsplit : ∀ u : V,
          μ u * ∑ v : V, (A u v * w v / ρ) * (Real.log (x v) - Real.log (x u)) =
          (∑ v : V, μ u * (A u v * w v / ρ) * Real.log (x v)) -
          (∑ v : V, μ u * (A u v * w v / ρ) * Real.log (x u)) := by
        intro u
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      simp_rw [hsplit, Finset.sum_sub_distrib]
      have h1 : ∑ u : V, ∑ v : V, μ u * (A u v * w v / ρ) * Real.log (x v) =
          ∑ v : V, μ v * Real.log (x v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        have hre : ∀ u : V, μ u * (A u v * w v / ρ) * Real.log (x v) =
            (μ u * A u v) * (w v / ρ * Real.log (x v)) := fun u => by ring
        simp_rw [hre, ← Finset.sum_mul]
        have hρne : ρ ≠ 0 := hρ_pos.ne'
        calc
          (∑ u : V, μ u * A u v) * (w v / ρ * Real.log (x v))
              = ((∑ u : V, μ u * A u v) * w v) / ρ * Real.log (x v) := by ring
          _ = (ρ * μ v) / ρ * Real.log (x v) := by rw [hstat v]
          _ = μ v * Real.log (x v) := by field_simp [hρne]
      have h2 : ∑ u : V, ∑ v : V, μ u * (A u v * w v / ρ) * Real.log (x u) =
          ∑ u : V, μ u * Real.log (x u) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have hre : ∀ v : V, μ u * (A u v * w v / ρ) * Real.log (x u) =
            (μ u * Real.log (x u)) * (A u v * w v / ρ) := fun v => by ring
        simp_rw [hre, ← Finset.mul_sum, ← Finset.sum_div, hAw u, div_self hρ_pos.ne', mul_one]
      rw [h1, h2, sub_self]
    linarith [hsum_mu, hzero]
  refine ⟨hlog_ge, ?_⟩
  have hlin : ∑ u : V, μ u * Real.log (b₂ u / ρ) ≤ ∑ u : V, μ u * (b₂ u / ρ - 1) := by
    refine Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left ?_ (hμ0 u))
    have hpos_br : 0 < b₂ u / ρ := div_pos (hb₂_pos u) hρ_pos
    have hexp := Real.add_one_le_exp (Real.log (b₂ u / ρ))
    rw [Real.exp_log hpos_br] at hexp
    linarith
  have hre : ∑ u : V, μ u * (b₂ u / ρ - 1) = (∑ u : V, μ u * b₂ u) / ρ - 1 := by
    have h1 : ∀ u : V, μ u * (b₂ u / ρ - 1) = (μ u * b₂ u) / ρ - μ u := fun u => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_div, hμ1]
  have hge1 : 1 ≤ (∑ u : V, μ u * b₂ u) / ρ := by linarith [hlog_ge, hlin, hre]
  exact (one_le_div hρ_pos).mp hge1

/-! ### Part 4: All-`r` Global Discharging Master Theorem -/

/-- **Theorem 4A (All-`r` Global Fractional Discharging Master Criterion):**
Let `S₋ := {u : d⁺⁺(u) < r}` and `S₊ := {x : d⁺⁺(x) ≥ r}`. If every deficit vertex `u ∈ S₋`
satisfies the local charging inequality
  `(r - d⁺⁺(u) : ℝ) ≤ ∑ x ∈ N⁺(u) ∩ S₊, (d⁺⁺(x) - r : ℝ) / |N⁻(x) ∩ S₋|`,
then `r * |V| ≤ ∑ v, d⁺⁺(v)`! -/
theorem discharging_master_all_r {A : V → V → Prop} [DecidableRel A] (r : ℕ)
    (hcharge :
      let Sminus := Finset.univ.filter (fun u : V => (secOutN A u).card < r)
      let Sge := Finset.univ.filter (fun x : V => r ≤ (secOutN A x).card)
      ∀ u ∈ Sminus,
        ((r : ℝ) - ((secOutN A u).card : ℝ)) ≤
          ∑ x ∈ outN A u ∩ Sge,
            (((secOutN A x).card : ℝ) - (r : ℝ)) / ((inN A x ∩ Sminus).card : ℝ)) :
    r * Fintype.card V ≤ ∑ u : V, (secOutN A u).card := by
  let Sminus := Finset.univ.filter (fun u : V => (secOutN A u).card < r)
  let Sge := Finset.univ.filter (fun x : V => r ≤ (secOutN A x).card)
  have hdef_le : ∑ u ∈ Sminus, ((r : ℝ) - ((secOutN A u).card : ℝ)) ≤
      ∑ x ∈ Sge, (((secOutN A x).card : ℝ) - (r : ℝ)) := by
    have h1 := Finset.sum_le_sum (fun u hu => hcharge u hu)
    have hswap :
        ∑ u ∈ Sminus, ∑ x ∈ outN A u ∩ Sge,
          (((secOutN A x).card : ℝ) - (r : ℝ)) / ((inN A x ∩ Sminus).card : ℝ) =
        ∑ x ∈ Sge, ((inN A x ∩ Sminus).card : ℝ) *
          ((((secOutN A x).card : ℝ) - (r : ℝ)) / ((inN A x ∩ Sminus).card : ℝ)) := by
      have hL : ∀ u ∈ Sminus,
          ∑ x ∈ outN A u ∩ Sge,
            (((secOutN A x).card : ℝ) - (r : ℝ)) / ((inN A x ∩ Sminus).card : ℝ) =
          ∑ x ∈ Sge, if A u x then
            (((secOutN A x).card : ℝ) - (r : ℝ)) / ((inN A x ∩ Sminus).card : ℝ) else 0 := by
        intro u _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp [mem_outN, and_comm]
      rw [Finset.sum_congr rfl hL, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hfilt : Sminus.filter (fun u => A u x) = inN A x ∩ Sminus := by
        ext u; simp [mem_inN, and_comm]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ Sge, ((inN A x ∩ Sminus).card : ℝ) *
          ((((secOutN A x).card : ℝ) - (r : ℝ)) / ((inN A x ∩ Sminus).card : ℝ)) ≤
        ∑ x ∈ Sge, (((secOutN A x).card : ℝ) - (r : ℝ)) := by
      refine Finset.sum_le_sum (fun x hx => ?_)
      by_cases hm : (inN A x ∩ Sminus).card = 0
      · rw [hm]; simp; exact (Finset.mem_filter.mp hx).2
      · have hne : ((inN A x ∩ Sminus).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        rw [mul_div_cancel₀ _ hne]
    exact h1.trans (hswap.le.trans h2)
  have hpart : Sminus ∪ Sge = Finset.univ ∧ Disjoint Sminus Sge := by
    constructor
    · ext u; simp only [Sminus, Sge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp hu1).2
      have h2 := (Finset.mem_filter.mp hu2).2
      omega
  have hsum_all : (r : ℝ) * (Fintype.card V : ℝ) ≤ ∑ u : V, ((secOutN A u).card : ℝ) := by
    have hsplit_r : ∑ u : V, (r : ℝ) = (∑ u ∈ Sminus, (r : ℝ)) + (∑ x ∈ Sge, (r : ℝ)) := by
      rw [← Finset.sum_union hpart.2, hpart.1]
    have hsplit_d : ∑ u : V, ((secOutN A u).card : ℝ) =
        (∑ u ∈ Sminus, ((secOutN A u).card : ℝ)) + (∑ x ∈ Sge, ((secOutN A x).card : ℝ)) := by
      rw [← Finset.sum_union hpart.2, hpart.1]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hdef_le
    have hcard_r : ∑ _u : V, (r : ℝ) = (r : ℝ) * (Fintype.card V : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    linarith [hdef_le, hsplit_r, hsplit_d, hcard_r]
  exact_mod_cast (by
    push_cast
    exact hsum_all : ((r * Fintype.card V : ℕ) : ℝ) ≤ ((∑ u : V, (secOutN A u).card : ℕ) : ℝ))

/-! ### Part 5: Regular `CH(4, r)` Bridge & Unconditional `r ≤ 4` Closure -/

/-- **Theorem 5A (Regular `CH(4, r)` from Average Second Neighborhood, ALL `r`):**
For ANY `r`-diregular **4-free** digraph (`no 1-, 2-, 3-, or 4-cycles`) on a nonempty vertex set
`V`, if `r * |V| ≤ ∑ u, d⁺⁺(u)`, then `4 * r + 1 ≤ |V|`! -/
theorem regular_CH4_of_avg_second_nbhd [Nonempty V] {A : V → V → Prop} [DecidableRel A]
    (hirrefl : ∀ a : V, ¬ A a a)
    (hasym : ∀ a b : V, A a b → ¬ A b a)
    (htri : ∀ a b c : V, A a b → A b c → ¬ A c a)
    (hquad : ∀ a b c d : V, A a b → A b c → A c d → ¬ A d a)
    {r : ℕ} (hout : ∀ v : V, (outN A v).card = r) (hin : ∀ v : V, (inN A v).card = r)
    (havg : r * Fintype.card V ≤ ∑ u : V, (secOutN A u).card) :
    4 * r + 1 ≤ Fintype.card V := by
  -- ∑ d⁻⁻(u) = ∑ d⁺⁺(u) by double counting pairs (u, z) with z ∈ secOutN u ↔ u ∈ secInN z!
  have hsec_eq : ∑ u : V, (secInN A u).card = ∑ u : V, (secOutN A u).card := by
    have hL : ∀ u : V, (secInN A u).card =
        ∑ z : V, if z ≠ u ∧ ¬ A z u ∧ ∃ y : V, A z y ∧ A y u then 1 else 0 := by
      intro u; dsimp [secInN]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hR : ∀ z : V, (secOutN A z).card =
        ∑ u : V, if u ≠ z ∧ ¬ A z u ∧ ∃ y : V, A z y ∧ A y u then 1 else 0 := by
      intro z; dsimp [secOutN]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp_rw [hL, hR]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun u _ => ?_))
    by_cases h : z = u
    · subst h; simp
    · simp [h, Ne.symm h]
  -- Hence ∃ v with 2 r ≤ d⁺⁺(v) + d⁻⁻(v)!
  have hex : ∃ v : V, 2 * r ≤ (secOutN A v).card + (secInN A v).card := by
    by_contra hno
    push Not at hno
    have hlt : ∑ v : V, ((secOutN A v).card + (secInN A v).card) <
        ∑ _v : V, (2 * r) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hno v)
    rw [Finset.sum_add_distrib, hsec_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    have hcomm : Fintype.card V * (2 * r) = 2 * (r * Fintype.card V) := by ring
    omega
  obtain ⟨v, hv⟩ := hex
  -- In a 4-free digraph, {v}, outN v, inN v, secOutN v, secInN v are PAIRWISE DISJOINT!
  let S0 : Finset V := {v}
  let S1 := outN A v
  let S2 := inN A v
  let S3 := secOutN A v
  let S4 := secInN A v
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_singleton_left]; exact fun h => hirrefl v (mem_outN.mp h)
  have hd02 : Disjoint S0 S2 := by
    rw [Finset.disjoint_singleton_left]; exact fun h => hirrefl v (mem_inN.mp h)
  have hd03 : Disjoint S0 S3 := by
    rw [Finset.disjoint_singleton_left]; exact fun h => (mem_secOutN.mp h).1 rfl
  have hd04 : Disjoint S0 S4 := by
    rw [Finset.disjoint_singleton_left]; exact fun h => (mem_secInN.mp h).1 rfl
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact hasym v z (mem_outN.mp hz1) (mem_inN.mp hz2)
  have hd13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]; intro z hz1 hz3
    exact (mem_secOutN.mp hz3).2.1 (mem_outN.mp hz1)
  have hd14 : Disjoint S1 S4 := by
    rw [Finset.disjoint_left]; intro z hz1 hz4
    obtain ⟨_, _, y, hzy, hyv⟩ := mem_secInN.mp hz4
    exact htri v z y (mem_outN.mp hz1) hzy hyv
  have hd23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro z hz2 hz3
    obtain ⟨_, _, y, hvy, hyz⟩ := mem_secOutN.mp hz3
    exact htri v y z hvy hyz (mem_inN.mp hz2)
  have hd24 : Disjoint S2 S4 := by
    rw [Finset.disjoint_left]; intro z hz2 hz4
    exact (mem_secInN.mp hz4).2.1 (mem_inN.mp hz2)
  have hd34 : Disjoint S3 S4 := by
    rw [Finset.disjoint_left]; intro z hz3 hz4
    obtain ⟨_, _, y1, hvy1, hy1z⟩ := mem_secOutN.mp hz3
    obtain ⟨_, _, y2, hzy2, hy2v⟩ := mem_secInN.mp hz4
    exact hquad v y1 z y2 hvy1 hy1z hzy2 hy2v
  have hc1 : (S0 ∪ S1).card = 1 + r := by
    rw [Finset.card_union_of_disjoint hd01, Finset.card_singleton, hout v]
  have hc2 : ((S0 ∪ S1) ∪ S2).card = 1 + r + r := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩), hc1, hin v]
  have hc3 : (((S0 ∪ S1) ∪ S2) ∪ S3).card = 1 + r + r + S3.card := by
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩), hc2]
  have hc4 : ((((S0 ∪ S1) ∪ S2) ∪ S3) ∪ S4).card = 1 + r + r + S3.card + S4.card := by
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd04, hd14⟩, hd24⟩,
          hd34⟩), hc3]
  have hle : ((((S0 ∪ S1) ∪ S2) ∪ S3) ∪ S4).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  dsimp [S0, S1, S2, S3, S4] at hc4 hle
  omega

/-- **Theorem 5B (Unconditional Regular `CH(4, r)` for ALL `r ≤ 4`):**
Every `r`-diregular 4-free digraph with `r ≤ 4` has at least `4 * r + 1` vertices! -/
theorem regular_CH4_r_le_4 [Nonempty V] {A : V → V → Prop} [DecidableRel A]
    (hirrefl : ∀ a : V, ¬ A a a)
    (hasym : ∀ a b : V, A a b → ¬ A b a)
    (htri : ∀ a b c : V, A a b → A b c → ¬ A c a)
    (hquad : ∀ a b c d : V, A a b → A b c → A c d → ¬ A d a)
    {r : ℕ} (hr : r ≤ 4) (hout : ∀ v : V, (outN A v).card = r) (hin : ∀ v : V, (inN A v).card = r) :
    4 * r + 1 ≤ Fintype.card V := by
  apply regular_CH4_of_avg_second_nbhd hirrefl hasym htri hquad hout hin
  by_cases h3 : r ≤ 3
  · exact (avg_second_nbhd_r_le_3 hirrefl hasym htri h3 hout).2
  · have h4 : r = 4 := by omega
    subst h4
    exact avg_second_nbhd_r4 hirrefl hasym htri hout hin

end DigraphDefs

end LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd

/-! ### Part 6: Strict Axiom Guards -/

/--
info: 'LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.pointwise_sink_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.pointwise_sink_bound

/--
info: 'LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.avg_second_nbhd_r_le_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.avg_second_nbhd_r_le_3

/--
info: 'LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.clean_bridge_surplus_all_r' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.clean_bridge_surplus_all_r

/--
info: 'LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.avg_second_nbhd_r4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.avg_second_nbhd_r4

/--
info: 'LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.or_spec_sey_r4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.or_spec_sey_r4

/--
info: 'LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.or_spec_sey_oriented_r3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.or_spec_sey_oriented_r3

/--
info: 'LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.mu_B2_w_of_or_spec_sey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.mu_B2_w_of_or_spec_sey

/--
info: 'LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.discharging_master_all_r' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.discharging_master_all_r

/--
info: 'LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.regular_CH4_of_avg_second_nbhd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.regular_CH4_of_avg_second_nbhd

/--
info: 'LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.regular_CH4_r_le_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd.regular_CH4_r_le_4
