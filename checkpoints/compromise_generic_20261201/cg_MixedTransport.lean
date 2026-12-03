import LeanCH.CompromiseSurplus

/-!
# Mixed transport (compromise_generic_20261201)

Generic in the out-degree `R`. `CH.CompromiseSurplus.transport` lets a vertex with in-degree
above `R` be paid only by the deficits `R - in(a)` of its heads. Here it may also be paid by the
deficits of its in-neighbours, with fixed weights `p ≥ 1` (heads) and `q` (in-neighbours):

  `(p + q) * R * (in v - R) ≤ p * Σ_{a ∈ N⁺ v} (R - in a) + q * Σ_{x ∈ N⁻ v} (R - in x)`.

Each deficient vertex is an in-neighbour of exactly `R` vertices (its heads) and a head of at most
`R - 1` vertices, so the in-neighbour part has capacity exactly `R` per unit of deficit and the
head part strictly less: the total capacity is short of the total demand unless every in-degree
is `R`. With `q = 0` this is `transport`.

`mixed_transport_second` adds a third payer, the second in-neighbours (vertices `w` with `v` in
`N⁺⁺ w`), with weight `m ≤ p`; its capacity uses compromise failure at the payer,
`|N⁺⁺ w| + in w ≤ 2R - 1`, i.e. `|N⁺⁺ w| ≤ R - 1 + (R - in w)` when `in w < R`.
-/

open Finset CH.CompromiseSeven CH.CompromiseTransport

namespace CH.CompromiseGeneric

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

omit [DecidableEq V] in
/-- Double counting along in-neighbourhoods: every vertex is an in-neighbour of its heads. -/
theorem in_weighted_count (f : V → ℕ) :
    ∑ v, ∑ x ∈ inN adj v, f x = ∑ x, f x * (outN adj x).card := by
  have hin (v : V) : ∑ x ∈ inN adj v, f x = ∑ x, if adj x v then f x else 0 := by
    have h : inN adj v = univ.filter (adj · v) := by ext; simp
    rw [h, sum_filter]
  have hout (x : V) : f x * (outN adj x).card = ∑ v, if adj x v then f x else 0 := by
    have h : outN adj x = univ.filter (adj x ·) := by ext; simp
    rw [h, card_eq_sum_ones, mul_sum, sum_filter]
    simp
  simp_rw [hin, hout]
  exact sum_comm

/-- Double counting along second neighbourhoods. -/
theorem second_weighted_count (f : V → ℕ) :
    ∑ v, ∑ w ∈ univ.filter (fun w => v ∈ second adj w), f w =
      ∑ w, f w * (second adj w).card := by
  have hl (v : V) : ∑ w ∈ univ.filter (fun w => v ∈ second adj w), f w =
      ∑ w, if v ∈ second adj w then f w else 0 := by
    rw [sum_filter]
  have hr (w : V) : f w * (second adj w).card = ∑ v, if v ∈ second adj w then f w else 0 := by
    have h : second adj w = univ.filter (· ∈ second adj w) := by ext; simp
    rw [h, card_eq_sum_ones, mul_sum, sum_filter]
    simp
  simp_rw [hl, hr]
  exact sum_comm

omit [DecidableEq V] in
/-- Deficit times in-degree is at most deficit times `R - 1`. -/
theorem deficit_mul_in_le (R : ℕ) (a : V) :
    (R - (inN adj a).card) * (inN adj a).card ≤ (R - (inN adj a).card) * (R - 1) := by
  by_cases hh : (inN adj a).card < R
  · exact Nat.mul_le_mul_left _ (by omega)
  · have he : R - (inN adj a).card = 0 := by omega
    simp [he]

omit [DecidableEq V] in
/-- From zero total surplus, every in-degree equals `R`. -/
theorem regular_of_zero_surplus (R : ℕ) (regular : ∀ v, (outN adj v).card = R)
    (hz : (∑ v, ((inN adj v).card - R)) = 0) : ∀ v, (inN adj v).card = R := by
  classical
  have cap (v : V) : (inN adj v).card ≤ R := by
    have hh := single_le_sum (s := (univ : Finset V))
      (f := fun a => (inN adj a).card - R) (fun _ _ => Nat.zero_le _) (mem_univ v)
    omega
  intro v
  have hsum : ∑ a, (inN adj a).card = ∑ _a : V, R := by
    simp [total_indegree adj R regular]
  exact (sum_eq_sum_iff_of_le (fun a _ => cap a)).mp hsum v (mem_univ _)

/-- **Mixed transport.** Fixed weights `p ≥ 1` on the heads and `q` on the in-neighbours. -/
theorem mixed_transport (R p q : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p)
    (regular : ∀ v, (outN adj v).card = R)
    (pay : ∀ v, R < (inN adj v).card →
      (p + q) * (R * ((inN adj v).card - R)) ≤
        p * ∑ a ∈ outN adj v, (R - (inN adj a).card) +
          q * ∑ x ∈ inN adj v, (R - (inN adj x).card)) :
    ∀ v, (inN adj v).card = R := by
  classical
  set E := ∑ v, ((inN adj v).card - R) with hE
  have row (v : V) : (p + q) * (R * ((inN adj v).card - R)) ≤
      p * ∑ a ∈ outN adj v, (R - (inN adj a).card) +
        q * ∑ x ∈ inN adj v, (R - (inN adj x).card) := by
    by_cases hh : R < (inN adj v).card
    · exact pay v hh
    · have he : (inN adj v).card - R = 0 := by omega
      simp [he]
  have hs := sum_le_sum (s := (univ : Finset V)) (fun v _ => row v)
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  have hheads := weighted_count adj univ (fun v => R - (inN adj v).card)
  simp only [inter_univ] at hheads
  have hins := in_weighted_count adj (fun v => R - (inN adj v).card)
  simp only [regular] at hins
  rw [hheads, hins] at hs
  have hpt := sum_le_sum (s := (univ : Finset V)) (fun a _ => deficit_mul_in_le adj R a)
  rw [← sum_mul] at hpt
  have hbal := CH.CompromiseSurplus.balance adj R regular
  rw [← sum_mul, hbal] at hs
  rw [hbal] at hpt
  -- hs : (p+q) * (R * E) ≤ p * Σ def*in + q * (E * R);  hpt : Σ def*in ≤ E * (R - 1)
  have key : (p + q) * (R * E) ≤ p * (E * (R - 1)) + q * (E * R) :=
    hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_left p hpt) _)
  have hz : E = 0 := by
    have h1 : p * (R * E) ≤ p * (E * (R - 1)) := by
      have : (p + q) * (R * E) = p * (R * E) + q * (E * R) := by ring
      omega
    have h2 : R * E ≤ E * (R - 1) := Nat.le_of_mul_le_mul_left h1 (by omega)
    have h3 : E * (R - 1) + E = E * R := by
      have := Nat.sub_add_cancel hR
      calc E * (R - 1) + E = E * (R - 1 + 1) := by ring
        _ = E * R := by rw [this]
    nlinarith
  exact regular_of_zero_surplus adj R regular hz

/-- **Mixed transport with second in-neighbours.** Weights `p ≥ 1` (heads), `m ≤ p` (second
in-neighbours: `w` with `v ∈ N⁺⁺ w`) and `q` (in-neighbours). The capacity of the second
in-neighbour part uses compromise failure at every vertex. -/
theorem mixed_transport_second (R p m q : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p) (hmp : m ≤ p)
    (regular : ∀ v, (outN adj v).card = R)
    (fail : ∀ w, (second adj w).card + (inN adj w).card + 1 ≤ 2 * R)
    (pay : ∀ v, R < (inN adj v).card →
      (p + m + q) * (R * ((inN adj v).card - R)) ≤
        p * ∑ a ∈ outN adj v, (R - (inN adj a).card) +
          m * ∑ w ∈ univ.filter (fun w => v ∈ second adj w), (R - (inN adj w).card) +
          q * ∑ x ∈ inN adj v, (R - (inN adj x).card)) :
    ∀ v, (inN adj v).card = R := by
  classical
  set E := ∑ v, ((inN adj v).card - R) with hE
  have row (v : V) : (p + m + q) * (R * ((inN adj v).card - R)) ≤
      p * ∑ a ∈ outN adj v, (R - (inN adj a).card) +
        m * ∑ w ∈ univ.filter (fun w => v ∈ second adj w), (R - (inN adj w).card) +
        q * ∑ x ∈ inN adj v, (R - (inN adj x).card) := by
    by_cases hh : R < (inN adj v).card
    · exact pay v hh
    · have he : (inN adj v).card - R = 0 := by omega
      simp [he]
  have hs := sum_le_sum (s := (univ : Finset V)) (fun v _ => row v)
  simp only [sum_add_distrib, ← mul_sum] at hs
  have hheads := weighted_count adj univ (fun v => R - (inN adj v).card)
  simp only [inter_univ] at hheads
  have hins := in_weighted_count adj (fun v => R - (inN adj v).card)
  simp only [regular] at hins
  have hsec := second_weighted_count adj (fun v => R - (inN adj v).card)
  rw [hheads, hins, hsec] at hs
  -- pointwise: p*def*in + m*def*|N++| ≤ (p+m)*def*R - m*def  (as an inequality with the m*def moved)
  have point (a : V) :
      p * ((R - (inN adj a).card) * (inN adj a).card) +
        m * ((R - (inN adj a).card) * (second adj a).card) + m * (R - (inN adj a).card) ≤
        (p + m) * ((R - (inN adj a).card) * R) := by
    by_cases hh : (inN adj a).card < R
    · have hf := fail a
      set t := (inN adj a).card
      set D := R - t with hD
      have hsec : (second adj a).card + 1 ≤ R + D := by omega
      have htR : t + D = R := by omega
      -- p*D*t + m*D*|N++| + m*D ≤ p*D*t + m*D*(R + D) ... need ≤ (p+m)*D*R
      have e1 : m * (D * (second adj a).card) + m * D ≤ m * (D * (R + D)) := by
        have := Nat.mul_le_mul_left (m * D) hsec
        nlinarith
      have e2 : p * (D * t) + m * (D * (R + D)) ≤ (p + m) * (D * R) := by
        -- p*D*t + m*D*R + m*D*D ≤ p*D*R + m*D*R  ⟸  m*D*D ≤ p*D*(R - t) = p*D*D
        have hDD : m * (D * D) ≤ p * (D * D) := Nat.mul_le_mul_right _ hmp
        have : p * (D * t) + p * (D * D) = p * (D * R) := by
          rw [← htR]; ring
        nlinarith
      nlinarith
    · have he : R - (inN adj a).card = 0 := by omega
      simp [he]
  have hpt := sum_le_sum (s := (univ : Finset V)) (fun a _ => point a)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at hpt
  have hpt2 := sum_le_sum (s := (univ : Finset V)) (fun a _ => deficit_mul_in_le adj R a)
  rw [← sum_mul] at hpt2
  have hbal := CH.CompromiseSurplus.balance adj R regular
  rw [← sum_mul, hbal] at hs
  rw [hbal] at hpt hpt2
  generalize S1 : ∑ x, (R - (inN adj x).card) * (inN adj x).card = s1 at hs hpt hpt2
  generalize S2 : ∑ w, (R - (inN adj w).card) * (second adj w).card = s2 at hs hpt
  generalize EE : ∑ v, ((inN adj v).card - R) = e at hs hpt hpt2
  have key : e * (R - 1) + e = e * R := by
    conv_rhs => rw [← Nat.sub_add_cancel hR]
    ring
  have hpt3 : s1 + e ≤ e * R := by omega
  have hz : e = 0 := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      have h1 := Nat.mul_le_mul_left p hpt3
      nlinarith
    · nlinarith
  exact regular_of_zero_surplus adj R regular (EE.trans hz)

end CH.CompromiseGeneric

/-- info: 'CH.CompromiseGeneric.mixed_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.mixed_transport
/-- info: 'CH.CompromiseGeneric.mixed_transport_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.mixed_transport_second
