import LeanCH.CompromiseSurplus

/-!
# Sharp degree transport (compromise lane, degree eleven, 1 Dec 2026)

`CH.CompromiseSurplus.transport` asks every vertex `v` of in-degree above `R` to collect
`R * (in v - R)` units of deficit from its heads.  Here `R - 1` units per unit of excess suffice,
for every `R ≥ 2`, as soon as the compromise fails at the roots
(`|N⁺⁺(v)| + in(v) ≤ 2R - 1` whenever `in(v) > R`).

Proof.  Summing the payment over the roots `H` and counting each deficient vertex `a` once per
root pointing to it gives `(R-1) Σ excess ≤ Σ_a (R - in a) |N⁻(a) ∩ H| ≤ (R-1) Σ deficit`, and the
two totals agree (out-regularity).  So every deficient vertex has in-degree `R - 1` and only roots
as in-neighbours.  A root `y` then has at least `R - 1` deficient heads; a deficient head `b` of
`y` has at least two heads among the heads of `y` (because `|N⁺⁺(y)| ≤ R - 2`), so one of them,
`x`, is deficient, and `b` is a non-root in-neighbour of `x`.  Contradiction.

Everything is stated for free `R`.
-/

open Finset CH.CompromiseSeven CH.CompromiseTransport

namespace CH.CompromiseEleven

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

/-- Under the payment law with `R - 1` units per unit of excess, every deficient vertex has
in-degree `R - 1` and only roots as in-neighbours. -/
theorem deficient_rigid (R : ℕ) (hR : 1 ≤ R)
    (regular : ∀ v, (outN adj v).card = R)
    (heads : ∀ v, R < (inN adj v).card →
      (R - 1) * ((inN adj v).card - R) ≤ ∑ a ∈ outN adj v, (R - (inN adj a).card))
    (a : V) (ha : (inN adj a).card < R) :
    (inN adj a).card + 1 = R ∧
      ∀ b, adj b a → R < (inN adj b).card := by
  classical
  let H := univ.filter (fun v => R < (inN adj v).card)
  have memH (v : V) : v ∈ H ↔ R < (inN adj v).card := by simp [H]
  have rootSum : ∑ v ∈ H, (R - 1) * ((inN adj v).card - R) ≤
      ∑ v ∈ H, ∑ a ∈ outN adj v, (R - (inN adj a).card) :=
    sum_le_sum (fun v hv => heads v ((memH v).mp hv))
  rw [weighted_count adj H (fun a => R - (inN adj a).card)] at rootSum
  have outside : ∑ v ∈ H, (R - 1) * ((inN adj v).card - R) =
      ∑ v, (R - 1) * ((inN adj v).card - R) := by
    apply sum_subset (subset_univ H)
    intro v _ hv
    have hn : ¬ R < (inN adj v).card := fun h => hv ((memH v).mpr h)
    have hz : (inN adj v).card - R = 0 := by omega
    simp [hz]
  rw [outside, ← mul_sum, ← CH.CompromiseSurplus.balance adj R regular, mul_sum] at rootSum
  have point (x : V) : (R - (inN adj x).card) * (inN adj x ∩ H).card ≤
      (R - 1) * (R - (inN adj x).card) := by
    by_cases h : (inN adj x).card < R
    · have hc : (inN adj x ∩ H).card ≤ (inN adj x).card := card_le_card inter_subset_left
      rw [Nat.mul_comm (R - 1)]
      exact Nat.mul_le_mul_left _ (by omega)
    · have hz : R - (inN adj x).card = 0 := by omega
      simp [hz]
  have total := le_antisymm (sum_le_sum (fun x (_ : x ∈ univ) => point x)) rootSum
  have equal := (sum_eq_sum_iff_of_le (fun x (_ : x ∈ univ) => point x)).mp total a (mem_univ a)
  have hc : (inN adj a ∩ H).card ≤ (inN adj a).card := card_le_card inter_subset_left
  have pos : 0 < R - (inN adj a).card := by omega
  have cardEq : (inN adj a ∩ H).card = R - 1 := by
    rw [Nat.mul_comm (R - 1)] at equal
    exact Nat.eq_of_mul_eq_mul_left pos equal
  refine ⟨by omega, ?_⟩
  intro b hb
  have same : inN adj a ∩ H = inN adj a :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  have member : b ∈ inN adj a ∩ H := by
    rw [same]; exact (mem_inN adj a b).mpr hb
  exact (memH b).mp (mem_inter.mp member).2

/-- **Sharp transport.**  Payment `R - 1` per unit of excess at every root forces
out-in balance, when the compromise fails at the roots. -/
theorem transport_sharp (R : ℕ) (hR : 2 ≤ R)
    (noDigon : ∀ u v, adj u v → ¬ adj v u)
    (regular : ∀ v, (outN adj v).card = R)
    (tight : ∀ v, R < (inN adj v).card →
      (second adj v).card + (inN adj v).card ≤ 2 * R - 1)
    (heads : ∀ v, R < (inN adj v).card →
      (R - 1) * ((inN adj v).card - R) ≤ ∑ a ∈ outN adj v, (R - (inN adj a).card)) :
    ∀ v, (inN adj v).card = R := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨v0, hv0⟩ := hne
  have bal := CH.CompromiseSurplus.balance adj R regular
  obtain ⟨y, hy⟩ : ∃ y, R < (inN adj y).card := by
    by_contra none
    push Not at none
    have z1 : ∑ v, ((inN adj v).card - R) = 0 :=
      sum_eq_zero (fun v _ => by have := none v; omega)
    rw [← bal] at z1
    have h1 := (sum_eq_zero_iff.mp z1) v0 (mem_univ _)
    have h2 := none v0
    omega
  let L := (outN adj y).filter (fun a => (inN adj a).card < R)
  have sumEq : ∑ a ∈ outN adj y, (R - (inN adj a).card) = L.card := by
    rw [card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases h : (inN adj a).card < R
    · have := (deficient_rigid adj R (by omega) regular heads a h).1
      rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; omega
  have Lbig : R - 1 ≤ L.card := by
    have h1 := heads y hy
    have h2 : R - 1 ≤ (R - 1) * ((inN adj y).card - R) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have Lsub : L ⊆ outN adj y := filter_subset _ _
  have restSmall : (outN adj y \ L).card ≤ 1 := by
    rw [card_sdiff_of_subset Lsub, regular y]; omega
  obtain ⟨b, hb⟩ : L.Nonempty := card_pos.mp (by omega)
  have hbOut : b ∈ outN adj y := Lsub hb
  have hbLow : (inN adj b).card < R := (mem_filter.mp hb).2
  have secSmall : (second adj y).card ≤ R - 2 := by have := tight y hy; omega
  have two : 2 ≤ (outN adj b ∩ outN adj y).card := by
    have sub := heads_two_steps adj noDigon hbOut
    have count := degree_bound (outN adj b) (outN adj y) (second adj y) sub
    rw [regular b] at count
    omega
  obtain ⟨x, hx⟩ : (outN adj b ∩ L).Nonempty := by
    have sub : outN adj b ∩ outN adj y ⊆ (outN adj b ∩ L) ∪ (outN adj y \ L) := by
      intro x hx
      by_cases h : x ∈ L
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, h⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hx).2, h⟩)
    have c1 := card_le_card sub
    have c2 := card_union_le (outN adj b ∩ L) (outN adj y \ L)
    exact card_pos.mp (by omega)
  have hxLow : (inN adj x).card < R := (mem_filter.mp (mem_inter.mp hx).2).2
  have bx : adj b x := (mem_outN adj b x).mp (mem_inter.mp hx).1
  have bRoot := (deficient_rigid adj R (by omega) regular heads x hxLow).2 b bx
  omega

end CH.CompromiseEleven

#print axioms CH.CompromiseEleven.deficient_rigid
#print axioms CH.CompromiseEleven.transport_sharp
