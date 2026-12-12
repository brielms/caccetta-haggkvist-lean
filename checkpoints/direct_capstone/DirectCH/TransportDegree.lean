import checkpoints.direct_capstone.DirectCH.TransportBand

/-! # From expansion of opposite arcs to the literal cycle bound -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q t : ℕ}
    {u v : V → ℝ}

/-- For each separation, all sets of arcs have enough distinct partners.
The quantifier over supersets T lets the proof use complementary cuts. -/
def ArcExpansion (D : V → V → Prop) [DecidableRel D] (q : ℕ) (r : ℝ) : Prop :=
  ∀ t ∈ positions q, ∀ S ⊆ arrows D, ∀ T ⊆ arrows D,
    (∀ e ∈ S, ∀ z ∈ arrows D, partners D q t e z → z ∈ T) →
      r * (S.card : ℝ) ≤ T.card

variable {s d : ℝ}

omit [DecidableEq V] in
lemma ArcExpansion.unit (h : ArcExpansion D q s) (ht : t ∈ positions q) :
    Covers (partners D q t) (arrows D) (arrows D) (request (fun _ => 1) (fun _ => 1))
      (request (fun _ => 1) (fun _ => 1)) s := by
  intro S sub T sub' cap
  simpa [request] using h t ht S sub T sub' cap

omit [DecidableEq V] in
lemma ArcExpansion.reverse (h : ArcExpansion D q s) (ht : t ∈ positions q) :
    Covers (flip (partners D q t)) (arrows D) (arrows D) (request (fun _ => 1) (fun _ => 1))
      (request (fun _ => 1) (fun _ => 1)) s := by
  have a := positions_mem.mp ht
  have b := h.unit (positions_mem.mpr (show 1 ≤ q - 1 - t ∧ q - 1 - t ≤ q - 2 by omega))
  intro S sub T sub' cap
  apply b S sub T sub'
  intro e es z zs step
  have eq : q - 1 - (q - 1 - t) = t := by omega
  unfold partners at step
  rw [eq] at step
  exact cap e es z zs step.symm

theorem ArcExpansion.density (h : ArcExpansion D q (s ^ 2))
    (hf : IsQFree D q) (hq : 3 ≤ q) (cp : (1 + s ^ 2) * d ≤ 2 * s) :
    (2 + (q - 2 : ℝ) * d) * (∑ i, ((outN D i).card : ℝ)) ≤
      (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) := by
  let u : V → ℝ := fun _ => 1
  have nn : ∀ e : V × V, 0 ≤ request u u e := fun _ => mul_nonneg zero_le_one zero_le_one
  have pay (t) (ht : t ∈ positions q) :
      Earns D q t u u (d * (pairMass u (arrows D) + pairMass u (arrows D))) :=
    Pays.of_covers (h.unit ht) (h.reverse ht) nn nn cp
  have b := earnings_bound hf (u := u) (v := u) (fun _ => one_pos) (fun _ => one_pos)
    (d := fun _ => d * (pairMass u (arrows D) + pairMass u (arrows D))) pay
  have free : IsQFree D 3 := fun k p l => hf k p (l.trans hq)
  rw [sum_const, positions_card, nsmul_eq_mul, gap_mass free, arc_rows, distinctMass] at b
  simp only [u, sum_const, nsmul_eq_mul, mul_one, one_mul, card_univ,
    Nat.cast_sub (show 2 ≤ q by omega), Nat.cast_ofNat] at b
  linarith only [b]

theorem ArcExpansion.order [Nonempty V] (h : ArcExpansion D q (s ^ 2))
    (hf : IsQFree D q) (hq : 3 ≤ q) {r : ℕ} (deg : ∀ i, r ≤ (outN D i).card)
    (hs : 0 ≤ s) :
    1 + (2 + (q - 2 : ℝ) * (2 * s / (1 + s ^ 2))) * r ≤ Fintype.card V := by
  have p : 0 < 1 + s ^ 2 := by positivity
  have bound := h.density hf hq (d := 2 * s / (1 + s ^ 2)) (by
    rw [mul_div_cancel₀ _ p.ne'])
  have mass : (Fintype.card V : ℝ) * r ≤ ∑ i, ((outN D i).card : ℝ) := by
    simpa using sum_le_sum (s := univ) fun i _ => Nat.cast_le (α := ℝ) |>.mpr (deg i)
  have k : (0 : ℝ) ≤ q - (2 : ℝ) := sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ q by omega))
  have nn : 0 ≤ 2 + (q - 2 : ℝ) * (2 * s / (1 + s ^ 2)) :=
    add_nonneg (by norm_num) (mul_nonneg k (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card V : ℝ) by positivity)
  linarith only [bound, mul_le_mul_of_nonneg_left mass nn]

open UnitLoads

/-- It suffices to pay the inverse target using arbitrary combinations
of blocks, cuts and two separate allocations. -/
def AffinityTest : Prop :=
  ∀ q m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
    ShiftFirst D q → ShortReturnComplete D q →
    let p := weights (revAdj D) q
    let w := weights D q
    ∃ d : ℕ → ℝ, (∀ t ∈ positions q, Earns D q t p w (d t)) ∧
      q * (2 * (q - 2 : ℝ) * crossMass p w (arrows D) - ∑ t ∈ positions q, d t) ≤
        (q - 2 : ℝ) * ∑ i, (p i - w i) ^ 2

end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone
open SquareRate UnitLoads

theorem literal_CH_of_affinity (test : AffinityTest) : CH.CaccettaHaggkvistConjecture := by
  by_contra bad
  obtain ⟨q, m, hm, G, _, first, sat⟩ := shiftFirst_of_not_CH bad
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨d, pay, low⟩ := test q m hm G first sat
  have h := (inverse_affinity first pay).trans low
  have qp : 0 < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) first.hq)
  have pos : 0 < ∑ i, weights G q i := Finset.sum_pos (fun i _ => weights_positive first i)
    Finset.univ_nonempty
  linarith only [h, mul_pos qp pos]

theorem literal_CH_of_arc_expansion {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) {s : ℝ} (hs : 0 ≤ s)
    (expand : ArcExpansion (chAdj G n) (CH.ceilDiv n r) (s ^ 2))
    (bound : (n : ℝ) < 1 + (2 + (CH.ceilDiv n r - 2 : ℝ) * (2 * s / (1 + s ^ 2))) * r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  apply bound.not_ge
  simpa only [Fintype.card_fin] using expand.order (ch_noCycle_to_isQFree hloop bad) hq
    (ch_minOutdeg_to_finset_card hmin) hs

end LeanCH.DirectCapstone
