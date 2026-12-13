import checkpoints.direct_capstone.DirectCH.TransportIteration

/-! # Positive orbits at a completed first failure -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

open UnitLoads
variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ}

/-- No price needed by an update can vanish. -/
private lemma around (P : ShiftFirst D q) (sat : ShortReturnComplete D q)
    {i j} (ij : D i j) :
    ∃ z ∈ arrows D, partners D q 1 (i, j) z ∧ partners D q (q - 2) z (i, j) := by
  classical
  have hq := P.hq
  let w := weights D q
  let T := targets (hasWalk D 1) (band D q 1) i {j}
  have reach : T.Nonempty := by
    by_contra! fail
    have cut := first_band_cut (i := i) P sat (singleton_nonempty j)
      (singleton_subset_iff.mpr (mem_outN.mpr ij))
    have no : T = ∅ := fail
    change w i + (q - 1 : ℝ) * (∑ z ∈ ({j} : Finset V), w z) ≤ q * ∑ z ∈ T, w z at cut
    rw [no, sum_empty, mul_zero, sum_singleton] at cut
    have pos : ∀ z, 0 < w z := weights_positive P
    have qp : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    exact (add_pos (pos i) (mul_pos (sub_pos.mpr qp) (pos j))).not_ge cut
  obtain ⟨k, kt⟩ := reach
  obtain ⟨banded, j', jm, walk⟩ := mem_targets.mp kt
  obtain rfl : j' = j := mem_singleton.mp jm
  have back := (band_mem.mp banded).2.2
  rw [show q - 1 = (q - 2) + 1 by omega] at back
  obtain ⟨l, kl, li⟩ := back
  exact ⟨(k, l), mem_arrows.mpr kl,
    ⟨walk, by rw [show q - 1 - 1 = q - 2 by omega]; exact li⟩,
    ⟨li, by rw [show q - 1 - (q - 2) = 1 by omega]; exact walk⟩⟩

theorem Priced.positive (P : ShiftFirst D q) (sat : ShortReturnComplete D q)
    {left : Bool} {a b : V → ℝ} {h g : ℕ → V × V → ℝ}
    (Q : Priced D q left (weights D q) a b h g) (i : V) :
    0 < pressure D q left (weights D q) h i := by
  have hq := P.hq
  have pos := weights_positive P
  have bp (e : V × V) : 0 < bill left (weights D q) e := by unfold bill; split <;> exact pos _
  have hn (t) (ht : t ∈ positions q) (e) : 0 ≤ h t e := by
    have r := Q t ht
    split at r
    · exact r.hn _
    exact r.gn _
  have live : ∃ t ∈ positions q, ∃ e ∈ arrows D, lead left e = i ∧ 0 < h t e := by
    have ht : 1 ∈ positions q := positions_mem.mpr ⟨le_rfl, by omega⟩
    cases left
    · obtain ⟨j, edge⟩ := P.reverse.has_exit i
      obtain ⟨z, hz, _, pair⟩ := around P sat (show D j i from edge)
      have endt : q - 2 ∈ positions q := positions_mem.mpr ⟨by omega, le_rfl⟩
      have quote := Q _ endt
      simp only [Bool.false_eq_true, ↓reduceIte] at quote
      have good := quote.link _ hz (j, i) (mem_arrows.mpr edge) pair
      exact ⟨_, endt, (j, i), mem_arrows.mpr edge, rfl,
        pos_of_mul_pos_right (zero_lt_one.trans_le good) (quote.hn z)⟩
    · obtain ⟨j, edge⟩ := P.has_exit i
      obtain ⟨z, hz, pair, _⟩ := around P sat edge
      have quote := Q _ ht
      simp only [↓reduceIte] at quote
      have good := quote.link (i, j) (mem_arrows.mpr edge) _ hz pair
      exact ⟨_, ht, (i, j), mem_arrows.mpr edge, rfl,
        pos_of_mul_pos_left (zero_lt_one.trans_le good) (quote.gn z)⟩
  obtain ⟨t, ht, e, em, eq, live⟩ := live
  exact sum_pos' (fun r hr => sum_nonneg fun f _ => mul_nonneg (bp f).le (hn r hr f))
    ⟨t, ht, sum_pos' (fun f _ => mul_nonneg (bp f).le (hn t ht f))
      ⟨e, mem_filter.mpr ⟨em, eq⟩, mul_pos (bp e) live⟩⟩

theorem orbit_exists (P : ShiftFirst D q) (sat : ShortReturnComplete D q) :
    ∃ u, Orbit D q (weights D q) u ∧ ∀ n i, 0 < u n i := by
  classical
  let w := weights D q
  have pw : ∀ i, 0 < w i := weights_positive P
  have row (i) : w i + q * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1 := P.row_sum i
  have sp := allowance_pos P.free P.hq pw (fun i => by linarith only [row i])
  let X := {a : V → ℝ // ∀ i, 0 < a i}
  let z : X := ⟨w, pw⟩
  have next (a b : X) (l : Bool) : ∃ c : X, Step D q l w a b c := by
    have ready : ∃ h g, Priced D q l w a b h g := by
      cases l
      · obtain ⟨h, g, r⟩ := priced_exists D q pw b.property a.property
        exact ⟨g, h, r.swap⟩
      exact priced_exists D q pw a.property b.property
    obtain ⟨h, g, Q⟩ := ready
    refine ⟨⟨revise (allowance D q w) (pressure D q l w h) a, ?_⟩, h, g, Q, rfl⟩
    exact fun i => mul_pos (a.property i) (sq_pos_of_pos (div_pos (Q.positive P sat i) (sp i)))
  choose f good using next
  let state : ℕ → X × X := Nat.rec (motive := fun _ => X × X) (z, z)
    (fun n x => (x.2, f x.1 x.2 (decide (n % 2 = 0))))
  exact ⟨fun n => (state n).1.val, ⟨rfl, rfl, fun n i => ((state n).1.property i).le,
    fun n => good (state n).1 (state n).2 _⟩, fun n => (state n).1.property⟩

/-- On a first failure the charge strictly decreases at each step. The
total of the two unweighted masses is a lower bound for the drop. -/
def Drains (D : V → V → Prop) [DecidableRel D] (q : ℕ) (u : ℕ → V → ℝ) : Prop :=
  let s := allowance D q (weights D q)
  ∀ n, charge s (u (n + 2)) + massSum (u (n + 2)) + massSum (u (n + 1)) ≤
    charge s (u (n + 1))

theorem Orbit.drains (P : ShiftFirst D q) {u : ℕ → V → ℝ}
    (U : Orbit D q (weights D q) u) : Drains D q u :=
  fun n => (U.advance n).contracts P (U.nn _) (U.nn _)

end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone
open UnitLoads SquareRate TiedNeighborhoods

/-- It suffices to rule out sustained contraction of the cut updates
on the remaining first failures. The universal premise is open. -/
theorem literal_CH_of_price_iteration
    (test : ∀ q m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D q → ShortReturnComplete D q → Stable D q → Prime D →
      SeparatedHeads D → SeparatedHeads (revAdj D) →
      ∀ u, Orbit D q (weights D q) u → (∀ n i, 0 < u n i) → ¬ Drains D q u) :
    CH.CaccettaHaggkvistConjecture := by
  by_contra bad
  obtain ⟨q, m, hm, D, _, P, sat, best⟩ := stable_of_not_CH bad
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨u, U, pos⟩ := orbit_exists P sat
  exact test q m hm D P sat best P.prime P.split_heads P.reverse.split_heads u U pos
    (U.drains P)

end LeanCH.DirectCapstone
